import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s13079 : Store4 := (node (node (node (node (node (lf 57349) (lf 9224227824150620029098) (lf 16712130791) (lf 882786897200971796)) (node (lf 1155085) (lf 13490495625) (lf 17249050849) (lf 93467615510536)) (node (lf 828750302635278472) (lf 120410684874907) (lf 3277139) (lf 108864805060676)) (node (lf 128655344099466) (lf 1908841) (lf 123157516910646) (lf 128655344099466))) (node (node (lf 1409392645) (lf 138551150198940) (lf 1153058410315284712) (lf 13154115652)) (node (lf 5570453523) (lf 16040714443) (lf 3326221) (lf 7305793433487435923464)) (node (lf 121506572230805) (lf 794719) (lf 3342691) (lf 7305793459875714990136)) (node (lf 133053122240658) (lf 16040943819) (lf 8265105225299742343240) (lf 133053122240658))) (node (node (lf 13355786375) (lf 125357748953220) (lf 16846250171) (lf 16375513183)) (node (lf 702645114753925252) (lf 120410953375891) (lf 3359031) (lf 101164465455116)) (node (lf 1319067) (lf 942183) (lf 3449251) (lf 1319067)) (node (lf 31339772796967) (lf 3014760) (lf 8043744299713359953998) (lf 31339772796967))) (node (node (lf 900803497552822404) (lf 1646665) (lf 9335178535360133824700) (lf 1062958370959122502)) (node (lf 14429642887) (lf 53332287348761) (lf 3293509) (lf 134151828045866)) (node (lf 1324114369164140550) (lf 15906709733) (lf 1245208) (lf 1324114369164140550)) (node (lf 991289) (lf 2007157) (lf 891817738707189768) (lf 991289)))) (node (node (node (lf 1161938600137375748) (lf 1548349) (lf 16577781975) (lf 105013293285396)) (node (lf 10537246853) (lf 1486237360290619402) (lf 3219847) (lf 108860778528776)) (node (lf 85232590957988797898440714) (lf 1810525) (lf 3178841) (lf 134153572876356)) (node (lf 1941693) (lf 136904835915977) (lf 1523770) (lf 1941693))) (node (node (lf 10000343173) (lf 2621500) (lf 1153058410180968632) (lf 13556768842)) (node (lf 14161191059) (lf 15101190345) (lf 3424537) (lf 7748524298456525225992)) (node (lf 121506840682637) (lf 1843423) (lf 3178861) (lf 882808886963765308)) (node (lf 3825623061) (lf 15772246187) (lf 1785946) (lf 3825623061))) (node (node (lf 13355901063) (lf 12027736550504854519879) (lf 68727732019293) (lf 891810589130145842)) (node (lf 85772108734596) (lf 1761367) (lf 3350935) (lf 103364025614356)) (node (lf 1269911) (lf 1990885) (lf 3219847) (lf 1269911)) (node (lf 11437512781245968597014) (lf 7986896947) (lf 138552827412566) (lf 11437512781245968597014))) (node (node (lf 2885902347) (lf 57730333745223) (lf 2105595) (lf 1062960575552520266)) (node (lf 48929945329673) (lf 66526963769369) (lf 3227975) (lf 127555295051826)) (node (lf 1908903) (lf 15906676933) (lf 117657945423896) (lf 1908903)) (node (lf 136901614297241) (lf 13724936103172250681444) (lf 945830694914506760) (lf 136901614297241)))) (node (node (node (lf 1138823) (lf 8389107771) (lf 66528306077785) (lf 12819152934)) (node (lf 113259295359110) (lf 129206509461643) (lf 3318163) (lf 129751499767816)) (node (lf 14698127515) (lf 1567305453124927516) (lf 3178845) (lf 134153707094086)) (node (lf 2474026) (lf 16712016101) (lf 123158724870216) (lf 2474026))) (node (node (lf 13221666949) (lf 178125716103172) (lf 8255332411) (lf 778328)) (node (lf 14161240211) (lf 15034073288) (lf 3162407) (lf 8560235080896750436360)) (node (lf 121508719730829) (lf 193520556818524) (lf 3457393) (lf 1044942872669519940)) (node (lf 7852154901) (lf 16980484331) (lf 119861129461846) (lf 7852154901))) (node (node (lf 1677795335) (lf 12027736550504854511622) (lf 139105067245805) (lf 891816086688284732)) (node (lf 3691175955) (lf 118211661586583) (lf 3473729) (lf 134150351650836)) (node (lf 1564823) (lf 133056612319460) (lf 3359103) (lf 1564823)) (node (lf 9076653869361651826838) (lf 16846332147) (lf 8265123247394833252438) (lf 9076653869361651826838))) (node (node (lf 11476770955) (lf 48933166948361) (lf 2105535) (lf 120952655151192)) (node (lf 84122774184073) (lf 1794139) (lf 3244363) (lf 107764488110136)) (node (lf 1515657) (lf 6912794663) (lf 109961632350236) (lf 1515657)) (node (lf 33539064487979) (lf 138555110105330) (lf 1044909887320743944) (lf 33539064487979)))) (node (node (node (lf 1089541) (lf 12685107357) (lf 13872496543863466033208) (lf 12348809272)) (node (lf 1204243) (lf 128657491845258) (lf 3211529) (lf 8560117987306438590472)) (node (lf 33537050976269) (lf 139103322218653) (lf 3490145) (lf 15838576728)) (node (lf 3691405331) (lf 7315742763) (lf 119860189937736) (lf 3691405331))) (node (node (lf 4765048839) (lf 125907571875973) (lf 16980598971) (lf 15570108511)) (node (lf 10182728842672787832836) (lf 1522266157846519826) (lf 3326251) (lf 81373255860236)) (node (lf 8117414155484147122316) (lf 1153045214564941984) (lf 3277173) (lf 8560235114981610897478)) (node (lf 7852236821) (lf 16040911055) (lf 136354475212896) (lf 7852236821))) (node (node (lf 10268778631) (lf 963883583378350214) (lf 139104664527037) (lf 945864779774967878)) (node (lf 12282175639) (lf 1108007568553951382) (lf 3178821) (lf 129753513033766)) (node (lf 15100813465) (lf 7047258181) (lf 7379517368183718068248) (lf 15100813465)) (node (lf 3825655833) (lf 16577880243) (lf 9127583752) (lf 3825655833))) (node (node (lf 11476885643) (lf 15638012103) (lf 2023663) (lf 1062970465587028060)) (node (lf 6789122479188201341064) (lf 121510733439131) (lf 3490127) (lf 134152767569976)) (node (lf 1400875) (lf 15638257831) (lf 9150485880549023481910) (lf 1400875)) (node (lf 11585104750433446281242) (lf 8121147479) (lf 12819005460) (lf 11585104750433446281242))))) (node (node (node (node (lf 155653) (lf 9224227824150620029082) (lf 16712130775) (lf 891794096455729172)) (node (lf 1946263557) (lf 15638012041) (lf 17249018081) (lf 97865662087176)) (node (lf 828750302635262088) (lf 9224371956933029675162) (lf 3342675) (lf 13154058308)) (node (lf 1548459) (lf 8121032805) (lf 136351656640566) (lf 1548459))) (node (node (lf 4630618117) (lf 1564859) (lf 1153058410315284664) (lf 13289119814)) (node (lf 10134659219) (lf 13893197967) (lf 3490065) (lf 882780299661443080)) (node (lf 121506572230797) (lf 778331) (lf 3178857) (lf 8560172056890246201400)) (node (lf 133053390676114) (lf 16040943787) (lf 1687630) (lf 133053390676114))) (node (node (lf 11208351879) (lf 15302434948) (lf 16846119099) (lf 882796792805621798)) (node (lf 85772108734610) (lf 119861130453138) (lf 3424567) (lf 103363488743436)) (node (lf 1319063) (lf 1594336947366314084) (lf 3506553) (lf 1319063)) (node (lf 30239992635415) (lf 1990771) (lf 119861129461846) (lf 30239992635415))) (node (node (lf 1138699) (lf 48933166964805) (lf 9445872510601273245884) (lf 945866978798223434)) (node (lf 14429905047) (lf 66526426882121) (lf 3342661) (lf 108863597101106)) (node (lf 126456052375686) (lf 16443580645) (lf 117657945423896) (lf 126456052375686)) (node (lf 8120639513) (lf 8121131123) (lf 891787499385962504) (lf 8120639513)))) (node (node (node (lf 1106053) (lf 499771) (lf 16577650871) (lf 81370236518420)) (node (lf 85771370446980) (lf 1486246156383641610) (lf 3227907) (lf 111059801817096)) (node (lf 10537361555) (lf 68725987057755) (lf 3211609) (lf 111063962566726)) (node (lf 1941645) (lf 16712016103) (lf 123157785346106) (lf 1941645))) (node (node (lf 13221568645) (lf 2621496) (lf 2056315) (lf 14094426194)) (node (lf 12013723795) (lf 15034073288) (lf 3490073) (lf 891787498916200456)) (node (lf 103914386137229) (lf 1827035) (lf 3244397) (lf 891816086218522684)) (node (lf 7852204083) (lf 1941613) (lf 1835104) (lf 7852204083))) (node (node (lf 13356032135) (lf 12027664488512367419398) (lf 68727329366109) (lf 97862910935090)) (node (lf 1237015) (lf 48934106587207) (lf 3375425) (lf 108861583835156)) (node (lf 1269903) (lf 1925351) (lf 3391869) (lf 1269903)) (node (lf 101717107957927) (lf 8255332403) (lf 123159932829786) (lf 101717107957927))) (node (node (lf 5033517067) (lf 48933166964745) (lf 2105591) (lf 115455096979538)) (node (lf 48932092846089) (lf 66526426767385) (lf 3260743) (lf 129754318340146)) (node (lf 12416508041) (lf 16443547845) (lf 136349643374616) (lf 12416508041)) (node (lf 16711622809) (lf 139104933028083) (lf 105012487979016) (lf 16711622809)))) (node (node (node (lf 1204359) (lf 499741) (lf 66528305946681) (lf 12819185706)) (node (lf 18253709320) (lf 128657491869899) (lf 3326211) (lf 134149546344456)) (node (lf 12550627467) (lf 139103322218715) (lf 3244381) (lf 134153975529546)) (node (lf 2474022) (lf 16712016073) (lf 113263120072776) (lf 2474022))) (node (node (lf 1105927) (lf 1459221259681832964) (lf 8255135803) (lf 14765514844)) (node (lf 14161436819) (lf 1835208) (lf 3309863) (lf 1044909887320686600)) (node (lf 6936696433977169445004) (lf 193520556818520) (lf 3482023) (lf 1098986069003272260)) (node (lf 4094107669) (lf 16980484325) (lf 123159664394326) (lf 4094107669))) (node (node (lf 1677795333) (lf 118211393167559) (lf 139105067245789) (lf 1044942872669577284)) (node (lf 5838921751) (lf 135804116066455) (lf 3506497) (lf 93469628776486)) (node (lf 8191210140627507527822) (lf 1876069) (lf 3383707) (lf 8191210140627507527822)) (node (lf 1515577) (lf 16443662547) (lf 1564767) (lf 1515577))) (node (node (lf 13624254603) (lf 57729259970569) (lf 2056439) (lf 127550328922200)) (node (lf 101715094462613) (lf 67626072694811) (lf 3260747) (lf 108863999754296)) (node (lf 1908921) (lf 16040927463) (lf 1277980) (lf 1908921)) (node (lf 32439015923739) (lf 136355885498596) (lf 1062924286098661384) (lf 32439015923739)))) (node (node (node (lf 872488965) (lf 16980091067) (lf 13872496543862660726840) (lf 12819333180)) (node (lf 3422724115) (lf 1695823) (lf 3293449) (lf 7231970428395444469768)) (node (lf 51129237020685) (lf 138553499295962) (lf 3514795) (lf 16375513176)) (node (lf 133603213631667) (lf 8255266859) (lf 136352864600136) (lf 133603213631667))) (node (node (lf 9597689991) (lf 15302459589) (lf 16846315739) (lf 15839256684)) (node (lf 86321931657363) (lf 1522279351986053138) (lf 3359023) (lf 91268860657676)) (node (lf 8117414157133615890572) (lf 843877) (lf 3309941) (lf 1044943972181147718)) (node (lf 1387172460931514418) (lf 131407344877774) (lf 138553498501216) (lf 1387172460931514418))) (node (node (lf 110511187370119) (lf 1035941177416278150) (lf 139104664395965) (lf 108858027212870)) (node (lf 14429659287) (lf 1108007568553853078) (lf 3195205) (lf 134151559610406)) (node (lf 1368103) (lf 7852630117) (lf 100065759117336) (lf 1368103)) (node (lf 8120639543) (lf 16846315731) (lf 747672311309844488) (lf 8120639543))) (node (node (lf 13624369291) (lf 13490512009) (lf 2023615) (lf 1062977062656868447)) (node (lf 720660063086346376) (lf 138003542139083) (lf 3162451) (lf 108864268189756)) (node (lf 3959775243) (lf 16040911047) (lf 1490998) (lf 3959775243)) (node (lf 103916399648939) (lf 8121147447) (lf 9932890132) (lf 103916399648939))))) (node (node (node (node (lf 90119) (lf 9224227824150619963546) (lf 16712130743) (lf 909808494965243924)) (node (lf 1206980094170578948) (lf 1044945627757707400) (lf 3187075) (lf 103363220307976)) (node (lf 1269787) (lf 9224371956933029609626) (lf 3424599) (lf 127556503011396)) (node (lf 15906349227) (lf 8121032777) (lf 9150593966940080570422) (lf 15906349227))) (node (node (lf 4630683653) (lf 1564855) (lf 1121531563521933496) (lf 13288333382)) (node (lf 10403094675) (lf 16040714439) (lf 3522833) (lf 8560172030501967134728)) (node (lf 88521223348365) (lf 778327) (lf 3211625) (lf 8560181064089500958776)) (node (lf 1089973376620322962) (lf 16846250187) (lf 119860592590926) (lf 1089973376620322962))) (node (node (lf 13355835527) (lf 1630279) (lf 9298289549712696230074) (lf 91265841168422)) (node (lf 83572884127876) (lf 133055269986450) (lf 3359035) (lf 129751768203276)) (node (lf 1319055) (lf 1892581) (lf 3539321) (lf 1319055)) (node (lf 65424633258023) (lf 7852679251) (lf 123159664394326) (lf 65424633258023))) (node (node (lf 2885787659) (lf 57729259987013) (lf 1007711) (lf 111057050468426)) (node (lf 1253401) (lf 48934106505241) (lf 3162439) (lf 111062620389426)) (node (lf 1515687) (lf 15638241477) (lf 123155503644696) (lf 1515687)) (node (lf 12416639129) (lf 8389599349) (lf 909801897895477256) (lf 12416639129)))) (node (node (node (lf 1138821) (lf 4094124061) (lf 2039929) (lf 1044916484390510612)) (node (lf 13892706443) (lf 129207314800843) (lf 3285391) (lf 9127526408)) (node (lf 10537361547) (lf 68725987057693) (lf 3227993) (lf 13288276038)) (node (lf 15906349197) (lf 15638257865) (lf 138550948364346) (lf 15906349197))) (node (node (lf 10000375941) (lf 1613893) (lf 8389615707) (lf 14093639762)) (node (lf 14161207443) (lf 1687752) (lf 3244315) (lf 8560181037701221892104)) (node (lf 121506572181645) (lf 1827031) (lf 3285391) (lf 891820484265033796)) (node (lf 4094058517) (lf 8389501029) (lf 2031736) (lf 4094058517))) (node (node (lf 7305658333200028598407) (lf 12027736546106405347334) (lf 14020088513050675347548) (lf 1062947375842844722)) (node (lf 3691192343) (lf 103367511432038939215151126) (lf 3408193) (lf 9932832788)) (node (lf 1564827) (lf 1990887) (lf 3416479) (lf 1564827)) (node (lf 9076653869361651925158) (lf 7718199347) (lf 138553498501216) (lf 9076653869361651925158))) (node (node (lf 9597722763) (lf 57729259986953) (lf 2105583) (lf 1044950569250971730)) (node (lf 10330573028832560988180) (lf 12691900407449987498056) (lf 3293511) (lf 134152364916786)) (node (lf 15637880999) (lf 7047274567) (lf 100066027552796) (lf 15637880999)) (node (lf 136351858475160) (lf 1135043461982863588) (lf 74773166751752) (lf 136351858475160)))) (node (node (node (lf 1204363) (lf 1024061) (lf 66527500640313) (lf 12819251250)) (node (lf 2228236) (lf 119860593516682) (lf 3350935) (lf 7231952413996934955016)) (node (lf 14698373275) (lf 123709890977949) (lf 3277149) (lf 134154512400466)) (node (lf 1466419) (lf 1117020816129425608) (lf 7896134315027861192776) (lf 1466419))) (node (node (lf 2617319431) (lf 1459221259681832964) (lf 16980599027) (lf 14764728412)) (node (lf 1220629) (lf 1728595) (lf 3326247) (lf 1098953083654438920)) (node (lf 8117288054694580748428) (lf 17248821469) (lf 3506545) (lf 9003056050843736145988)) (node (lf 7852236857) (lf 138554371817700) (lf 136353804124246) (lf 7852236857))) (node (node (lf 4899151881) (lf 118211393151111) (lf 141304224719085) (lf 1062957271447494724)) (node (lf 10268893331) (lf 1108007568553951430) (lf 3522881) (lf 103365233573926)) (node (lf 10805813401) (lf 7315726437) (lf 3506559) (lf 10805813401)) (node (lf 466999) (lf 16443662515) (lf 666607518017028104) (lf 466999))) (node (node (lf 11476787339) (lf 57730333745161) (lf 2056431) (lf 129749620613208)) (node (lf 88520954912905) (lf 121510733439179) (lf 3293515) (lf 12348751928)) (node (lf 1908873) (lf 16577798375) (lf 117658213859356) (lf 1908873)) (node (lf 67623924949035) (lf 138554908754148) (lf 12818939916) (lf 67623924949035)))) (node (node (node (lf 1409359877) (lf 139100906021021) (lf 136905775554793) (lf 12617244732)) (node (lf 5570207763) (lf 183624750719046) (lf 3326217) (lf 7305757404690416893960)) (node (lf 86322065875085) (lf 1135030266232520860) (lf 3162467) (lf 134155988795496)) (node (lf 102266796662930) (lf 7181262891) (lf 138551887888456) (lf 102266796662930))) (node (node (lf 10134560903) (lf 13423386756) (lf 16846315707) (lf 15838576735)) (node (lf 86321931657349) (lf 1522279352254488594) (lf 3375413) (lf 93467883945996)) (node (lf 221207) (lf 942181) (lf 3252619) (lf 1044950569250914386)) (node (lf 11363716799950966112276) (lf 24696946792) (lf 117661569302606) (lf 11363716799950966112276))) (node (node (lf 110511187370117) (lf 1035945575462789254) (lf 9445872513900345131196) (lf 990900776048754758)) (node (lf 14429642899) (lf 9076798001593970114710) (lf 3227973) (lf 101166478721066)) (node (lf 3691307015) (lf 7315693637) (lf 109961363914776) (lf 3691307015)) (node (lf 66524279136281) (lf 16846315699) (lf 828737104602660872) (lf 66524279136281))) (node (node (lf 13624500363) (lf 128106595147913) (lf 9445859000902036996286) (lf 76974940848136)) (node (lf 828750302635278484) (lf 121510733373595) (lf 3195219) (lf 12617187388)) (node (lf 1342130966965346314) (lf 16577781959) (lf 123157516910646) (lf 1342130966965346314)) (node (lf 138001260109995) (lf 7986667575) (lf 747678908379611156) (lf 138001260109995))))) (node (node (node (node (lf 155655) (lf 9224227823600260169882) (lf 16577880279) (lf 945837291984273428)) (node (lf 10537246859) (lf 1486246157188972619) (lf 3195139) (lf 107761266884616)) (node (lf 6107389979) (lf 9224371956382669815962) (lf 3490135) (lf 129755526299716)) (node (lf 1548429) (lf 13282196222757368004680) (lf 109963645616186) (lf 1548429))) (node (node (lf 9463472261) (lf 21475328056) (lf 1153058410315186360) (lf 13557555274)) (node (lf 12013707411) (lf 8781650092016033906830) (lf 3195157) (lf 9002893888271801679880)) (node (lf 121506840682645) (lf 778319) (lf 3309929) (lf 7305793462074738245692)) (node (lf 4094107699) (lf 16846250155) (lf 1753174) (lf 4094107699))) (node (node (lf 11208417415) (lf 47833655336967) (lf 2072701) (lf 891806191083634730)) (node (lf 85771907383428) (lf 133055538421906) (lf 3440955) (lf 134149814779916)) (node (lf 1564833) (lf 1925349) (lf 3187075) (lf 1564833)) (node (lf 11437512781245968695318) (lf 7852679219) (lf 136353804124246) (lf 11437512781245968695318))) (node (node (lf 5033271307) (lf 40136939708425) (lf 210014909153374) (lf 1044946171204460618)) (node (lf 31337759285257) (lf 66526426882073) (lf 3211591) (lf 11946098738)) (node (lf 1368201) (lf 16443613413) (lf 136349643374616) (lf 1368201)) (node (lf 16711622839) (lf 8121131109) (lf 945860934235734024) (lf 16711622839)))) (node (node (node (lf 1204357) (lf 8389107771) (lf 66528440295513) (lf 1062930883168428052)) (node (lf 13892706439) (lf 120410416439435) (lf 3293443) (lf 127552476479496)) (node (lf 12550643867) (lf 1567320846489067610) (lf 3277145) (lf 127556637229126)) (node (lf 129754989936780) (lf 136904835899593) (lf 1638472) (lf 129754989936780))) (node (node (lf 13221601413) (lf 178127595176005) (lf 8389615675) (lf 1564760)) (node (lf 12013756563) (lf 1835214) (lf 3490079) (lf 945830694444744712)) (node (lf 121508719730837) (lf 1827023) (lf 3408241) (lf 8560181070686570725444)) (node (lf 7852236851) (lf 1639378441399517284) (lf 2064508) (lf 7852236851))) (node (node (lf 1122313) (lf 12027736550504451858438) (lf 14020088513050675216444) (lf 105015709204536)) (node (lf 5838675991) (lf 135804116164807) (lf 3440961) (lf 127553281785876)) (node (lf 1237135) (lf 1990891) (lf 3506557) (lf 1237135)) (node (lf 9076653869361651925142) (lf 16577896691) (lf 138555109113976) (lf 9076653869361651925142))) (node (node (lf 10403029131) (lf 57730333745221) (lf 2105567) (lf 1062964968028889170)) (node (lf 10330573028832560988168) (lf 12691792317210438467608) (lf 3162443) (lf 103366441533496)) (node (lf 15637733513) (lf 7047274535) (lf 102265050841116) (lf 15637733513)) (node (lf 1531963) (lf 1135043461982863588) (lf 990866691188293640) (lf 1531963)))) (node (node (node (lf 80273610948740) (lf 8389107741) (lf 13872496543863466164280) (lf 12819300408)) (node (lf 2228232) (lf 128656686538890) (lf 3178761) (lf 7305739390291907379208)) (node (lf 1286173) (lf 139103053766813) (lf 3318163) (lf 15570108504)) (node (lf 3959873587) (lf 7315742795) (lf 117661166649416) (lf 3959873587))) (node (node (lf 4764803079) (lf 178127595151364) (lf 16980599019) (lf 15570821224)) (node (lf 1946361877) (lf 1522279352254513235) (lf 3309867) (lf 9003056017858387312648)) (node (lf 8117414157133615939724) (lf 15101304993) (lf 3539313) (lf 945864779305205830)) (node (lf 7852204053) (lf 16040943823) (lf 123159932829786) (lf 7852204053))) (node (node (lf 9740205143286557491204) (lf 1035945575865450695) (lf 139104664527069) (lf 909835982755938374)) (node (lf 10268893319) (lf 999917328870719638) (lf 3547567) (lf 108862791794726)) (node (lf 15100813469) (lf 7852597349) (lf 3539327) (lf 15100813469)) (node (lf 8120639543) (lf 16577880275) (lf 12818907144) (lf 8120639543))) (node (node (lf 13624270987) (lf 13490512069) (lf 2056383) (lf 1044956066809110620)) (node (lf 101715631349909) (lf 138003542139091) (lf 3342667) (lf 129754720993336)) (node (lf 127555698213000) (lf 15638257863) (lf 109963377180726) (lf 127555698213000)) (node (lf 67623924883483) (lf 138555110105316) (lf 9396019212) (lf 67623924883483)))) (node (node (node (lf 4630585349) (lf 16980091037) (lf 141303956283625) (lf 13154902084)) (node (lf 5570256915) (lf 13893198023) (lf 3195149) (lf 846751502642413576)) (node (lf 103914386186389) (lf 138553499295900) (lf 3309923) (lf 134156257230956)) (node (lf 133053390700723) (lf 15906726091) (lf 8043744296414825070664) (lf 133053390700723))) (node (node (lf 11208302727) (lf 125357748953220) (lf 16846250203) (lf 16376127604)) (node (lf 702645114753925252) (lf 12470512453668972421138) (lf 3424565) (lf 97865930522636)) (node (lf 157236471218198) (lf 876647) (lf 3424633) (lf 1099005860212703320)) (node (lf 1499191) (lf 3014764) (lf 123159127523406) (lf 1499191))) (node (node (lf 13490135177) (lf 1035945575865442438) (lf 9445872513899808129212) (lf 1044943972181205062)) (node (lf 12282159239) (lf 66526963769431) (lf 3260741) (lf 108863060230186)) (node (lf 6912663591) (lf 7852564549) (lf 9150485864056349065240) (lf 6912663591)) (node (lf 466969) (lf 16309182643) (lf 882780300131205128) (lf 466969))) (node (node (lf 7453250302387237781643) (lf 15638012101) (lf 17249050873) (lf 81372987424776)) (node (lf 828746454143238280) (lf 138003407855819) (lf 3227987) (lf 134153036005436)) (node (lf 12550758539) (lf 15503777959) (lf 117659958689846) (lf 12550758539)) (node (lf 7010609527555859234970) (lf 16712130803) (lf 860288693830090772) (lf 7010609527555859234970))))))
set_option maxRecDepth 524288 in
private def p13079 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x90a2dac2c90b6a0b7c173856490130d2c14b480782a2051c3bd80fa900b11ec308837f02a20b6c2d3480386ae104427c4801864e04fa1bfc22500970dfc02581628fff01843fec01101151fee07580568ff30d943bd47f786da0922294c2f50a511fd6007801501151fce14082408fe30dac3a147ef808201823f6c4a3012d1fae13f823a87bf0d9411d40b38446089405983df03491fa61cf83b48fcf0f540cf47e580ca02120bec39902f91f8e13882348fc304b43a047df881a07b23eec26d06da00dc12747db815203123ecc3d30f1d0b3617382cc8faf085411340d3841e034c1fe819703aa071c11384c10995119e26a84668fab056406d832b08d60b6a3e9c11508860c0a3e8c4830845151e2a3822a8f9f055c19547cd87fa034c0e442cd819e0fe416647cb8986131a3e4c1dd019a0fec0e442dd81c60b723e3c10b02651f1617485b4815b02c405681528f870a043d447c18446043c0a947bf821e08123d8c0d30f6110e608784388f7b064425d84cb04551eee01a81608f7300a40304107832e041a3dbc0a703391ed607182da8f67036c16d47b187fa071a3d7c013017d1eb625084e28913122426d47ab805214cc00b47a9805608f23d3c111062a04da3d2c347069e0fca3d1c36307e51e26085810d002d1e0e1e9878a8ecf11ac239845e8aaf06040c74555880e11f2290c4d308660cca186c4410409085e10b830c89cf0cb427344cd8a4213322a9c0bd0176005a24fc085070e122424f4519805e08f2186c30d0a3114de29b83be8aa305140a780fa8a9b03640e8454b86d208ea2a4c1110609151e25184d28a3308a428c83308a8314b41e0453789aa14da255c4ab09a514d621985348a7b123426f4539829e0402256c4b9095914ce01d803d02a5123e24784928a6304fc28e44a5894a14da28dc25305b5145e0058013018d118e016846282070d9c08144f984da1e2226bc35b0ecd124600f878280d701ac2484231804a08c226ac4d709a9129626b84a4827f146c09f44c98a3613e2251c51b094512ae28d84aa8013132400444a18992128224ec4c90939123e28b848e8a5b14cc29844bf8a8212fa282c5410a0914862a6854a895f154c25744c58aa61312260c5530981147e29685388a2b14b428a450f8a5a143a084c53d0211144e29e851289e314f4278450b8a92142a1a1c547068513ee2a384fa88cf155c233451d8aaa119a257c55108cd0d0e28e8342895b14841a144938a3e0d0a09fc4af027d042625681088013124c004448f891e0022245c48b0011121e24380088ef700c412142cd864a0b3214ec32705391dd6196877a8873088c21c4339873a1dd2153c32f054d073611281cc83a308940e842078446081a100c223040107fe11181fe85bb0cb416e42db865a0b6a16cc32d05b10b5619682d485af0cb416b432b86520ce2183c32b060d0c0e1958302860b0cac18241cf83d2073a292c32d0a491e86017875a8f3f00c43ac44a98a8212a23cec02504691e6e1a683ee8a0f146c28344c38a82130a3ccc10f02651e5e0ac8100839f089420280d9039d0cce1908332848300ac120453f8a8214fa3cac10d010e04ca3c9c32902b2120419c42038446080a3c8c141029203e225cc4c909711e3e05482c68f1b055407c478b81520b1221cc43904051e261b68037070e015c24dc5270a2e126a3c3c34302c212542904205844608123c2c10f026d1cee18c82b28e630d641c3417d80ca05f2396c73b0e6209b4396473b84e6099c39d478384e61e061ac82348eff0194248477d88e611a4213477b81b60b62248c39d09221dd23bcc0230ee51dde0a0814901f51dd6035817c8ee70d7411b44e18a2e13823b8c14102920402222c34b069a1112297c54b0a9a14ba198c3210661118e04384630086005a384c43508fe11f2383c70706b61c22081c35107d60ed207fc0ff0286040a3b7c49909b50b8617085608edb007c119476b80e60a5225dc553097510de06d8100886b10dc21a83508a5301cc14c451989a610ce28d8518820f10cc08381f8847f00c411f413b87be02cc0d041398272050409d43af868614a41d7476986e200e412744998a921262214c02d0256031a212c42908d610923b3c44b075d1d9624284d88a5314a42a3851c8ec7055407e476184660ebc26e852b8a7a14aa3afc02d01151d76037875c89df13bc2a384d88ebb0044006806d00c21d1607a80f102a5150e1af8025046d149620580e305b1107620e841f08f912d6017823e819312ac28d85428187032400780c2814b0ea403e829681470294051815288c70474092808702a6028c25a446188c211a423144b58116005c08e84b48a031d5408044b5824a1d1224ac495096913b628b84ec89cb151c2774485890a1392273c0db02a512362468500849b0db412644898912149225bc48909cd12461458491096d1d6e1b2827f047d1d661b5824289eb029c0634491892213d2258c54709611d5e06e80e1002d1d5606b80d5002d1d4e03a818087ef029c0d043f187ee0d241f84751814e0f540d0474f8286052409b45b58ace16e417085b48e9b055406c81008e970434088829888df11c42378121024e054a3a4c145029604da355c26504e609bc355474780861d1602381528e8700bc1214741805a031a35cc0210e82006c35c47418cfe008600e80210cf9) (q (ReplayFast.packedGroup 6 0x126424341c989860722245c72d091513fe139826d0e0113de1b8825089e7038c0e842e385c615a2276c7110d9606c437144e3822a081a0e5c1cb0d25122e35986ab0d450426084848a89c30f9420c44b3896613b43b4441b899e130c3e640bf814602fa13ec3fb083506de13e8041036d136e3b7876c89ab010412d44cd86ba1d82194c023065112e61ae822e87d30d641f441ef86de07ba256c023046d12ae0ab87a6894f056421b44a186be1f8a24ec2f50531031e05180c686eb102c3da437386e60dd423e449587f6071a249c015001e04a4045448982220c0a22dc149028604d222cc37b04b50ea60228152837b065c0de4317875201f418b8298876f0edc1a8441580f60bf414c43ef88fe10821f4c2650f390f2e16585968003000411a43c98932129a1e3c05f02010f0e01680c4873b068410340ed81da12ac113439989121cc21b4c48904650cbe00a80be865309bc1194085810a08ca18fc45b07e90c6e194832f055d0c661ea81a3814e068a042c4e309420212185c0a701890c1e17782f18a16136a174c2bd04550b26198853507810af62a084d0857710b4185829b842a1f5c266844e848f02a4161423989020c643e742058886045410241fb867608d20f7c26f06b2069a0e5c683036219fa0dbc37704b5039e004823b04fe039a0d9c56105d216aa073c0e700561a3c004823b056a09dc0d9868d0b4e104416a84030b5906ce01582770d120b2c346417d87520a62073c02b0d250026017802b00620dac1b4823906ca002200cc31b063e044418340098786002433f858f04ea1b32004c349068e0d4c1a28019001e0034005809d00120f1407386910cfa06e434281b30a0612e40d88683034607bc0fd817d0d0106ce15d82bd05920bc412e82990d121a2c1b68067072e163c123848e81cf0d241a981b301ce0f1404e81b703620d140e584ff09e20d142c7826d0dc6096c1ce829b0dca0a2e03383970515072e15d82c904ba0e6437141b783621baa073c34506a60f1404e8349068e06e40db81a103460f1c28182bb057a0b24178825d05320e640f786f30df61c2c0e581fb0dae1b7c1b780e6878f07bc0df84b9092a0f1c1e481cb0dee1bbc0be81fb0db90f260f786d902fa1b540fd86d2873309b42c741b383660f141cc43c786de1eea1ccc1b9036e06840d186c50d861b040df81cb03f61aec35e836f006a0e643c341b383621afa004c6c70e3e1a4c00c800f00160d241a2809d0b1e09b4388825b04ba0a7c14d82c90e26019c1cb828b09ee13cc004848d006a0aec36d83cd0dda0a6c0d081a3039607bc37c81b30dfe07ec370877f053e1c4a1e1c349068a003c00586cf0e2e0ad41e1825d0a4a1c740d881a10dd10f0e38783c304d61a3a1e1c2cb056a165c16b80db0aba03a434742dd88160b721cec347068a0a7c12d837f80220a5a1a1c17f022607fa110c3d305ea1e3a0d6c4d50a8904c6098861504420d0c2fc81ad0c350d0e2fa820b8442186c105861b08ee088c2388213042a15bc2c6812d0316117a19cc0270fdd08860c385f4831b0a7c03982f50529059e1a3816682630ce42fa861f044608940ce87b7033e00542fc834d07860d3c1a483d5030218fc3098343073a0884098818d06fe18cc225863a873b18fc30f85f9088e0dfe0c6863b07320dfc019853b09260fa41b8836f081a188c31b827907290dfe2708542868718fc2fc81b90c350ce619c835f0c3d0ce611182250fce18fa162c34d06920e52126c0270ffd06be1b08394835300cc0ad8176834f10541c340338c2205a401940b38c2a02cc31541a5825a022a073c39d095a0ce2019c03301ce03ae31b83590c3d039e308803301cd032606480ec81cf03ac073416b88e211ec2134167869e0fba075c61f01d60dfc11286370c46185413281a50c2e05ac2eb801f006e069c31f83c7036206bc2fc861b02ce111c11a84e309be127428f805707d2061607287de82cf088c1108117025606142fa81670c25069e1bf862301d6185431b8265034a185c0d385f9035a062430d41a786fe188c0b585d7006e007c31b826506da054423d82db0c5e08d426c8485049e0b2c3c1862a834b088c0d581a9034e18fc2fc861b08b2088408b812b030a17d4309802302cf08cc3d687e48027002c00980c481cf039c30a80eb844608940cf819d069a004c0b140e78c6e039c0b385d681cf0dfc311861f0ba618ec07580e70c4d03ae00f836d04da00dc1cb80ea81cf007c2e9836d04da00dc0738613073203ae075852709260e1c1e683cb07921474283823309b2138c242849d049e0b3402b40eb803e09b4270823481cf088c1d4807d030100ce308837f044a039c1a28353068e0d241b2836b06d2058c01980110026093431f8223044a069430a8261078e18bc31b86230822088c0c0836d070e184c291836d01d5093630880e7044a0d140b1800b047903ae2428343049a0e741cc829b052e19a2073c61101ce03ac23d837f02a20b6c11282430016003c01581630bc20d3416285e70596169a0b2c5b50b661f142b140eb81ce18440b385ea81cf1844238822508f6013c402823b04fe201c075877b0c120594213864f01ce156c0ed856681d71dec07585ff803a17e2075c37f047609fc02788070c460b2c164880b0ac203ac0b285fe901703a431b88030c7e18ac1e982c5001e) (ReplayFast.packedGroup 6 0x15e221ec441087a0e2224cc35f09321c7a386c47908da108a271c5eb0841110e22184e28e0b0c6c12e4217842e16aa196c32d08120d420d8c6cd03621c6a380c70d0e0209a4382470d84de098c38743a5874a103a381c7170e060994386409180ea0242392c1550265048e094812302a51c7615382ae8e171e240a94709814e005a37dc7550ec51be63ab82d68c6718cc176469f8a1e0bb217bc69f04ce1caa07ac02d01e203d403782f70116047423e46f780f60a62379c22501b2054a370c08d05610be60f5848302b2101406c86e085ef01bc016855301150b3e240831306550a9616782f705f2103c18d82a4808f056406d80fc8087011c02181528ddf0d7c3ce46eb802a0312063c0c7023a054a2b5c07902a5109e0f580fe87db100c213438f8ad60fb218dc31b071d06b618d81ac87af0c6c1eb46d586361b52051c31b0145148618d8520872b0c6c1ca406f863601ba28ec31b0a39182618d8608818f0c6c06345cf86361d121b9c31b06e514ce18d87c0815b0c6c056449f86361eaa23ec31b0a65118e18d846288b70c6c384441d86361072224c31b0eb9103e18d847c82a70c6c0a943c982aa116c07e40bf8636047405f43ad86360e3c12d40b980161eba02bc27500ae0f2405c42cb85961da2170c2df0b9d085e17085a680cb13442968217077e01941e043318856081a032c3ad0642134c2658433094612ec1998331012e02540c881930892006c13a806506de12bc207849e8bc31d5407d43a986c60fd21c7c04907510e261c7838906a10ba60f082e8892b05543c88132820f125408345d3811e005a298c145007610da259c21f02710dee01887da86e312cc0b041ad86f6174a0ccc1e1035a1f5a068c0d103310b4e1be82d2816f078c05b41c98392133a113c01d044d07d606d85e0838b0e040bb41c383ea070c0e2853080730dc401c46e986be08d2373c26d0e411a6634b82650d311b9613382730e49147e241851e89b7007c26d441987f6076c20c448784c20aca113c48700ad085610a81e1044d1b8e0ad819283af07ac0eb46e18a9a04040b78426857f0c9419182be8dbf1d9411a44db89b6015a36ec1730de905861b881608db311cc22e46d781b60b5a2d9c1590b651b560aa87c087af11f417f83d68da708643cc46cf88fe109a297c47908da109a18ec2f506390cbe043832e88af115c3474009847a002411d444d88060b621ccc44d0a5e0ef2108c273073212420cbc211032e041c3e587b0834f0dbc0d346c5806a1fea1ebc3d7058d186e30d84ea8d8701dc15182948d7b0a7c12d46bb87a61ace17a82c6878f056406c81e5078d1536202854c8d570d1c1a783f486cb0d943f5436186c20ed20d2c02d00e606922aac34f058d0f4618d83d0865b0cb42aa42d385a6097a2b3c345069a0fd209ec2110279131e2028426898b07840ef856689830e7c14c44bd87160e441a8442f8ac2169c17385ac83af017c07f41b7853e06da051c0a30052031c06281210e8906ee16587dc827b075c0cb842f07ca04f425e81ba827b1304262813c892b125426346a388060b52334c0270cd11a4606d84f382aa03ea21dc56306210c1621d84f30609045608a844304051a3e1b383b48d130dac11d44f386ce1a2221fc4f30cc510ee21d843f06a119fe1af867e865f0034197468d864e0c842df468b8c4e178a327c64f07891a261cf83508d0f008c14484ef04651a1624286270cb51a0e33784f30c1d0a26193832305111a0629e82348cff08d429e83c586460c941e282b68cfb05d42ef430f86460c84187466980e6005a225c323064a0f143348772861f112c18746698a7a0ada327c4fb0a1118ce28784ea850f0c9c1918397050d189e19383250fed186e28782ee8513019c144461582360c4204ec323064a027415c4613851213942884611806e092a161c2f9058e0b0c20387b28c130894202847c82fb01f40be451d8e8e058a27fc60909fe1472304c68f0d0e0994344459b839609ac27643db8b3a0f942cd43d787b60f5c23e45f58b5e0f942d643d187a20f3c23e45eb88020ffc1a845e781b2056420281cf03d203f418c87d08a9b07a42a641c78a8e025a0ccc199038d0a3e14782a68bc3100c16d45d386fa11f21cac373072916d63bb81348b67120c195458d83ca1d322b7c547012903e606c80f88ad70d341ca455d806208f22adc3a505250ca61ac832889e704b42ae44998756156a0eec1dd0931128600f84a088b3102c2794439843a10e2152c2a508b115a612983748ac7144c26e45378a6e08aa01cc039091d157601680c08ab70d743834549857a08a2064c1dd019115160f1822a8a4302b416144e18a4208aa24ac4bf037907e61d082a1052504f624a813d03f106b60d684e082c300e40b040b785ce02da2a1c1430655150618a854889ef00e427b4255804e0182026c25500990b9600587fc818302a406041f186f6097a035c1f100d50b8e17182e505d6171a171c2e30ad514ee1d18180816f033c05b453583c215e2037c06f00da054a253c1970f610eee1a6834f0775032606683fb01910ee612982d4876f0ee41db40ed8f66135425340b7816e084c0764527805a030228fc393084d09f60ed827c837306e438d41b183621b9a28ec70f04ce1c12283c75705b5032606484188a071b3c38e81b10dd112660668494890f))) (q (ReplayFast.packedGroup 6 0xf612a824d007600f409141cd8102082a0dcc32f0115068605487e0832f0d9c1ca41818b5e16a42c4857b032e169a02dc1550e4a1f1c02d87768033055400c81eb01fa055410c86d30f2a02243aa409189e6035c0aa81450da500660f580bd0176043c11181550032010c04885cf00da08643a4409181221d3410c807c81230554111810f017602f40bf8043893e140200cc12f0086006203ec10f0b0a07fa021c0bd0176043c11181550a9a1d343798043082a02440b7877d0f7d006609780bd017605540c084150a661d541a1812f04461d440d085850e1a0d341a483d900fa00620c0c12f044608140c0875103421614386834d06920f6400cc45b0031060608782030efa10f4156401982761d440d081fd07b21f4400c4169882a0ac20b2c1db07f6119c1154139865a0b5205fc2710d8902e605c803b001602fc092847c826704cc35b86a704de1ad2099c13304e209cc39f41338e6a09d43994129853e0a1203cc07902d6152a03cc07902520dac0c0412980f2087c0948139031e0dac121800d02661a2418b816504720aba0b2c36b04ee0a9c1db853b07aa10e2094c79f00f1023e1ea85bb061501e610f823908ba118403c818f062e023c3bd855d068e09dc38e803104721d4c21c80a70b15027e230812708de0a52047c21f08ba01e40c7813308c20c5c11c871d043e118413b873a80f301e410f851908c204b40438089057a01d411c82770a0e0fbc04f4079843e1184094812d010e02243e185e080eb087c166807908c201d4094812d010e022404782bd04721cec13c82830bc2141c04fc165037101d610f82cd00f201d4047c47f07160e4426a4075843e0b3403c8461031e0c5c22e823900ea04cc15783ab0e7501d610f82cd031e05a403a823900f21184157808f0aa6053c15e873b07d6027c26286dc82d3087c166807908c21cec10f82cd00f211840c7831708ba08e42a14079843e0b9416681cd073a1d3c2598767072605cc0b481d10ea210e43d28078839b0b941ce821f059a08e41c9836307e60f3c3d28309071a0e040c7817902e605a40e682c9093a1ef21f5c51b055d0e76040838106a3025425283c085cb0b9423f82cd043e0d8c1c584350e76117a179c3eb09790b3611c816b05650af623586d88303022412140798272063c03c818102aa17aa120c5610b1e0d442d641f7864a0c8c2d841098ac608da026c04d055903be3d28556819f08941ce81ec813f154c0b24069896a09042da4053857a08aa028c1e307f20b9c06783250a8a1ef426784d3099612a4282813f095e03bc166806905e6027c0fb805100a60422297c4050a3d0d4602a81e3038d07360e683d506a10216011808489c70ddc13c86bc898302b435d449980b21dc21cbc27104c61ab2175c5ad05d6158201cc067072e00e223bc55301f911d608f868e88bb11b423a845c88a705cc07f43f5884a1b3c1fa438f8752114c20e40b18faa02c436b42e5858a1e8a161c4990e0d08fe1b5823e80f70bf403d42bd870a0af2073c26904ea039c354429588ee11720f0c359045d024e2a3809282d717240f083930a5e05ac14a82c303c205361c98424817f053405f42c185ca138a102c0a504090a6613d829881bb037416040c7805a031a0a0c363071d02fe0a080be860b0d9c1824495880e1e3a238c49508e2130207cc1e501f116ee0d183f701b21b52231c15b0066118a02ec415055d016e02e805b002d156e235855a8a870abc1d5c279054d07861d581e10b59097e2358542833b0a14154825e815702ac0ce41b98dfa06e4366407f821a01fa2c5c2770ba60aba271c7f50cd10e562288455072904f62c5813d0b75052e24184e280f304dc3c28078828b021c04481550aa61782099c14b028a04ca2e9c2a7082b02342e940e1882a038229bc12701f50eae1d585368d1f03cc0a94127824e04840a945eb801a1baa2e4c3ab03a614da2c2c7b707ee0f743df456b8bea1bfa107c5af041e162223cc1550ad50cb6235847308f20cb22b5c1390f0a068a2adc47308f211ec1964495873e1bda057c0af03410b862e482e10b990dfe1bf84948a7307840ea85828a4f13842d544d5886a11721d6c31b02a60eb40468016898f0c6c0a98075002d12760ea81e10b090dfe04480870eaa1e3212cc0750ad5095e12b825906960dfa240c4810dca1a62070c2a302a50136070808f0099120639186e70d2911c603b8152840b1efc102855a889b1fd4293420d8ae608342c4425d84ba17ac34a42f785ee1ca2221c2750d4110860a3815102010e9e0a2853887470ddc382438987120e8c1d3841c8763137c208869e84bb09c41318696835b06b412e41158886060c08a429587620a520d6c4450359050e0a48142873b11ec2388420815702ac1ce43bb8e021c0a1d9c48309020fc21d2c483098d067e24e834f0d6502be05780ab0e1e067a1d0c3bb07a10b4e1d083a485830b0422642c38d561a3a14cc29f1012135214ac3b308fe0a520a1c1430265012602482d2802b0bd41a38299002a0d2416340b181620b0a2dac1550b6914d60ea85348bd709ac390455983aa077c2ac439d815e054a089c01502260e7203cc07903010cb6196840e852b17ac2718451081d01ee03d82948e1f088c0a945798092036c12f41b3836616b22afc3450f351106220855f03b61562220c1d903c6) (q (ReplayFast.packedGroup 6 0x154c025817703a6096c03b85410bea006a01ac011070208242a4403382aa1e542f0401b8b5215ec08385888023055400880810112021c00d80bb023a010c0e9856e8037004404480870eaa076c004401180120554008879500b50046004816b031e055405e80330242017c00d8035001208e40b58155031e02f402f80110a0207ac0f9401180be004412c80db01e607cc241814d055200ea01ac009047205ac0c780330242017c01a803902fe083a01dc3f10ace07bc075819c807302f400481550a02154c0b981bb050900d60aa800902d6063c0198121017a006e1218345006a02ec2558349058e0d4c3fc875902fa02f405d8009047205ac0aa83c7040605dc1fb80f3044a17d4376871f0d261c5438986c70e221b6c00d83cd014200e201ac3c7030900ce11c81550f0a083c0aa832b076616cc11c856a803b03940e581b10a0613b401b88030da21bb404d801c8017075c1f84009801205c4004800b00760ab2005c009008a002c11c8033066a00d400c8315008e06b40ba83bb0b1d00d600480450016014c0aa80fd01b214e401a400b8016004406b81270df5011600480590012055415680450076014c07e83c901aa009c043801680a702f407880b2807705540a7803b011a11da022c171001100d62c780530b5900ce3d4800982aa002401980350aba1a443bb8069068a07a201ac0090b6608e42c783f1026600240198035047216cc2da8155065611a4156829f0a8211ac162858d0f1e1dd41088539021e060201ac155028a021c04481bb023a1782019c009006616d427980d7028900ce00487d502aa0ab4195846d08d202ec05e8415054e00cc244817d006a0404063824d04b6063a01ac7d5006612242ae80bd0b6608e406c80f30eaa14e401a8113030100d616284810b1d00ce05e80bb082a0a9c0aa82470216082c3aa813080130c5400480db008a03b2004c31502aa068c01a80cf0066043c004807d01fe02440b980a304de0e5a03ec155006602f409781f90e9a01f428040a3814609ac13486a48147110c397403382aa034c05d80bd014600cc069855d017a033c01a8315047205541d381010e9a140406b8335035a097429c82ad0e1a109405882a68067034c2ae8121025e033c01a823902aa159c0f4820f0065002611e823b0d120f7c004834503d2039c39c826b0d61034e21384f301b21544067803502aa08e404883f10156166a067c315061208e42ce85970b3210b4067858d0a6a0f6c14d40cf8472167400c80cf0b0e034c2bb40358b1e08e40aa81d10242157401a81e904220d141a58567029604ce2fa8132806b07442ae812f006a07e40aa80bd0a021d3411c820f00fb05fc03e41d182aa0c540d180910eee0744229848a812313cc06b8335062a08e404881ac83a308ec1ef8009068a07a40e841418abe05040f4848a83f302ec05e8155014703cc05182568347091c2a881a281db0b6c36b84950d21011606d815509e6095c05d80bd0242011420a822303fa0d343c740b183f20a4425e819b07fe108a051c4150559011e18a815501b610dc02380bb017a028c298841503fa1e3c1a6840701d902b606d8159053e0a8c0588130805700ac05640438056010a091c02b0245065e0158196807b00ac01e42598056096209cc02b027109b601584c084b700ac23a4257805614da12ac02b071d02ae01580aa849b00ac23841278056049a070c02b01c1089601584c6844700ac1d641ad805606b2108c02b0745081601582d283df00ac1d041e980561c120e0c02b054906ee015831a835300ac1eb40a38056028a0d1c02b0a4101be015806e833700ac1e84185805614720b0c02b09cd054e01585ce82a300ac1b941478056107209ec02b081d04c6015815281d700ac1c440cf839e07a420284830bce108c1d2819b075102fe2dc813d0af902ce01581550e15015e14f8256809f13d423c830a806b0bdc019c03304d6098c34d40338e4e09c434e403183f20a8418982aa805700cc01a87a9009e06a402b802b006608f401a402b806a00c4015804f02a2051c07d80ce80af00cc3448034809f00d41ef803382d6013c01a827704fe0a04019815b02ee18bc11286370c76175c311835500ae17e42ff80e90fbe13e202bc0350f3e033a027c47b006a09dc0a882db0c5e09fc14082610066051c07d877b0f3e0d4c1a48637009e1e2c1b783870a4612142eb8623037618aa027c4110c7d00d602b8637009e05c401a85d6809f02fc30b40358c3e015c0758637009e02cc019827306de00d41128211030a136a05fc05701d6187c0988033004618bc0f7826f06d102ce0d4805782e6187c01982250c2e05d42eb80570c5e108405f8271092e110424284b104f2188c0b082cb038202ca02bc1750bae05cc30b861f044a0e4c0d180570ab1068e0ba81730841067e1cf845680af09c4317401d803a03a402b410b82160c042aa874a818b0db41348386802b0f5418f400f802a090c006800f033d029e05384f5018a068c0978205082a16ea0e6c2630795031e0e680c68173073405c40bf803e02fa07ac1cd01e9087e0e684488417023414741f387e215aa0e1c1f30385080e0f5842483fb0b6416b837d04b5076e02f84f2815b14a417a834f0d860b1c24980ac834f09d40d3849b0d89048e0398027058200f43aa812283a31cdc357826d0e79) (ReplayFast.packedGroup 6 0x149402b403187521e8c0188254808301043dc40b38bee01fc0118265016500de31a80370c5100be1b1839f005e1fa420f810308a20542062c379035e0e7c1798360812309a404840ad864216aa050c3150222055c09a407f8c42023403f406982721a8c0b3403580d2022c27580350cd501fe03f85fb014209dc312808b0c610286002836b0fe6176203ec06700d201f2046c6210f3e0012023c62700d217c201dc3cd01420afa017c39f032e0d82015c26f0f01007613783590d020272008c265008e0fa2002c0050bee00ec00887a1005e19043e1823d04ee18c400e808d00550076306801d0c050236312808b864a0c84074826b0c3601a201ec08b01e603dc037403b80221f0c3d0803b090a15741308277007a1a2c2f8403d802200ec242855d04ee09843d08069007a197a034c327064a184201ec6270c4900ee2918631002200bc12183530aba09dc3d086410c72189420880c4805717c400e85e2802300f40088621003e00ec320802b0c6900f63108011007a18d2015c02b0c7900f6318803b0c7a19041af830f00d2144428a84e509be0a1c11782630c72176431481b70c4900ae1af8109061d004631080110c8200ac01e85ed003e023430580d3015a19fc377866b09b20bd4242876b00360a7c32d40ad84c2099c139865b01aa19ca046c5ed003e00ec33a805b034a1992022c01f004a175201ec6410056004404680cf007a17940d285d5004a01142f880ad04c2098c2f180d5853e138c03d82ab066e06ea056c641004a01142f8832506421bbc33f84d909be17a4242850f05ea0bb43b58413053e17742f1806702da176a01ec641003e128413880ad09b219fc242801b007a0354302818d0c0d03560d2843e819f190401d85d9003e09c4056805b0cfe1a0a046c641005603942ec832506420234250403d8cae0694301402b802200ac130803d01ea033c069826f01aa05d433340d581ea17ec01d802500b605d433d40d3807619d43058665004a016a067c03d0582048c00482a3055500ae01d80cf0cea004432080d30c16009433f805b0cd600ac33240d3804e034a067c011004e033c069c12d01ea06e2067c0cf0076183c0698605050e13bc25c40d38c8200440138073053200ac30186070df200740e682830c19033e320801100760c9419080250dde19fc02284df0a1e0bbc072803d050619ec336805b0056199a056c32506421284074808d84e20c1a02dc28709de1dca008c5f7000b1904002805b06b60234011844b002202b4331866b01630c8405585aa815b0234320805b016202b41ad80110c5102c6011835b046e137c28a830f0c6902b619182f50b5102ae19383250b4e163c2d1829f015a1a8c175409184d619f4329408d800a188403fc63106ca1ea42c7863904ea1762033c327064a13da02dc03b0c7900de03383270646184c02d401d864a0c8413484110c66189a007c661064e06dc14f85f304e2164a002c03b000a003c32a80230122198433a82610076190402286e90cf6136414184850155003e130803b0c8209dc13f86610cf6033c33a400584c2190419383250642001413b827f050218c403f801d08220bb4284850d090a1394289862705160c3c007401d864e0c9432f85f1006e092c27584e90a2a13c4145830f003901fe1938325011a13ac058807f0cbd02c619283210822189c176864f0cb102361928321091a143c1e282ed082219b2007c657001e197200ec635001e18a2002c621016209e4320835b04c20c8c1908023011a007434384df0a2a001432b809b061e0aa432e82f50b6d00161308023003a137429584d9090a19041ad8687011a02c41418327064a092c124801b000a0cfc2f28085099a135c08b84470bde026c154831c816319041ad8261064e0c8c192832101a6194c011808d01220074343865f09b2137433384850a56092419f84d70cee0bd4058809a81a7098432086210046024400e80450d0a1362067c62706ae10442428523018902ce023801c81630aa42db40ab803617ca051c32101360aa42d5409b864e168a048c08d04c219041af8687004600ec193832304f21ba404d84df0cf6199c28a830f053e024433b409b8c820d7c343802300760c9c19186e9008a137c33a86650a2a0c3c14f867101230bd42d2408d84c21904011867f007619bc00e84d9090a023432c82790cda0114335408d84c2189c00d866d050617a203fc24b006e17c203ec64302de177a034c3250642104413782ed05e20782022c3250642011202dc32306421852008c0110511011e3b28626808b09bc1d886e8807719040c4861d0b9206d430c403984ca189a01ac48d013900761ae823280370c9c192803704ce092a008c4e509b212b2005c7750f66056424181c10b650026004805f003613cc06b81450b6a0c543488011043208e400580d705520cd402481f10af2111409e400b801208e400883c700be006c27980d7028a055400582190aa202ac08b805f0d7203fc0b9801c8037002402f801102aa02f4097811f065611a4154801b048609dc1a383490faa1e2c1818293006a047c09580bd017605541d38043030601fa01ac239002204bc08f8155065611a4004801b04ee1f5405e824306921e2c1818219078e074c0c0401b801200440978155065611a42d98219078e047c05a805f041208e401a82850376)))) (q (q (ReplayFast.packedGroup 6 0xadc19e8234800f002c00380f50002189413d8040800f17641378359064a0c8400f823509b2137c27d850f05de0394001c00b06460c9431682b901320f0a000c2450002000c003807f001e13fc023848509b200342f484910cd90036006800f00fe01140038003048a13fc023848509b21e0400780070ce6183404585f0801b001c0018245001e00141e9828500161e2c008800d065e002a006c0a9005a00340268016802302a400287d907a61e2c122800b03ea1ecc2358473081210a43a081a107e20474182845e801f0004316800f0016009c2fd80f50fb5003e03f8007002218e2003c381000d003605484630ebd001e005808106a1000e002836b0e86002a000c00b000a0ad4001800106d61e7c25a860b0fe6098401a85ec8003000431040038002002c1928321000613f425b850b00ce003400786010c86022c00385df05de189c013803f01ca194c1418060801f000c27e84b7001600141b587a1096a1fcc1308046801b13f425b8001000a1e7c0338643000e189c03e8652800f09ac13485df02de194a001c001000a0c9c1918325013a0ae415b800701320d0412884eb0a1e000c1308269001a08fc048400d801618043d0860c80070c9419082ef01ca002c1e1800b000a1fc43004001864e0c8c192800d04c6000415c82b7000600a2000c327064a13f424684b709be0924125833b0001003600784d9090a0032007c323064a003c04e803b05720adc001833d046a0984133800b0c1617b4325802d043e03d405c8708801f13f425b800d8036019c01c85ed0c8a05bc339400b800a17dc03f800b006e0054007800d003a182c04e801109fa123433984b709be006c03387790bda191433a8283018900760068015001e17dc03f8023064e0c8c1928263003a0ae415b8029800e0cf436f824a803b01fc00a800f04c617dc0118327064a13f424684b709be07ec124400d802a003c0028037001a02b419b802f001601fc303866b0116004413185e90cda0a0c1b18028801f001401b800d015a0cdc017800b0bee01fc01186030cb6003c32c801d0cbd00be17a86c304d9003e00780ad000a0d8c027802986461664056800d006e0014192831305ea01a42cb400f806e0034130802905ea02c2006c00b001a028c01b807f0bee0014007860d005e183c3bc84d9090a005402d8602802b00dc14f809a801f01fc005800d0c16028c137858e801b028c056803706460ab4150829f001a00c43ea82410b52120c20180dd03510036051800d015a002c19281f70142015c2ba400d806e01fc193800f001a0054338867704de004432e829f0b2500560568005006e0e7c00a87cf0bee046c2b9400d8bee01fc0118323064219e433a867b001a10ec015400f806e01fc0028323064200bc33c8675001a0c4428a84df0462098c007405b8036019c2ea816f0bf900de2fb805b001600dc2fd405b8c6202b40148313061201fc2fb80770512139426c83290bee01fc011800507c2119402d83990b5d01de05680290626002c050830900fe17dc00283e108ca0c9c30285730b4616bc08c82a9089e163c2a782710fd9015e2fb811b023219740598548801b002c2fb860f023619e2005c0ad013600a4154800d02b20014167805707e2100c0054057864a169a027c2a9013500360148057001a013c0614057862a030a027c54102ae11a41954029864616a2006c029001a013c00240138a2e0024009404f8766013c1f885b30f9e030a027c2390f26030a014c327064216fc14f802900ae0c841ba857c80530a7c15182a100ae02d403f822d000a0c8402787d905fe0c04105828d014a01dc20181470a0e00a403d40a58642015c00287b302a6156c1b1807b825213fc2c84077864216e400283e100ee1592027c29f001a015c191832105aa0b5c23981490606172a018c2d504be0b5a00ac36708aa0ed2006c0050442026c150829f002a0aa4018819f001900c60028335033602ac32d80b3006219ca006c00501360a8400a833503360aa4110800d0062013a00ac3250642171404d829f002a001411080b507c20c8435186d70aca15f42dc807783660322027c5f700fe008c337864d0cea19ec01d853d005500560028221002a149419383250b790056002822100fe08b41918325053e0b7400a8057009e170a02bc32506421712027c26104420a7c16e82fb051a0bf415182a1066e0cd418980e10de6182406f87b905c6050200ac077000a088414f82dd064a0c8415485c4801b001419283210ea20f5418c8057009e0884053800d00ee005414f82a905ba171200ac07b052e02941a38015061901de0028221064e0c9403b85250b2901de002822106460c9419082a3053e0b742cf85a105fa0cdc18a86f30185013e00287510632015c1918325009e01dc3e980d7019e167a03bc0770009013e00287510632013c00683d501a61e2c20580d901aa1a3406cc0050ea20f5418c80d30ad21e2a069c323064a0c843e980d7053e0aa406c404f86320f5427a804f0616087400c83f080af0984002807f045a015c06940d985ba174206bc32706460c9429285c081a7001418c875101a601de06b800d00ee023e04784f481af0f543a8878b0816038c06b829f05b5035e15580d5852e0ecc10240d3864e0c8c3e981f70b4a033e14f82dc80af09841ea87510442029c014803109fe) (q (ReplayFast.packedGroup 5 0x6440058006803312ec06680130b1e16b41fd81dd0f920aa42d18005085606540c88801001705e40058105040e1622007c00f01ca004c2c7852f0b5a10bc0f1822b08b2007c265400f83be1bd2001c0130b1e017c007800302aa03e429c4013802616b41c282e88027121c00c82f90af6004c0f581d5042608ac37a84d30946007200cc56100aa077c0e3401780060dfa007c00303ad0026001815501f600cc04481428007000c05e80bb002e03cc004805d024d000e00b85c90032005c07981e503d602ec05e800902aa003c02e8002801f074c3c28749026e043400780ef013d003e08880bf0bea003c2d44019802e02ec05e8023082a009a00bc1550036009400b801904060c640e7802b005205da015c1850932058a013c009055d0096013815b005200240aa802b004a163408084370dea032c017802d0b8e15fc10a83fb039100b616f802d0b0500be2c085c5005b106c3eb4025804a00242e68029004a00240aa802d086e0b82016c4e1005714e4014874c804f009c014c00900be01642a986e100a5009605d80bd0012009402f805902d2014a013c01b02ed00963a68027003605dc03c804b0509006e03a802702aa017c0b983a70ee202ec05e80430b1a018c1c9826102d6021c00d87b7015e08640bf80248037045c1f8853900361d6c16180850de1009e00482b28027002400940258f7e043c1ee81fe804703dc12d401b8d82006c363401f89761b8a00ec09704ea152200dc1ab0d7d005e1a2834d08020fd2009c013002b07ac156805f0a3e075c1c9814d0f2e1e7c024828480270be42b681d5055215c411584d309a2128c2968097078209d40f586f4802305ac0c7400f857616ba006c02d007a1132000c00102c9002e00081c2800f000409f4005800212ba001c0f301ee031a000c63100fe000c012800104e20c9419080e905de143c26f823506ba002c0c5863c800317640ba800b0002001c0728639000601fc0128325064209bc183802a8003000431240038002002c0028003001a1804301836b04ee12d2006c08d00070004005800500060f4c2fd802d0f160034007801300de004406d82d10ca204ac0604013801600b40548013002d0046005800507a61e2c0168001064e01b40398071011e01bc16886490c8e01ac32b400f82b2055c060400d801602a4007800d024a1d02007c00b015200b420a868c801b002c0068149018d0036005800507a61e2c016813102c20cbc3ab4003800617ea003c27b0671000e0038001064a0c8431c86250c5a09e41bb81750bb2007c138800d05de0bb4072840d000606bc246863d09be1dca006c323064a142428784fb09be) (ReplayFast.packedGroup 4 0x15842d681d30456132c25d819309a61324009858f085e0b9c2b48371001500062d6800303a608ac26584bb0326134429684d30992133c29f84c30f7a05e40b880130b1e06fc1fd800102ba057c0f680d108560e6c072800f002a005c20b8383003200240088201010200342c4820d01261b240bd82268033000c0e9822b099612ec0c9815f02ba133c25f87bd02e208240c380190b12086c08a85af085a16a200cc39b037a05ec2188021091d005e1f383e507c610441d783bc802b000c0e9822b099e1ef4000839b099612ec0c9815f07f614fc009858f02d6066413e841907060f8c1d78718801f000c0f2857b03a6004c2c7819502761ec42d386d7048a094c005c29d0b45000e001822b09a214b41e0800b0ac2004c2c780030456132c25d819302b6017c0e2400380161584007822909a6132c2688433094612ec29680150b56000c19980950326025c1df83c10ae6020c1aa81a6802b004c2c783c70a720aa400a400f8026163c005856100be082400b82130ae5002e00584bb0996077c115400b8dc6003c2bd81df01ca002c22c82170a4d003e00585ab03b208ac270800b0b560394009858f042e06cc20183930d9e01942d7400b8026163c007857b03b2033411584cf09a6132c26184bb00320e4c24183ed0efa169c3e687b1032a))) (q (ReplayFast.packedGroup 2 0x148c1df83c106aa0e1a004c0010026163c201800303d615840e9822b09a61324251843302e605c414e85a304a60aa41dc82850b560dec199809701d21b2a000c00303a608ac26584bb0326134c26480130b1e16b4000857b03ca158400484e10b5600341b882a90015003605b80508013000c000857b03ca) (q (ReplayFast.packedGroup 1 0x15ec0668007020a00241fe87b1094e00140ca83310b11002600181d30456132c25d81930002079c2bd815f02ba1034268852d0026169c004824f090a) (ReplayFast.packedGroup 0 0x6074c11587bd099e134c2658179098600040f581e70ac2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13079 : (runProg 6 (evenMask 217) (s13079,get4 s13079 0) p13079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h38 h42 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4593 u38 38) u42 42) u102 102) u106 106)
  have u81 := (R (R (R (R Z4594 u38 38) u42 42) u102 102) u106 106)
  have u33 := (R (R (R (R Z4595 u38 38) u42 42) u102 102) u106 106)
  have u97 := (R (R (R (R Z4596 u38 38) u42 42) u102 102) u106 106)
  have u8 := (R (R (R (R (R Z4869 u38 38) u42 42) u72 72) u102 102) u106 106)
  have u23 := (R (R (R (R (R Z5474 u38 38) u42 42) u87 87) u102 102) u106 106)
  have u26 := (R (R (R (R (R Z5552 u38 38) u42 42) u90 90) u102 102) u106 106)
  have u32 := (R (R (R (R (R Z5718 u38 38) u42 42) u96 96) u102 102) u106 106)
  have u56 := (R (R (R (R (R Z5799 u38 38) u42 42) u102 102) u106 106) u120 120)
  have u7 := (R u23 (R u15 (R u8 Z308 8) 15) 23)
  have u16 := (R u32 (R u15 (R u8 Z766 8) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u55 := (R u63 (R u56 (R u23 Z2815 23) 56) 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have good : Claims4 f s13079 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1495,(R u127 Z3049 127),Z6131⟩,⟨Z247,(R u104 Z1857 104),(R u127 Z3293 127),(R (R Z6749 u18 18) u82 82)⟩,⟨(R Z616 u108 108),Z2339,Z3703,(R (R Z7248 u18 18) u82 82)⟩,⟨(R (R Z1075 u81 81) u87 87),Z2647,(R (R Z5634 u42 42) u106 106),(R (R Z1075 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1549 u90 90) u96 96),(R Z3118 u108 108),(R (R Z6195 u18 18) u82 82)⟩,⟨(R u1 Z426 1),(R u104 Z2006 104),Z3380,Z6839⟩,⟨Z704,(R u63 (R u15 Z2411 15) 63),Z3774,Z7643⟩,⟨(R (R Z1285 u81 81) u90 90),(R u113 Z2738 113),Z5775,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1762 u97 97) u106 106),(R u127 Z3165 127),(R (R Z6231 u18 18) u82 82)⟩,⟨(R Z507 u106 106),Z2122,Z3572,(R (R Z6905 u18 18) u82 82)⟩,⟨(R u79 Z742 79),(R u49 Z2515 49),Z3861,(R u79 Z742 79)⟩,⟨Z1343,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u55 55) 56) u64 64),Z5823,Z1343⟩⟩,⟨⟨(R Z189 u72 72),Z1818,Z3228,Z6595⟩,⟨(R u79 Z556 79),Z2249,Z3639,(R (R Z7201 u18 18) u82 82)⟩,⟨(R (R Z941 u17 17) u20 20),(R u113 Z2568 113),(R (R (R (R Z5022 u38 38) u42 42) u102 102) u106 106),(R (R Z941 u17 17) u20 20)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z2965,Z5994,(R u32 (R u26 Z1407 26) 32)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1500,(R u127 Z3061 127),(R Z6150 u108 108)⟩,⟨(R u86 Z290 86),(R (R Z1893 u33 33) u38 38),Z3320,(R (R Z6755 u18 18) u82 82)⟩,⟨Z643,Z2348,Z3725,(R (R Z7256 u18 18) u82 82)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z2681,(R (R (R (R Z5673 u38 38) u42 42) u102 102) u106 106),(R u88 (R u86 Z1117 86) 88)⟩⟩,⟨⟨(R u65 Z63 65),(R (R u32 (R (R (R Z1630 u16 16) u24 24) u31 31) 32) u64 64),(R Z3123 u108 108),(R (R Z6203 u18 18) u82 82)⟩,⟨(R u65 Z441 65),(R u104 Z2061 104),Z3434,Z6850⟩,⟨Z712,(R u127 (R u79 Z2437 79) 127),Z3810,(R Z7692 u108 108)⟩,⟨(R u26 Z1291 26),(R u113 Z2745 113),(R (R (R (R Z5797 u38 38) u42 42) u102 102) u106 106),(R u26 Z1291 26)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1786 u33 33),Z3185,Z6415⟩,⟨(R (R Z511 u90 90) u106 106),Z2189,Z3613,(R (R Z7042 u18 18) u82 82)⟩,⟨(R u79 Z747 79),(R u113 Z2527 113),Z3868,(R u79 Z747 79)⟩,⟨(R Z1366 u31 31),(R u49 Z2927 49),(R (R Z5842 u42 42) u106 106),(R Z1366 u31 31)⟩⟩,⟨⟨(R u1 Z211 1),Z1826,(R u127 Z3248 127),Z6622⟩,⟨Z580,Z2261,Z3645,(R (R Z7224 u18 18) u82 82)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R u113 Z2573 113),(R (R Z5036 u42 42) u106 106),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1430,(R Z2986 u42 42),Z6007,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u26 Z1507 26),Z3085,(R (R Z6170 u18 18) u82 82)⟩,⟨(R (R Z349 u72 72) u87 87),Z1913,Z3326,(R (R Z6762 u18 18) u82 82)⟩,⟨(R u79 Z648 79),(R (R Z2370 u38 38) u42 42),Z3742,(R (R Z7264 u18 18) u82 82)⟩,⟨(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55),(R u84 Z2688 84),(R (R Z5757 u38 38) u102 102),(R (R (R (R u23 (R Z1153 u7 7) 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1734 u33 33) u38 38) u42 42),(R u63 Z3137 63),(R (R (R Z6215 u18 18) u82 82) u108 108)⟩,⟨(R u65 Z450 65),(R (R u104 (R Z2081 u72 72) 104) u120 120),Z3498,Z6871⟩,⟨Z717,(R (R (R Z2478 u16 16) u40 40) u64 64),Z3829,(R Z7760 u108 108)⟩,⟨(R u26 Z1298 26),(R u86 Z2788 86),(R (R Z5802 u38 38) u102 102),(R u26 Z1298 26)⟩⟩,⟨⟨(R u8 Z146 8),(R Z1791 u33 33),Z3208,Z6499⟩,⟨(R u15 Z524 15),Z2230,Z3617,(R (R Z7052 u18 18) u82 82)⟩,⟨(R u79 Z752 79),(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3880,(R u79 Z752 79)⟩,⟨Z1392,(R u113 Z2943 113),Z5853,Z1392⟩⟩,⟨⟨(R u65 Z226 65),Z1833,(R u127 Z3252 127),(R Z6675 u108 108)⟩,⟨Z593,Z2295,Z3665,(R (R Z7228 u18 18) u82 82)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R u49 Z2610 49),(R (R Z5148 u38 38) u102 102),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1452,(R (R Z3014 u90 90) u106 106),Z6019,Z1452⟩⟩⟩,⟨⟨⟨Z35,(R u86 Z1534 86),(R Z3094 u64 64),(R (R Z6187 u18 18) u82 82)⟩,⟨Z406,(R (R Z1922 u97 97) u102 102),Z3352,Z6826⟩,⟨Z688,Z2390,Z3762,(R (R (R Z7285 u18 18) u82 82) u108 108)⟩,⟨(R u26 Z1238 26),(R u49 Z2707 49),(R (R Z5769 u42 42) u106 106),(R u26 Z1238 26)⟩⟩,⟨⟨(R u1 Z104 1),Z1754,(R u127 Z3154 127),(R (R Z6223 u18 18) u82 82)⟩,⟨(R Z481 u42 42),(R (R Z2105 u33 33) u42 42),Z3525,(R (R Z6884 u18 18) u82 82)⟩,⟨Z722,(R Z2503 u108 108),Z3847,Z7784⟩,⟨(R u26 Z1307 26),(R u127 Z2849 127),(R (R Z5812 u38 38) u102 102),(R u26 Z1307 26)⟩⟩,⟨⟨(R u84 Z175 84),(R Z1813 u97 97),Z3221,Z6579⟩,⟨(R u79 Z544 79),(R Z2238 u108 108),Z3632,(R (R Z7186 u18 18) u82 82)⟩,⟨(R u79 Z791 79),(R u49 Z2544 49),Z4981,(R u79 Z791 79)⟩,⟨(R u32 Z1400 32),(R u113 Z2953 113),(R (R Z5963 u18 18) u82 82),(R u32 Z1400 32)⟩⟩,⟨⟨(R u65 Z237 65),(R u104 Z1850 104),(R u127 Z3257 127),Z6695⟩,⟨Z612,Z2328,Z3686,(R (R Z7237 u18 18) u82 82)⟩,⟨Z1023,(R u113 Z2624 113),Z5615,Z1023⟩,⟨(R Z1470 u31 31),(R u63 Z3024 63),(R (R Z6102 u18 18) u82 82),(R Z1470 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1496,(R u127 Z3050 127),Z6135⟩,⟨(R u8 Z258 8),(R u104 Z1863 104),(R u127 Z3296 127),(R (R Z6751 u18 18) u82 82)⟩,⟨(R Z617 u108 108),Z2344,Z3706,(R (R (R Z7252 u18 18) u82 82) u108 108)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R u56 Z2658 56),(R (R Z5636 u42 42) u106 106),(R u88 (R u86 Z1104 86) 88)⟩⟩,⟨⟨(R u1 Z42 1),(R u127 (R u79 Z1595 79) 127),(R Z3120 u108 108),(R (R Z6198 u18 18) u82 82)⟩,⟨(R u65 Z434 65),(R u104 Z2007 104),Z3397,(R Z6843 u108 108)⟩,⟨Z706,(R u63 (R u15 Z2417 15) 63),Z3793,Z7649⟩,⟨(R (R Z1286 u81 81) u90 90),(R u113 Z2739 113),(R (R (R (R Z5789 u38 38) u42 42) u102 102) u106 106),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1763 u97 97) u102 102) u106 106),(R u127 Z3166 127),Z6255⟩,⟨(R (R Z508 u90 90) u106 106),(R (R Z2131 u97 97) u106 106),Z3575,(R (R Z6906 u18 18) u82 82)⟩,⟨(R u79 Z743 79),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3863,(R u79 Z743 79)⟩,⟨Z1355,Z2912,(R (R Z5838 u42 42) u106 106),Z1355⟩⟩,⟨⟨Z194,Z1820,Z3229,Z6607⟩,⟨(R u79 Z557 79),Z2250,Z3641,(R (R Z7218 u18 18) u82 82)⟩,⟨(R (R Z969 u81 81) u87 87),(R u113 Z2569 113),(R (R Z5023 u38 38) u102 102),(R (R Z969 u81 81) u87 87)⟩,⟨(R u32 Z1413 32),(R u26 Z2969 26),Z5995,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u26 Z1501 26) 32),(R u127 Z3063 127),(R Z6151 u108 108)⟩,⟨(R (R Z295 u72 72) u102 102),(R (R Z1894 u33 33) u38 38),Z3321,(R (R Z6756 u18 18) u82 82)⟩,⟨(R u79 Z645 79),Z2351,Z3726,(R (R Z7257 u18 18) u82 82)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R u84 Z2682 84),(R (R Z5676 u38 38) u102 102),(R u88 (R u86 Z1118 86) 88)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32) u64 64),Z3124,(R (R Z6210 u18 18) u82 82)⟩,⟨(R u65 Z446 65),(R u104 (R (R Z2078 u72 72) u102 102) 104),Z3437,(R Z6851 u108 108)⟩,⟨Z714,(R u127 (R u79 Z2443 79) 127),Z3813,(R Z7700 u108 108)⟩,⟨(R u26 Z1292 26),Z2753,(R (R (R (R Z5798 u38 38) u42 42) u102 102) u106 106),(R u26 Z1292 26)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1787 u33 33),Z3194,(R Z6431 u108 108)⟩,⟨Z512,Z2191,Z3614,(R (R Z7044 u18 18) u82 82)⟩,⟨(R u79 Z748 79),(R u113 Z2530 113),Z3874,(R u79 Z748 79)⟩,⟨Z1369,(R u49 Z2930 49),(R (R Z5843 u42 42) u106 106),Z1369⟩⟩,⟨⟨(R u1 Z213 1),Z1827,(R u127 Z3249 127),(R Z6655 u108 108)⟩,⟨Z585,Z2262,Z3647,(R (R Z7225 u18 18) u82 82)⟩,⟨(R u84 Z1004 84),(R u113 Z2575 113),(R (R Z5040 u42 42) u106 106),(R u84 Z1004 84)⟩,⟨(R u84 Z1440 84),Z2992,(R Z6010 u108 108),(R u84 Z1440 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 (R u26 Z1512 26) 32),Z3087,(R (R Z6174 u18 18) u82 82)⟩,⟨(R (R (R u8 (R Z374 u7 7) 8) u16 16) u24 24),(R (R Z1918 u97 97) u102 102),Z3327,(R (R Z6763 u18 18) u82 82)⟩,⟨(R u79 Z658 79),Z2377,Z3745,(R (R Z7271 u18 18) u82 82)⟩,⟨(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55),(R u84 Z2693 84),(R (R Z5761 u42 42) u106 106),(R (R (R (R u23 (R Z1154 u7 7) 23) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z88,(R (R Z1735 u33 33) u38 38),(R u63 Z3140 63),(R (R Z6218 u18 18) u82 82)⟩,⟨(R u65 Z452 65),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z3505,(R Z6875 u108 108)⟩,⟨Z718,(R (R (R Z2479 u16 16) u40 40) u64 64),Z3830,(R Z7762 u108 108)⟩,⟨(R u26 Z1300 26),(R u86 Z2797 86),(R (R Z5803 u38 38) u102 102),(R u26 Z1300 26)⟩⟩,⟨⟨(R u8 Z152 8),Z1796,Z3209,Z6559⟩,⟨(R u15 Z531 15),Z2235,Z3618,(R (R Z7173 u18 18) u82 82)⟩,⟨(R u79 Z757 79),Z2541,Z3881,(R u79 Z757 79)⟩,⟨Z1394,(R u113 Z2946 113),(R (R Z5887 u18 18) u82 82),Z1394⟩⟩,⟨⟨(R u65 Z227 65),Z1834,(R u127 Z3253 127),(R Z6679 u108 108)⟩,⟨Z594,Z2314,Z3666,(R (R Z7229 u18 18) u82 82)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R u113 Z2621 113),(R (R (R (R Z5158 u38 38) u42 42) u102 102) u106 106),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1464,(R (R Z3015 u90 90) u106 106),Z6023,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u86 Z1535 86),(R Z3096 u64 64),(R (R Z6190 u18 18) u82 82)⟩,⟨(R u1 Z414 1),Z1977,Z3357,Z6829⟩,⟨Z689,(R (R Z2395 u102 102) u106 106),Z3763,(R (R (R Z7286 u18 18) u82 82) u108 108)⟩,⟨Z1274,(R u49 Z2718 49),(R (R Z5772 u42 42) u106 106),Z1274⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1759 u97 97) u102 102) u106 106),(R u127 Z3162 127),(R (R Z6226 u18 18) u82 82)⟩,⟨Z486,(R (R Z2107 u33 33) u42 42),Z3536,(R (R Z6901 u18 18) u82 82)⟩,⟨Z723,(R u49 Z2509 49),Z3848,(R Z7788 u108 108)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R Z2855 u87 87) u120 120),(R (R Z5813 u38 38) u102 102),(R u26 (R Z1310 u18 18) 26)⟩⟩,⟨⟨Z176,(R Z1814 u97 97),Z3222,(R Z6583 u108 108)⟩,⟨(R u79 Z545 79),(R Z2240 u108 108),Z3633,(R (R Z7187 u18 18) u82 82)⟩,⟨Z917,(R u49 Z2546 49),(R (R Z4982 u38 38) u102 102),Z917⟩,⟨(R u32 Z1401 32),(R u113 Z2955 113),Z5967,(R u32 Z1401 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u104 Z1851 104),(R u127 Z3259 127),Z6703⟩,⟨(R Z613 u108 108),Z2329,Z3697,(R (R Z7239 u18 18) u82 82)⟩,⟨(R u23 Z1037 23),(R u113 Z2632 113),(R (R (R (R Z5618 u38 38) u42 42) u102 102) u106 106),(R u23 Z1037 23)⟩,⟨Z1478,(R u63 Z3025 63),(R (R Z6103 u18 18) u82 82),Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1497,(R u127 Z3051 127),Z6139⟩,⟨(R (R Z272 u22 22) u38 38),(R Z1868 u108 108),Z3318,(R (R Z6753 u18 18) u82 82)⟩,⟨Z618,Z2345,Z3719,(R (R Z7254 u18 18) u82 82)⟩,⟨(R u86 Z1111 86),(R u56 Z2664 56),Z5648,(R u86 Z1111 86)⟩⟩,⟨⟨(R u1 Z44 1),(R u127 (R u79 Z1598 79) 127),(R Z3121 u108 108),(R (R Z6199 u18 18) u82 82)⟩,⟨(R u65 Z437 65),(R u104 Z2009 104),Z3399,Z6845⟩,⟨Z708,(R u63 (R u15 Z2420 15) 63),Z3794,Z7657⟩,⟨(R Z1287 u81 81),(R u113 Z2743 113),(R (R Z5791 u38 38) u102 102),(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),Z1765,Z3175,(R Z6275 u108 108)⟩,⟨(R (R Z509 u90 90) u106 106),(R (R Z2133 u97 97) u106 106),Z3589,(R (R Z6915 u18 18) u82 82)⟩,⟨(R u79 Z744 79),(R u113 Z2525 113),Z3864,(R u79 Z744 79)⟩,⟨Z1356,(R u49 Z2920 49),(R (R Z5839 u42 42) u106 106),Z1356⟩⟩,⟨⟨(R u1 Z200 1),Z1821,(R u63 Z3239 63),(R Z6611 u108 108)⟩,⟨Z565,Z2251,Z3642,(R (R Z7219 u18 18) u82 82)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R u113 Z2570 113),(R (R Z5025 u38 38) u102 102),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u84 Z1428 84),(R u26 Z2978 26),Z5999,(R u84 Z1428 84)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u32 Z1503 32),Z3071,Z6159⟩,⟨(R u79 Z341 79),Z1911,Z3324,(R (R (R Z6759 u18 18) u82 82) u108 108)⟩,⟨(R u79 Z646 79),Z2364,Z3727,(R (R (R Z7260 u18 18) u82 82) u108 108)⟩,⟨(R u86 Z1122 86),(R u84 Z2683 84),(R (R Z5692 u42 42) u106 106),(R u86 Z1122 86)⟩⟩,⟨⟨(R u65 Z66 65),Z1712,(R u63 Z3127 63),(R (R Z6211 u18 18) u82 82)⟩,⟨(R u65 Z447 65),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),Z3445,Z6853⟩,⟨Z715,(R u127 (R u79 Z2446 79) 127),Z3823,(R Z7736 u108 108)⟩,⟨(R u26 Z1294 26),(R u56 Z2764 56),(R (R (R (R Z5800 u38 38) u42 42) u102 102) u106 106),(R u26 Z1294 26)⟩⟩,⟨⟨Z139,(R Z1788 u33 33),(R Z3198 u64 64),Z6443⟩,⟨(R u15 Z518 15),Z2212,Z3615,(R (R (R Z7048 u18 18) u82 82) u108 108)⟩,⟨(R u79 Z749 79),(R u113 Z2531 113),Z3875,(R u79 Z749 79)⟩,⟨Z1389,(R u49 Z2932 49),(R (R Z5849 u42 42) u106 106),Z1389⟩⟩,⟨⟨(R u65 Z221 65),Z1828,(R u127 Z3250 127),Z6663⟩,⟨(R Z588 u16 16),(R Z2263 u42 42),Z3649,(R (R Z7226 u18 18) u82 82)⟩,⟨(R u84 Z1005 84),(R u49 Z2597 49),(R (R Z5118 u38 38) u102 102),(R u84 Z1005 84)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z3012 u106 106),(R Z6011 u108 108),(R (R Z1443 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 (R u26 Z1513 26) 32),Z3091,(R (R Z6182 u18 18) u82 82)⟩,⟨(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z1919 u97 97) u102 102),Z3328,Z6819⟩,⟨(R u79 Z660 79),Z2378,Z3746,(R (R Z7282 u18 18) u82 82)⟩,⟨Z1235,(R Z2694 u120 120),Z5762,Z1235⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1736 u33 33) u42 42),(R u127 Z3151 127),(R (R Z6219 u18 18) u82 82)⟩,⟨Z459,Z2083,Z3506,(R Z6877 u108 108)⟩,⟨Z719,(R u104 Z2494 104),Z3831,Z7767⟩,⟨(R u26 Z1301 26),(R (R Z2800 u102 102) u120 120),(R (R Z5805 u38 38) u102 102),(R u26 Z1301 26)⟩⟩,⟨⟨(R u8 Z159 8),Z1809,Z3214,Z6563⟩,⟨(R u79 Z539 79),(R Z2236 u108 108),Z3619,(R (R Z7177 u18 18) u82 82)⟩,⟨(R u79 Z785 79),(R u49 Z2542 49),Z3885,(R u79 Z785 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R u113 Z2947 113),Z5959,(R u32 (R u26 Z1395 26) 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1838,(R u127 Z3254 127),(R Z6683 u108 108)⟩,⟨Z602,Z2326,Z3668,(R (R (R Z7233 u18 18) u82 82) u108 108)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R u113 Z2622 113),(R (R Z5159 u38 38) u102 102),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1465,(R (R Z3016 u90 90) u106 106),(R (R Z6034 u18 18) u82 82),Z1465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1536,Z3099,(R (R Z6191 u18 18) u82 82)⟩,⟨(R u1 Z415 1),(R (R (R Z2002 u7 7) u40 40) u55 55),Z3359,Z6830⟩,⟨Z702,(R Z2398 u102 102),Z3765,(R (R Z7291 u18 18) u82 82)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u49 Z2719 49),(R (R Z5773 u42 42) u106 106),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1760 u97 97) u102 102) u106 106),(R u127 Z3163 127),(R (R Z6227 u18 18) u82 82)⟩,⟨Z496,(R (R Z2108 u33 33) u42 42),Z3563,(R (R Z6902 u18 18) u82 82)⟩,⟨(R u15 Z731 15),(R u49 Z2511 49),Z3854,(R Z7834 u108 108)⟩,⟨(R u26 Z1311 26),(R (R u56 (R (R Z2881 u24 24) u55 55) 56) u64 64),(R (R Z5817 u42 42) u106 106),(R u26 Z1311 26)⟩⟩,⟨⟨Z182,(R Z1815 u97 97),Z3225,Z6587⟩,⟨(R u79 Z551 79),Z2241,Z3635,(R (R Z7190 u18 18) u82 82)⟩,⟨(R u23 Z934 23),(R u49 Z2547 49),(R (R Z5014 u42 42) u106 106),(R u23 Z934 23)⟩,⟨Z1404,(R u113 Z2956 113),Z5983,Z1404⟩⟩,⟨⟨(R u65 Z239 65),Z1854,(R u127 Z3263 127),(R (R Z6714 u18 18) u82 82)⟩,⟨(R Z614 u108 108),Z2330,Z3699,(R (R (R Z7243 u18 18) u82 82) u108 108)⟩,⟨(R (R Z1048 u17 17) u22 22),(R u113 Z2634 113),(R (R Z5621 u38 38) u102 102),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1491,(R u63 Z3037 63),Z6107,Z1491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1499,(R u127 Z3056 127),Z6147⟩,⟨(R u86 Z281 86),(R (R Z1892 u33 33) u38 38),Z3319,(R (R Z6754 u18 18) u82 82)⟩,⟨(R u15 Z634 15),Z2347,Z3722,(R (R Z7255 u18 18) u82 82)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z2671 u20 20),(R (R Z5665 u42 42) u106 106),(R u88 (R u86 Z1116 86) 88)⟩⟩,⟨⟨(R u65 Z62 65),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R Z3122 u108 108),(R (R Z6202 u18 18) u82 82)⟩,⟨(R u65 Z440 65),Z2029,Z3413,Z6847⟩,⟨Z710,(R u63 (R u15 Z2421 15) 63),Z3799,Z7688⟩,⟨(R u26 Z1289 26),(R u113 Z2744 113),(R (R (R (R Z5796 u38 38) u42 42) u102 102) u106 106),(R u26 Z1289 26)⟩⟩,⟨⟨(R u65 Z128 65),Z1774,Z3177,Z6315⟩,⟨(R (R Z510 u90 90) u106 106),(R (R Z2134 u97 97) u106 106),Z3593,(R (R Z6916 u18 18) u82 82)⟩,⟨(R u79 Z745 79),(R u113 Z2526 113),Z3866,(R u79 Z745 79)⟩,⟨(R Z1364 u31 31),(R u49 Z2921 49),(R (R Z5841 u42 42) u106 106),(R Z1364 u31 31)⟩⟩,⟨⟨(R u1 Z201 1),Z1822,(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u64 64),Z6619⟩,⟨Z579,Z2252,Z3644,(R (R (R Z7222 u18 18) u82 82) u108 108)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R u113 Z2572 113),(R (R Z5027 u38 38) u102 102),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u84 Z1429 84),(R u26 Z2980 26),Z6006,(R u84 Z1429 84)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1504 32),Z3079,Z6163⟩,⟨(R u79 Z344 79),Z1912,Z3325,(R (R Z6761 u18 18) u82 82)⟩,⟨(R u79 Z647 79),(R (R Z2369 u38 38) u42 42),Z3729,(R (R Z7262 u18 18) u82 82)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z2687,(R (R (R (R Z5754 u38 38) u42 42) u102 102) u106 106),(R u86 (R Z1127 u82 82) 86)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1733 u33 33) u38 38) u42 42),(R u63 Z3128 63),(R (R (R Z6214 u18 18) u82 82) u108 108)⟩,⟨(R u65 Z449 65),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z3465,(R Z6869 u108 108)⟩,⟨Z716,(R u127 (R u79 Z2447 79) 127),Z3827,Z7738⟩,⟨(R u26 Z1295 26),(R (R Z2778 u22 22) u38 38),(R (R (R (R Z5801 u38 38) u42 42) u102 102) u106 106),(R u26 Z1295 26)⟩⟩,⟨⟨Z141,(R Z1789 u33 33),(R Z3200 u64 64),(R Z6474 u108 108)⟩,⟨(R u15 Z519 15),Z2229,Z3616,(R (R Z7050 u18 18) u82 82)⟩,⟨(R u79 Z751 79),(R u113 Z2534 113),Z3878,(R u79 Z751 79)⟩,⟨Z1390,(R u113 Z2940 113),(R (R Z5852 u42 42) u106 106),Z1390⟩⟩,⟨⟨(R u65 Z225 65),Z1832,(R u127 Z3251 127),Z6667⟩,⟨(R Z590 u16 16),(R Z2264 u42 42),Z3661,(R (R Z7227 u18 18) u82 82)⟩,⟨(R u84 Z1006 84),(R u49 Z2598 49),(R (R Z5131 u42 42) u106 106),(R u84 Z1006 84)⟩,⟨Z1447,(R Z3013 u90 90),Z6015,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u32 Z1516 32),(R Z3093 u64 64),(R (R Z6186 u18 18) u82 82)⟩,⟨(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z1920 u97 97) u102 102),Z3351,Z6820⟩,⟨Z671,Z2384,Z3756,(R (R (R Z7284 u18 18) u82 82) u108 108)⟩,⟨(R u26 Z1236 26),(R u49 Z2706 49),(R (R Z5768 u42 42) u106 106),(R u26 Z1236 26)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1737 u33 33) u38 38) u42 42),(R u127 Z3152 127),(R (R Z6222 u18 18) u82 82)⟩,⟨(R u26 Z471 26),(R (R Z2104 u33 33) u42 42),Z3524,Z6882⟩,⟨Z721,(R u104 Z2495 104),Z3832,(R Z7782 u108 108)⟩,⟨(R u26 Z1304 26),(R u127 Z2846 127),(R (R Z5807 u38 38) u102 102),(R u26 Z1304 26)⟩⟩,⟨⟨(R Z165 u20 20),(R Z1812 u97 97),Z3220,Z6571⟩,⟨(R u79 Z543 79),(R Z2237 u108 108),Z3620,(R (R Z7179 u18 18) u82 82)⟩,⟨(R u79 Z788 79),(R u49 Z2543 49),Z3886,(R u79 Z788 79)⟩,⟨(R u26 Z1398 26),(R u113 Z2952 113),(R (R Z5962 u18 18) u82 82),(R u26 Z1398 26)⟩⟩,⟨⟨(R u65 Z233 65),(R u104 Z1845 104),(R u127 Z3256 127),Z6691⟩,⟨Z603,Z2327,Z3670,(R (R Z7236 u18 18) u82 82)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R u113 Z2623 113),(R (R Z5610 u42 42) u106 106),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1467,(R (R Z3017 u90 90) u106 106),(R (R Z6035 u18 18) u82 82),Z1467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u86 Z1546 86),Z3108,(R (R Z6194 u18 18) u82 82)⟩,⟨(R u1 Z424 1),(R u104 Z2004 104),Z3373,(R Z6834 u108 108)⟩,⟨Z703,(R (R Z2400 u102 102) u106 106),Z3773,(R (R Z7292 u18 18) u82 82)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u113 Z2732 113),Z5774,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1761 u97 97) u102 102),(R u127 Z3164 127),(R (R Z6230 u18 18) u82 82)⟩,⟨(R Z506 u90 90),(R Z2109 u33 33),Z3566,(R (R Z6904 u18 18) u82 82)⟩,⟨(R (R (R u15 (R Z741 u7 7) 15) u16 16) u31 31),(R u49 Z2514 49),Z3860,(R Z7847 u108 108)⟩,⟨Z1341,(R (R u56 (R (R (R Z2883 u24 24) u40 40) u55 55) 56) u64 64),(R (R Z5819 u42 42) u106 106),Z1341⟩⟩,⟨⟨(R u84 Z187 84),(R Z1817 u97 97),Z3227,Z6591⟩,⟨(R u79 Z555 79),Z2248,Z3637,(R (R Z7193 u18 18) u82 82)⟩,⟨(R u23 Z935 23),(R u49 Z2549 49),Z5019,(R u23 Z935 23)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R u113 Z2958 113),Z5991,(R u32 (R u26 Z1406 26) 32)⟩⟩,⟨⟨Z244,(R u104 Z1856 104),(R u127 Z3291 127),(R (R Z6731 u18 18) u82 82)⟩,⟨(R Z615 u108 108),Z2338,Z3701,(R (R Z7247 u18 18) u82 82)⟩,⟨(R u86 Z1057 86),(R u113 Z2636 113),(R (R Z5632 u42 42) u106 106),(R u86 Z1057 86)⟩,⟨Z1494,(R u127 Z3045 127),Z6122,Z1494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13079 ok13079)
