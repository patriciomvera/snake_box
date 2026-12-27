import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32347 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067553) (lf 115459861659686) (lf 57349)) (node (lf 1319067) (lf 12080021539) (lf 1319067) (lf 1319067)) (node (lf 13758931077) (lf 138550948364346) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 666607515399782408) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205138888510980100) (lf 3227943) (lf 909830483788398648) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456770) (lf 7379562420672666271798) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224444023324234301610) (lf 6936723446222775697420) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 3490127) (lf 7453376426261984362564) (lf 13892706439)) (node (lf 64325524299827) (lf 95667712540696) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482309) (lf 945860934504169484) (lf 16443482309) (lf 16443482309)) (node (lf 16846332147) (lf 8707610881700160389140) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 3375485) (lf 1062970465587003480) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 16107044892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406604316) (lf 115461539381304) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16846315739) (lf 5906038820) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204359) (lf 3195139) (lf 108863060230186) (lf 1204359)) (node (lf 2214830105) (lf 13825761358) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 123158993305676) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 7305712368694143107080) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 3277107) (lf 13288128568) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 9298167925027583557696) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135039063399416036) (lf 1098955282677432332) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 720655664502898824) (lf 3473755) (lf 134153572876356) (lf 720655664502898824)) (node (lf 134702859460787) (lf 7895990173451506008088) (lf 134702859460787) (lf 134702859460787)) (node (lf 47834326425623) (lf 122605479329812) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549875) (lf 891794094777892884) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122774184073) (lf 10939924496) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658900734477227950108) (lf 981894675969933340) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 778319) (lf 14966882372) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 990899676335603748) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3293453) (lf 7231970451485188653106) (lf 4630618117)) (node (lf 1008911880453030032) (lf 918841538044854318) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933166948361) (lf 7600959373956556062766) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145191) (lf 108860778528776) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 3277117) (lf 1062977062656868408) (lf 7453250302387237781643)) (node (lf 1581201) (lf 9663905808) (lf 1581201) (lf 1581201)) (node (lf 1062970472097415308) (lf 8265123242996786741326) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943823) (lf 7453376395475658784780) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3162467) (lf 120959567364166) (lf 1220629)) (node (lf 65424633258007) (lf 7527136356769936703512) (lf 65424633258007) (lf 65424633258007)) (node (lf 1794139) (lf 134155384815652) (lf 1794139) (lf 1794139)) (node (lf 7986896983) (lf 7453376399873705295892) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550627475) (lf 13087473688) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 105564793733166) (lf 1581247) (lf 1581247)) (node (lf 876645) (lf 14966931530) (lf 876645) (lf 876645)) (node (lf 139104664395965) (lf 14764703780) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3440925) (lf 108863597101106) (lf 4765048839)) (node (lf 56628540203047) (lf 1008913531129298998) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174317131) (lf 7379562419573154644020) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742795) (lf 7305577262904345001996) (lf 7315742795) (lf 7315742795))) (node (node (lf 112159850864772) (lf 3211591) (lf 111063291478076) (lf 112159850864772)) (node (lf 133603213615283) (lf 7084360451406527102992) (lf 133603213615283) (lf 133603213615283)) (node (lf 12470512453668972421186) (lf 12818907144) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175194345) (lf 9002956940865608237068) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147925125) (lf 3375473) (lf 14093582418) (lf 12147925125)) (node (lf 1405154423445291032) (lf 8265123213309972791320) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 8191345281055680184474) (lf 882810542271004722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140753999134952) (lf 93464394285092) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 85837127537679366701088780) (lf 1597468) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 131953475846196) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 16375513183) (lf 1892515) (lf 1892515)) (node (lf 909407) (lf 7231925408891845099558) (lf 909407) (lf 909407))))) (node (node (node (node (lf 90119) (lf 8657838145) (lf 1062940778773020710) (lf 90119)) (node (lf 1826977) (lf 12215148598) (lf 1826977) (lf 1826977)) (node (lf 56630687948871) (lf 117660629778496) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443613413) (lf 74770549080072) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432583) (lf 3162411) (lf 1044938474622779448) (lf 84122371432583)) (node (lf 10994736874783047434250) (lf 981896882039767116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 9298059835337991585850) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 7231925394598193938444) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9346855575561) (lf 3227987) (lf 8707755023276515573828) (lf 9346855575561)) (node (lf 33538930286629) (lf 105563317338136) (lf 33538930286629) (lf 33538930286629)) (node (lf 134155184259268) (lf 1004393986301149204) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577880243) (lf 801722101290909716) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 3506557) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 900818886352863260) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 127550328922168) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 134148203675684) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335435) (lf 3293443) (lf 990885382684606506) (lf 1335435)) (node (lf 2214797329) (lf 14631067738) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 123159664394326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 882780298319167496) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3424567) (lf 13556596792) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 1135026965952036954) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629963) (lf 7896134315027861192776) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399366860) (lf 103363488743436) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5570207763) (lf 3244381) (lf 990899676335767620) (lf 5570207763)) (node (lf 134153036538034) (lf 7527082313574408159256) (lf 134153036538034) (lf 134153036538034)) (node (lf 1108007568553951430) (lf 122607492284452) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664576181) (lf 1098959680723943444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87971199107220) (lf 900827137522073616) (lf 87971199107220) (lf 87971199107220)) (node (lf 139101174472885) (lf 1008918473160097820) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827023) (lf 107764958036036) (lf 1827023) (lf 1827023)) (node (lf 114852675792886373586534460) (lf 909835981346619428) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 8117414167024857743410) (lf 9463472261)) (node (lf 352291) (lf 900827139937992756) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 7084369478396991160372) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 9127526408) (lf 1908967) (lf 1908967))) (node (node (lf 42333143965709) (lf 3440961) (lf 107764756545596) (lf 42333143965709)) (node (lf 131954281660560) (lf 95667175669776) (lf 131954281660560) (lf 131954281660560)) (node (lf 12322920488879339946054) (lf 9298167939321234718810) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040714415) (lf 111060070252556) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 3342691) (lf 1062958370959065158) (lf 29139004497941)) (node (lf 135801968418967) (lf 9298023787849274884120) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626072694859) (lf 12819152934) (lf 67626072694859) (lf 67626072694859)) (node (lf 13798700558169410289718) (lf 9932832788) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14698373275) (lf 918841536568459288) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 123156980039726) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 14966997074) (lf 942187) (lf 942187)) (node (lf 9445872513900345000124) (lf 115454627168292) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3408159) (lf 9002920932959310135346) (lf 13355786375)) (node (lf 10847144907794593103878) (lf 918841538850160698) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 7896107282434980642868) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255266891) (lf 8559955859918876213260) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301739535) (lf 3424585) (lf 115461338054716) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 8043708236831480463376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 1004418174752014344) (lf 14698602707) (lf 14698602707)) (node (lf 17248952553) (lf 801722100888141844) (lf 17248952553) (lf 17248952553))) (node (node (lf 1677910023) (lf 3506545) (lf 134154512400466) (lf 1677910023)) (node (lf 33539064487979) (lf 9298239960631389061144) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 945860937054306354) (lf 1810525) (lf 1810525)) (node (lf 17181884648) (lf 891810587452260388) (lf 17181884648) (lf 17181884648))) (node (node (lf 85837127663781805736230924) (lf 112161125400604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 127550328922200) (lf 1990851) (lf 1990851)) (node (lf 2105583) (lf 1098969576328593446) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 548875) (lf 17249050817) (lf 882798990016839722) (lf 548875)) (node (lf 1826971) (lf 13422362659) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 112163608428616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 9127100424) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004103) (lf 3359023) (lf 909834881834975288) (lf 13490004103)) (node (lf 129205167055019) (lf 1135019267223158860) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 7896107289032050409536) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 846753699786588172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971784716) (lf 3359063) (lf 909834882774548548) (lf 1224996691971784716)) (node (lf 64325255864357) (lf 117657945423896) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269451923604) (lf 882810540257738772) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9224480056519836713138) (lf 7453286327881157722132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945329673) (lf 3408255) (lf 48929945329673) (lf 48929945329673)) (node (lf 33539064504349) (lf 1135006070465789980) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305037) (lf 891816085010505788) (lf 15101305037) (lf 15101305037)) (node (lf 68727732084797) (lf 103359999082532) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 909824986230226994) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 15033983072) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 131956025983066) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1098953083654176776) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3309881) (lf 720952) (lf 10403029131)) (node (lf 16040452267) (lf 1135039060579942512) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 8265123239698251857992) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 9002857861673805905932) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3318163) (lf 8707854102468317904964) (lf 10134659219)) (node (lf 134153036538004) (lf 8264952076524132401176) (lf 134153036538004) (lf 134153036538004)) (node (lf 9076798001593970114710) (lf 122608700391460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 846758099712180244) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 963877532305375248) (lf 1269787) (lf 1269787)) (node (lf 138551351550138) (lf 981902372551442460) (lf 138551351550138) (lf 138551351550138)) (node (lf 12987084341976450695200) (lf 1044942878508122180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 1062958370958917668) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221601413) (lf 3178773) (lf 7453367409167124955186) (lf 13221601413)) (node (lf 1466531) (lf 981891933230809140) (lf 1466531) (lf 1466531)) (node (lf 127556839325892) (lf 8264961099116549947444) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638241481) (lf 134149546344456) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797112474035109892) (lf 3547567) (lf 8560172059089269456956) (lf 9887797112474035109892)) (node (lf 63225878437907) (lf 105562780467216) (lf 63225878437907) (lf 63225878437907)) (node (lf 113813078204559) (lf 122604673597448) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 8707773006888699510796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836929063844724740) (lf 3309929) (lf 127556905664586) (lf 10182836929063844724740)) (node (lf 1107989974220062870) (lf 9298059816646293913624) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357961242) (lf 105014769418282) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023607) (lf 134150351650836) (lf 2023607) (lf 2023607))) (node (node (lf 51129237069837) (lf 981891931351760920) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568800) (lf 102266661453876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 14764728412) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 134148203937828) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 127555295051826) (lf 13355901063)) (node (lf 12282290311) (lf 900827140743299136) (lf 12282290311) (lf 12282290311)) (node (lf 120410416455883) (lf 8265060178308352278580) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846266603) (lf 882782497342259212) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301985295) (lf 3260747) (lf 129754989428796) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 9298167898639304491024) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698569875) (lf 1099000913752653832) (lf 14698569875) (lf 14698569875)) (node (lf 7852679251) (lf 9932406804) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 3277173) (lf 16375513176) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 12482723868) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 1098983324385181746) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615675) (lf 97862440861732) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 119859854393372) (lf 221207) (lf 221207)) (node (lf 97926681079912863791333380) (lf 123157516910646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 5460866824533992112136) (lf 7852597349) (lf 7852597349)) (node (lf 2056431) (lf 8117414160427787976742) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204357) (lf 17248952545) (lf 1098971775351849002) (lf 1204357)) (node (lf 1564815) (lf 13690830883) (lf 1564815) (lf 1564815)) (node (lf 118211393167559) (lf 131954818023496) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927719) (lf 91268592222216) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268844169) (lf 3522863) (lf 1044942872669356088) (lf 10268844169)) (node (lf 1053944579064422562) (lf 981902379597906006) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59929625468997) (lf 7896125303430559924288) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823949) (lf 9395699724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88520417976457) (lf 3211609) (lf 13154058308) (lf 88520417976457)) (node (lf 64325524299797) (lf 138548666662936) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254355) (lf 12819005460) (lf 65426915254355) (lf 65426915254355)) (node (lf 1675407238955417652) (lf 8560090972305744085012) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 84628054144109948558278664) (lf 1335363) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311925) (lf 900825483422728220) (lf 68723839311925) (lf 68723839311925)) (node (lf 1135030266232520908) (lf 1004411581708681284) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 68727329366077) (lf 909834881834975268) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 990889780730855474) (lf 2483101701)) (node (lf 15100813465) (lf 16912769148) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745223) (lf 138554572243056) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 7305793433487435923464) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 3473723) (lf 16375513144) (lf 13624270987)) (node (lf 1581231) (lf 6715299469142098378768) (lf 1581231) (lf 1581231)) (node (lf 990904631520952460) (lf 8265105227498765598796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 7748515293456293724172) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3473761) (lf 8707773038774536716358) (lf 12013723795)) (node (lf 31339772698647) (lf 8264961083723387158552) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287234073) (lf 1826852) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549861) (lf 7748515297854340235284) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107144219) (lf 107212584484888) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 1135030259721961500) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 13288333382) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653533) (lf 111056580591652) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543577607) (lf 3424537) (lf 8560172053591711318066) (lf 1543577607)) (node (lf 10773348927598900822020) (lf 900827140072210486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127556839325832) (lf 7527109350565335220276) (lf 127556839325832) (lf 127556839325832)) (node (lf 1974505) (lf 6124985642184786214924) (lf 1974505) (lf 1974505))) (node (node (lf 918813498284261508) (lf 3260741) (lf 108864268189756) (lf 918813498284261508)) (node (lf 92487031319405306755432466) (lf 123154966773776) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998018190) (lf 882810539452432392) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200723048) (lf 127552744914956) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268876947) (lf 3260781) (lf 9002956974950468698186) (lf 10268876947)) (node (lf 35737953558553) (lf 8855355973274968883224) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 1098983323848310826) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 846767993437601828) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 1135014318682636312) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 113261777895476) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 15571083368) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 1099008059235991588) (lf 1007727) (lf 1007727)))) (node (node (node (lf 40133315338247) (lf 3309861) (lf 1062947375842787378) (lf 40133315338247)) (node (lf 1908903) (lf 963880284506996808) (lf 1908903) (lf 1908903)) (node (lf 120410282221707) (lf 9298122882434240004148) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943787) (lf 945832893064970252) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892722831) (lf 3359055) (lf 1098981670956761148) (lf 13892722831)) (node (lf 31339638579221) (lf 864774695634042904) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832787605) (lf 882810539720867852) (lf 14832787605) (lf 14832787605)) (node (lf 8255332435) (lf 1062930883167944724) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429659287) (lf 3277175) (lf 129757942218856) (lf 14429659287)) (node (lf 103916399583387) (lf 13825064988) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555702301) (lf 122608834625592) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599027) (lf 107756703383588) (lf 16980599027) (lf 16980599027))) (node (node (lf 516119) (lf 138551552344092) (lf 516119) (lf 516119)) (node (lf 125907840344261) (lf 109963645616186) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 76974940848136) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 882796792335859750) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 90117) (lf 8658067521) (lf 11140792358) (lf 90117)) (node (lf 1319063) (lf 12080930868) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 6936642379230459625480) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205143286557491204) (lf 3260711) (lf 12616958008) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 927853686511222860) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 7527136373262611120182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 91268860657676) (lf 1941613) (lf 1941613))) (node (node (lf 13892968591) (lf 3539279) (lf 108864805060676) (lf 13892968591)) (node (lf 29140480991253) (lf 98966247473176) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832672917) (lf 1044940126306500620) (lf 14832672917) (lf 14832672917)) (node (lf 16443662547) (lf 7305676346494193844244) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 3391869) (lf 1062977062656868440) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 16912449564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788972978204) (lf 122609640030264) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846315707) (lf 120952453529636) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335431) (lf 3219847) (lf 9002902914162754109482) (lf 1335431)) (node (lf 2214830097) (lf 13826023502) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 131955086458956) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 97865662087176) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3309875) (lf 1044943972181000248) (lf 1138699)) (node (lf 25841409253391) (lf 1008926174237950042) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 7896125307828606435400) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080994218402152652) (lf 7231970430594467725324) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1204243) (lf 3490139) (lf 945863679793578052) (lf 1204243)) (node (lf 134702322573461) (lf 8264925054926368129048) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 1098983322371915796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007283) (lf 9932570644) (lf 2007283) (lf 2007283))) (node (node (lf 88520954912905) (lf 878297594512916496) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115557187765) (lf 1008916274136809500) (lf 106115557187765) (lf 106115557187765)) (node (lf 1843423) (lf 945863679390810175) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 1044942872669356068) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483200005) (lf 3326221) (lf 7305757427780161077298) (lf 2483200005)) (node (lf 1335331) (lf 963877534318641198) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8707754990291166740488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3350935) (lf 1099008059235991608) (lf 1155085)) (node (lf 1974465) (lf 981863889643995152) (lf 1974465) (lf 1974465)) (node (lf 1695823) (lf 8855419053356566134862) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 3195235) (lf 127556637229126) (lf 15944596496403)) (node (lf 65424633159703) (lf 7896071238244798824472) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398278219) (lf 1004400584578973734) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986896951) (lf 108861583835156) (lf 7986896951) (lf 7986896951))) (node (node (lf 14698111123) (lf 878297595049787416) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 109962840309806) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1098989372571549770) (lf 942181) (lf 942181)) (node (lf 139104127525053) (lf 15570108452) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 7748524321546269409330) (lf 9597689991)) (node (lf 56628540137479) (lf 1135014320695902262) (lf 56628540137479) (lf 56628540137479)) (node (lf 58829979639883) (lf 7527136372163099492404) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 81373255860236) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 3227975) (lf 7748542341442337062972) (lf 1171471)) (node (lf 102816619585683) (lf 7379508356586416799760) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470404365078690807826) (lf 9127583752) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141303419347177) (lf 990868890010189836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 810731505810817156) (lf 3408241) (lf 120960372670546) (lf 810731505810817156)) (node (lf 1405158271937331224) (lf 9298140881439586730008) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956933029675162) (lf 1004410480989077554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140753999134952) (lf 97860293378084) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 85837127663781805736280084) (lf 107214463729692) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 138550545711156) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 16376389748) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 97867675353126) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155655) (lf 2105597) (lf 801734195918815274) (lf 155655)) (node (lf 1269911) (lf 12483584058) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 123158187999296) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 846751500763168776) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907719) (lf 3244331) (lf 1062952873400696888) (lf 9731907719)) (node (lf 10994736881380117200906) (lf 1008918479804039244) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 9298077849736501100602) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408036) (lf 7305712370893166362636) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035172900632860393480) (lf 3277139) (lf 9002902928456405270596) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 109961363914776) (lf 33538930286613) (lf 33538930286613)) (node (lf 120960373522580) (lf 860285395295158292) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846315731) (lf 6936777493816350752788) (lf 16846315731) (lf 16846315731))) (node (node (lf 48929945346069) (lf 3539325) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738222026805) (lf 918833285130780700) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853197) (lf 134153237332024) (lf 14832853197) (lf 14832853197)) (node (lf 9298289549712696230074) (lf 882808885621522468) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1597579) (lf 3318163) (lf 846774590507515954) (lf 1597579)) (node (lf 4362346521) (lf 14631329882) (lf 4362346521) (lf 4362346521)) (node (lf 8486430125394151096454) (lf 131955757547606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 891787497708126216) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3178809) (lf 945866977925742648) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 1080987066810892384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793849485) (lf 8265105225299742343240) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7748479264659274694668) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3277149) (lf 1044942872669519940) (lf 5570256915)) (node (lf 1098981675319574676) (lf 7600869289869380583448) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 999917328870719638) (lf 4228317220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662517) (lf 7305757411287486660628) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122707067016) (lf 918823943845543952) (lf 84122707067016) (lf 84122707067016)) (node (lf 105565801365684) (lf 1135019264605519900) (lf 105565801365684) (lf 105565801365684)) (node (lf 1843297) (lf 107758515585092) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 13288128548) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 8707709977384637136946) (lf 10000343173)) (node (lf 417827) (lf 918841538447507508) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 7379517383576880857140) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 120955406614536) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143932933) (lf 3473729) (lf 7748515319844572790844) (lf 42333143932933)) (node (lf 1466419) (lf 98965710602256) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339945998) (lf 134153237332063) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8855513644349823500462) (lf 7748542315054057996300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83417800140907063963435012) (lf 3178857) (lf 8707908146763358076998) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 7527172385566955733016) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 50033349713947) (lf 11140849702) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023667) (lf 120956211920916) (lf 2023667) (lf 2023667))) (node (node (lf 981886983751221386) (lf 927848735823216664) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11806208975238779568160) (lf 131953073193006) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876579) (lf 1564760) (lf 876579) (lf 876579)) (node (lf 9445872513899808129212) (lf 1098993765584617508) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3473695) (lf 115460666966066) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 963877535123947578) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 8043681235024925491252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266859) (lf 801717702841630732) (lf 8255266859) (lf 8255266859))) (node (node (lf 3154239499) (lf 3162443) (lf 12617187388) (lf 3154239499)) (node (lf 8929061901273753084066) (lf 8265105194513416765456) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16309215443) (lf 74773166751752) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 846758097832935444) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691192343) (lf 3539313) (lf 14764703832) (lf 3691192343)) (node (lf 67623924949035) (lf 11677319196) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555817037) (lf 105015306551346) (lf 53332555817037) (lf 53332555817037)) (node (lf 17181868264) (lf 909824986230177828) (lf 17181868264) (lf 17181868264))) (node (node (lf 270363) (lf 112163272884252) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 129749620555839) (lf 1990819) (lf 1990819)) (node (lf 2105567) (lf 7231970444888118886438) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105585) (lf 891806189405798442) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 13423108168) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 113263120072776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 74772696563720) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907717) (lf 3440943) (lf 13153894456) (lf 9731907717)) (node (lf 129204361715851) (lf 1135019269370642508) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625469003) (lf 8265042170506912530496) (lf 59929625469003) (lf 59929625469003)) (node (lf 132507057873101) (lf 882782497342423052) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1224996691971784712) (lf 3424599) (lf 8117477227315245695044) (lf 1224996691971784712)) (node (lf 64325255864341) (lf 119856968712216) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184144532) (lf 1004410478975811604) (lf 134155184144532) (lf 134155184144532)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846101) (lf 3473791) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860085) (lf 900822184887795740) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980386013) (lf 12819333180) (lf 16980386013) (lf 16980386013)) (node (lf 68727732019293) (lf 990895278289027108) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1089541) (lf 3227913) (lf 11945836594) (lf 1089541)) (node (lf 6510092321) (lf 16107044899) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964805) (lf 138553095848026) (lf 48933166964805) (lf 48933166964805)) (node (lf 1908841) (lf 7231970428395444469768) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3359035) (lf 14764703800) (lf 11476770955)) (node (lf 11745419407) (lf 684626310076760080) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 9298140907827865796680) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 7305793435686459179020) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3375457) (lf 8707908145663846449220) (lf 10403094675)) (node (lf 1499191) (lf 9297969744653746339864) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 122608834625572) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007269) (lf 9002857866071852417044) (lf 2007269) (lf 2007269))) (node (node (lf 1946378259) (lf 981891930814890000) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198964) (lf 1008923970718318620) (lf 138551150198964) (lf 138551150198964)) (node (lf 12987084341976450662432) (lf 1062957277017636932) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067180221) (lf 1098987168514752548) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221666949) (lf 3277077) (lf 107764085456946) (lf 13221666949)) (node (lf 1315079680977813508) (lf 1008913530995081268) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 110514207752328) (lf 9297978767246163886132) (lf 110514207752328) (lf 110514207752328)) (node (lf 1908965) (lf 1062924286098604040) (lf 1908965) (lf 1908965))) (node (node (lf 112709673787531) (lf 3178821) (lf 8707746011679214305340) (lf 112709673787531)) (node (lf 92484965266054652776169490) (lf 109960827043856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998051014) (lf 1004393985495842824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132323242088) (lf 115458116829196) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836931262867980292) (lf 3178861) (lf 129755928952906) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 7600977376260437671960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 882810541734133802) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880279) (lf 1062930883168370708) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537319477269) (lf 1008913529116033048) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953559201) (lf 105565196386356) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 14967079004) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 1098999263142838308) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 134152364916786) (lf 13356032135)) (node (lf 15503646887) (lf 918844286085726280) (lf 15503646887) (lf 15503646887)) (node (lf 129206509478091) (lf 8855355988668131672116) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726091) (lf 891789696731217932) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 3293515) (lf 134153036005436) (lf 9731956875)) (node (lf 1482805) (lf 10200776728) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 860268902083624972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 945837291111481364) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 3309941) (lf 127558113624156) (lf 10268893331)) (node (lf 103916399648939) (lf 12885426204) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 105015977410616) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255332443) (lf 990889780730806308) (lf 8255332443) (lf 8255332443))) (node (node (lf 221199) (lf 123156241842204) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 131953610063926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 630578717038575624) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 8707709970787567370278) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 103365502009386) (lf 1335429)) (node (lf 1826959) (lf 13691543628) (lf 1826959) (lf 1826959)) (node (lf 127007486189767) (lf 138551887888456) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986798663) (lf 93467615510536) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187435657) (lf 3162419) (lf 1062957271447273528) (lf 110511187435657)) (node (lf 1053937981793255562) (lf 1008923977362178134) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132458639373) (lf 8043699256020504772672) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 945832893065134092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731940489) (lf 3277145) (lf 120959433146436) (lf 9731940489)) (node (lf 64324987297813) (lf 6641611576436974796824) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 9932890132) (lf 48934106587159) (lf 48934106587159)) (node (lf 1675403390463279156) (lf 9002812830075578630164) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 84628054252200188107210772) (lf 123158389325859) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311901) (lf 1008911876090232860) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 13153894463) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 13153894436) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 1044932977064607794) (lf 4630585349)) (node (lf 12953329809) (lf 16913031292) (lf 12953329809) (lf 12953329809)) (node (lf 48933166964745) (lf 6862999539014284247086) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760200) (lf 107761266884616) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476885643) (lf 3506491) (lf 129749620555832) (lf 11476885643)) (node (lf 1433745) (lf 7084234350616960499728) (lf 1433745) (lf 1433745)) (node (lf 1062962225558880396) (lf 8265123241897275113548) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 882782498684698636) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 3490145) (lf 9002920943954426413126) (lf 12013756563)) (node (lf 65424767508519) (lf 7084387477402337886232) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346977352) (lf 122609640030244) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 139104664461493) (lf 882786896731209748) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959644179) (lf 10200834072) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 98967723868206) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 14966898758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653501) (lf 1062960569982205988) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 8707746006181656166450) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 918841538581725238) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127556839309448) (lf 7896044232040197341236) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175145161) (lf 6567707499954620760076) (lf 16175145161) (lf 16175145161))) (node (node (lf 918813498284261508) (lf 3293509) (lf 7748524327043827548220) (lf 918813498284261508)) (node (lf 102816619602099) (lf 131951059927056) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 882780300131205128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 129751768203276) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12147925139) (lf 3309933) (lf 990902974870650954) (lf 12147925139)) (node (lf 35737953542169) (lf 8043708241229526974488) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 105015306289202) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 11140382756) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 286748) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 117659824472116) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 15838576735) (lf 1925351) (lf 1925351)) (node (lf 1007679) (lf 93469628776486) (lf 1007679) (lf 1007679)))) (node (node (node (lf 13745036271621) (lf 3326245) (lf 9003001997752602951730) (lf 13745036271621)) (node (lf 15637733513) (lf 981894683016511560) (lf 15637733513) (lf 15637733513)) (node (lf 129207314800843) (lf 8265123228703135580212) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 990868890009763852) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 3408207) (lf 8560280145480326545468) (lf 11745222795)) (node (lf 64325255864371) (lf 981868287690506264) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 12818939916) (lf 16443400389) (lf 16443400389)) (node (lf 8255332403) (lf 6567788569145960087572) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 3449251) (lf 134155988795496) (lf 12282159251)) (node (lf 138001394393259) (lf 14362001436) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 1564728) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 108856349229092) (lf 16980599019) (lf 16980599019))) (node (node (lf 778263) (lf 11677319203) (lf 778263) (lf 778263)) (node (lf 15369576645) (lf 119859250413626) (lf 15369576645) (lf 15369576645)) (node (lf 7315693605) (lf 630578720528236552) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 8707745999584586399782) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 155653) (lf 8657969249) (lf 129753513033766) (lf 155653)) (node (lf 1319055) (lf 12080144436) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 112163071557696) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 7231790284410349322248) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740205143287027277830) (lf 3309863) (lf 103359999082552) (lf 9740205143287027277830)) (node (lf 10994520702000933650442) (lf 963882483530252364) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634004080183119200394) (lf 8265105215404137693238) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 801717703244398604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7600842263877932630150) (lf 3162451) (lf 7748524331441874059332) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 100065759117336) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482261) (lf 1098983321835044876) (lf 16443482261) (lf 16443482261)) (node (lf 16443662515) (lf 93468420816916) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 1099008059235991640) (lf 7896026202252887867526)) (node (lf 9224227824150619963546) (lf 819754091852234780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 12818513976) (lf 15101305051) (lf 15101305051)) (node (lf 16846250203) (lf 127550328602660) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597575) (lf 3260675) (lf 11409227818) (lf 1597575)) (node (lf 4362346525) (lf 14362632278) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 138552156323916) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257863) (lf 8560090965708674318344) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3424565) (lf 1062958370958917688) (lf 2885787659)) (node (lf 61026049810471) (lf 1008926176385433690) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 8265060189303468556360) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416012) (lf 7305757406889440149516) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1543675923) (lf 3539291) (lf 8707809066472044118084) (lf 1543675923)) (node (lf 134702859460757) (lf 9297942723055982067736) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215052822) (lf 1099000914557960212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662517) (lf 945837291111645204) (lf 16443662517) (lf 16443662517))) (node (node (lf 720660063086346376) (lf 878300893047848976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139101174472891) (lf 1135017065582231580) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827035) (lf 945863686705791044) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 1062957271447273508) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 103366038880306) (lf 4630683653)) (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 111059801817096) (lf 16175145191) (lf 16175145191))) (node (node (lf 15944059559947) (lf 3375425) (lf 7305793462074738245692) (lf 15944059559947)) (node (lf 1974417) (lf 1008885487810871312) (lf 1974417) (lf 1974417)) (node (lf 61028197556295) (lf 8265123247394833252438) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 8707754992490189996044) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004465171) (lf 3228003) (lf 134153707094086) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 122606687027238) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986798647) (lf 111060607123476) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 900827138058944536) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 112161863598126) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 14094426194) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 15838576676) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3522845) (lf 8560181060790966075442) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 864793393975787578) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033081278475) (lf 9298023803242437673012) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960523) (lf 7748299120674179547148) (lf 7449960523) (lf 7449960523))) (node (node (lf 1140973575) (lf 3260743) (lf 909830484728037436) (lf 1140973575)) (node (lf 133603213631667) (lf 7527082309176361648144) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512451469747699730) (lf 14966390792) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175177961) (lf 1062926485121859596) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 3457393) (lf 127557442535506) (lf 1237015)) (node (lf 1405158271937314840) (lf 8855446045267516456984) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9224371956933029609626) (lf 1004411580500721714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17181884660) (lf 846774590507466788) (lf 17181884660) (lf 17181884660))) (node (node (lf 85837127663781805736280076) (lf 105564055535644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1098993765584617535) (lf 1925315) (lf 1925315)) (node (lf 2105595) (lf 846767993437749286) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 548871) (lf 17249050865) (lf 6936777505910978658346) (lf 548871)) (node (lf 1269903) (lf 12886237248) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 131954281152576) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443547845) (lf 882780298319003656) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268778631) (lf 3260715) (lf 1098981670956531768) (lf 10268778631)) (node (lf 90068884532267569981440010) (lf 1080976071694614604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458688581) (lf 9298167921729048674362) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429734148749317144652) (lf 97865930522636) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10035172900632860393480) (lf 3293523) (lf 111063828348996) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 112160387203096) (lf 64325524332597) (lf 64325524332597)) (node (lf 134155184259220) (lf 122605479067668) (lf 134155184259220) (lf 134155184259220)) (node (lf 16846315699) (lf 7231925398996240449556) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759301641) (lf 3359103) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738222026781) (lf 981883680853491740) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353243) (lf 134155384815672) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 891816085010481188) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3350935) (lf 882803388063350834) (lf 1335443)) (node (lf 6509830169) (lf 15033720928) (lf 6509830169) (lf 6509830169)) (node (lf 8486466154191170060422) (lf 138552827412566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 9127264264) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3211577) (lf 1062960569982206008) (lf 5033517067)) (node (lf 11745452199) (lf 1080987068958376032) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 8855401035659521736776) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211051) (lf 846753701665669132) (lf 7584211051) (lf 7584211051))) (node (node (lf 5570453523) (lf 3293533) (lf 1062957271447437380) (lf 5570453523)) (node (lf 134152566751380) (lf 7896017195049270280216) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108007568553951382) (lf 14965735460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 103364025614356) (lf 16980549861) (lf 16980549861))) (node (node (lf 87971199107208) (lf 918841536031588368) (lf 87971199107208) (lf 87971199107208)) (node (lf 1135012671898730676) (lf 981897974504865820) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976450695256) (lf 122608700555332) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 139105067245789) (lf 945864778902454308) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221568645) (lf 3522833) (lf 9002857882564526833714) (lf 13221568645)) (node (lf 1368227) (lf 927848737702264884) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 7527091336166825705524) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 127552476479496) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887580933094851559428) (lf 3506497) (lf 882808886963765308) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 100065222246416) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920488879339913230) (lf 860264503768612872) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974385) (lf 909804096448970764) (lf 1974385) (lf 1974385))) (node (node (lf 10182728842672787832836) (lf 3211625) (lf 13556711498) (lf 10182728842672787832836)) (node (lf 1107989974220161190) (lf 7896107267041817853976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357961290) (lf 14966636582) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023655) (lf 127553281785876) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025429) (lf 963859940656201752) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 138550143057966) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942115) (lf 778328) (lf 942115) (lf 942115)) (node (lf 9335178535360133824700) (lf 120952453791780) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3490079) (lf 11946098738) (lf 13355835527)) (node (lf 12282355879) (lf 1008913531397734458) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233316286277107722) (lf 8265042163909842763828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 76969572335628) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301723147) (lf 3195211) (lf 120958896275516) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 8265123208911926280208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 122604674023432) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 882786895388770324) (lf 1990771) (lf 1990771))) (node (node (lf 5838675991) (lf 3178869) (lf 15570108504) (lf 5838675991)) (node (lf 67623924883483) (lf 12080021532) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057755) (lf 122607492595762) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 11945787428) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 117660831105052) (lf 270351) (lf 270351)) (node (lf 11953940561512800755778) (lf 117659958689846) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 8929278100447367282850) (lf 1098999268176199772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 7305757421183091310630) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1106053) (lf 2105569) (lf 11408965674) (lf 1106053)) (node (lf 1564823) (lf 13422362691) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 117661166649416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1044909887320260616) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 3457327) (lf 945863679390810168) (lf 10268778629)) (node (lf 129205167022219) (lf 963883583041880142) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132458688525) (lf 8855337980866691924032) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104127639757) (lf 891789696731381772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1224996691971768328) (lf 3473751) (lf 8707773037675025088580) (lf 1224996691971768328)) (node (lf 33538661720085) (lf 123155503644696) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 1004411578487455764) (lf 1761367) (lf 1761367)) (node (lf 1675407238955417700) (lf 7748434233061047418900) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 31338296188937) (lf 3506559) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860061) (lf 918836583665713180) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 12617244732) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889558125) (lf 1098981670956531748) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 872488965) (lf 3260681) (lf 945853783786061874) (lf 872488965)) (node (lf 10805780625) (lf 16107462768) (lf 10805780625) (lf 10805780625)) (node (lf 57729259987013) (lf 131956428636256) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 103363220307976) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3391803) (lf 15570108472) (lf 13624254603)) (node (lf 16040452263) (lf 83572547584016) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629901) (lf 8855446071655795523656) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960527) (lf 7453367388276404027404) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013707411) (lf 3408225) (lf 9003056050843736145988) (lf 12013707411)) (node (lf 31339772796967) (lf 7379517368183718068248) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 1564708) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 7305793440084505690132) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946378251) (lf 1008913528579162128) (lf 1946378251) (lf 1946378251)) (node (lf 138551351550132) (lf 1008926169741606940) (lf 138551351550132) (lf 138551351550132)) (node (lf 140752589668572) (lf 1098986074036666436) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719085) (lf 13556596772) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3293461) (lf 7748515314347014651954) (lf 1105927)) (node (lf 1315106070263537698) (lf 1080971125033140276) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1044945627757707400) (lf 7084387492795500675124) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 1098953083654438920) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787525) (lf 3195205) (lf 9002893916859104002108) (lf 112709673787525)) (node (lf 92487031319406406334308386) (lf 112159850332176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 999912930287337614) (lf 1004400582565707784) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657386792662171752) (lf 9395961868) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182836931263069331460) (lf 3195245) (lf 134153975529546) (lf 10182836931263069331460)) (node (lf 35737953558581) (lf 7896125281440327368728) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439179) (lf 12819185706) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 8707908119275567382548) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129505521685) (lf 1080953530968047640) (lf 51129505521685) (lf 51129505521685)) (node (lf 17248559293) (lf 109963242962996) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 15570821224) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 1062977062656868388) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1122313) (lf 3227941) (lf 9002956961756329164850) (lf 1122313)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455051) (lf 9298077846437966217268) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726059) (lf 909804095509135372) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 3342667) (lf 990895278289256508) (lf 9731956871)) (node (lf 33538930286643) (lf 810731499300290584) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832787653) (lf 105012756152332) (lf 14832787653) (lf 14832787653)) (node (lf 7986896979) (lf 81369766330388) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268893319) (lf 3342709) (lf 129757136912476) (lf 10268893319)) (node (lf 103916399648923) (lf 13422362652) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 107764957872184) (lf 68725718605853) (lf 68725718605853)) (node (lf 8255332411) (lf 1098976173398310948) (lf 8255332411) (lf 8255332411))) (node (node (lf 778267) (lf 123158389325852) (lf 778267) (lf 778267)) (node (lf 11953940561512599404548) (lf 138550679928886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258149) (lf 630578718380752904) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 9002857875967457067046) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 107763548586026) (lf 1597573)) (node (lf 8191210140627507527822) (lf 13690830915) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113812943986823) (lf 117661435084876) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986798631) (lf 801715504221143048) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490069641) (lf 3195187) (lf 1098986069003108408) (lf 13490069641)) (node (lf 1053944578863022218) (lf 1080981569252753494) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 8265060184905422045248) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 76971719983116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805715085) (lf 3359067) (lf 127556503011396) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 7084333434206809341976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 14966489108) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798452) (lf 846758097833099284) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 84628054252200188107210760) (lf 878285499884830736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810909) (lf 918844280247222300) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 13154902084) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 945863679390810148) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3195149) (lf 1062947375842525234) (lf 1409392645)) (node (lf 15100813457) (lf 878300895061114926) (lf 15100813457) (lf 15100813457)) (node (lf 57729259986953) (lf 7084360467899201519662) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551800392) (lf 882780299661443080) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 13624369291) (lf 3522875) (lf 134148203937848) (lf 13624369291)) (node (lf 1974447) (lf 7379382255796850196496) (lf 1974447) (lf 1974447)) (node (lf 1062970472097464460) (lf 9298140910026889052236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194319) (lf 8117450174931155845132) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3514795) (lf 115462009143366) (lf 14161436819)) (node (lf 30239992635415) (lf 9297996766251510611992) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691792317210438467608) (lf 14965997604) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16980549813) (lf 8560172037099036901396) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127827) (lf 10939990040) (lf 6107127827) (lf 6107127827)) (node (lf 516151) (lf 100067235512366) (lf 516151) (lf 516151)) (node (lf 140752589668512) (lf 122608834773062) (lf 140752589668512) (lf 140752589668512)) (node (lf 139104664527069) (lf 14093533220) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 9002893911361545863218) (lf 4764803079)) (node (lf 1368103) (lf 963870386754863158) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8264979113515059462196) (lf 1663051) (lf 1663051)) (node (lf 1908937) (lf 666609714423037964) (lf 1908937) (lf 1908937))) (node (node (lf 112159850864778) (lf 3342661) (lf 8560181066288524214332) (lf 112159850864778)) (node (lf 100617462112403) (lf 138548129792016) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728595) (lf 1004410478170505224) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 134149814779916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10268876933) (lf 3342701) (lf 1062960569982320714) (lf 10268876933)) (node (lf 1405158271937331252) (lf 8855401009271242670104) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 120410684874907) (lf 122607492333618) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577896681) (lf 93462246801444) (lf 16577896681) (lf 16577896681))) (node (node (lf 51131384569869) (lf 1335324) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 119858847760436) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 15839518828) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 801731996895559718) (lf 974959) (lf 974959)))) (node (node (node (lf 40133852274697) (lf 3162407) (lf 8707908135768241799218) (lf 40133852274697)) (node (lf 1908873) (lf 1008916280780783688) (lf 1908873) (lf 1908873)) (node (lf 129206509461643) (lf 9298140896832749518900) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 1062926485121433612) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3440975) (lf 8707854098070271393852) (lf 13892706443)) (node (lf 33538661834789) (lf 1008889885857382424) (lf 33538661834789) (lf 33538661834789)) (node (lf 14161584277) (lf 9396019212) (lf 14161584277) (lf 14161584277)) (node (lf 7718199347) (lf 7231871355800711905300) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 3187075) (lf 134156257230956) (lf 14429642899)) (node (lf 102816351084699) (lf 14630469660) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 778296) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599003) (lf 458788) (lf 16980599003) (lf 16980599003))) (node (node (lf 778255) (lf 11678277678) (lf 778255) (lf 778255)) (node (lf 13490495621) (lf 123157785346106) (lf 13490495621) (lf 13490495621)) (node (lf 7852564549) (lf 666607514057605128) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 108862791794726) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 286725) (lf 8657969217) (lf 134151559610406) (lf 286725)) (node (lf 1564833) (lf 13087703092) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 113262583201856) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 81372987424776) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143287027277828) (lf 3326247) (lf 990895278289027128) (lf 9740205143287027277828)) (node (lf 10994736881380318601250) (lf 981896879892283468) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8634058123378647646346) (lf 8265006138411358617658) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930661) (lf 6936777489418304241676) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187857) (lf 3195219) (lf 891820484265033796) (lf 1187857)) (node (lf 64324987412501) (lf 102264782405656) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 122605478903828) (lf 16443285653) (lf 16443285653)) (node (lf 16577880275) (lf 7748398204264028389396) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 864790088797028380) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 14965997624) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846250171) (lf 129749620293668) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204363) (lf 3285391) (lf 9002956957358282653738) (lf 1204363)) (node (lf 6509830173) (lf 14362894422) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489772093634) (lf 131955220676686) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 846751500763332616) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033271307) (lf 3359031) (lf 1098987168514752568) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 1080983770423492698) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 112713566560397) (lf 9298077857433082495048) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 7453331359479384997900) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3422724115) (lf 3178845) (lf 9002956971651933814852) (lf 3422724115)) (node (lf 103366241173652) (lf 7379508360984463310872) (lf 103366241173652) (lf 103366241173652)) (node (lf 135804116164807) (lf 122606686879780) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 1044916484390191124) (lf 16980549875) (lf 16980549875))) (node (node (lf 720660063086346376) (lf 878301992559493136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139100906021045) (lf 981896874993221660) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 1098986069003108388) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630814725) (lf 3440913) (lf 846774592386596914) (lf 4630814725)) (node (lf 319523) (lf 878304193998700596) (lf 319523) (lf 319523)) (node (lf 12101532535098123517960) (lf 6863008549512073887796) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257865) (lf 115457848393736) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559941) (lf 3408193) (lf 7453367414664683094076) (lf 15944059559941)) (node (lf 16174817425) (lf 1134986279256293392) (lf 16174817425) (lf 16174817425)) (node (lf 43435743043599) (lf 9298167937122211463254) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911023) (lf 9002902897670079692812) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496389) (lf 3309923) (lf 9002956972751445442630) (lf 15944596496389)) (node (lf 93696104730989123407757334) (lf 8855301930079440338968) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 1004410480183771174) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986667575) (lf 7748542319452104507412) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 918823944382414872) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 117659421818926) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 14093639762) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 16375513124) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3359007) (lf 9002902918560800620594) (lf 11208302727)) (node (lf 10847144912193109418018) (lf 900827140340645946) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233317385855918146) (lf 7527172400960118521908) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449960491) (lf 666609716570521612) (lf 7449960491) (lf 7449960491))) (node (node (lf 3154255887) (lf 3293511) (lf 8707773033276978577468) (lf 3154255887)) (node (lf 133603213598867) (lf 8265006115321614434320) (lf 133603213598867) (lf 133603213598867)) (node (lf 12470512453668770955282) (lf 945860934235734024) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952557) (lf 8707854071681992327180) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910035) (lf 3482023) (lf 129756465823826) (lf 1677910035)) (node (lf 1531963) (lf 9298167903037351002136) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 11946156082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16510779624) (lf 882803388063301668) (lf 16510779624) (lf 16510779624))) (node (node (lf 85837127663780156267462668) (lf 109964249595932) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1098993770618060882) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 11140530214) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155659) (lf 17249050849) (lf 846770192461004842) (lf 155659)) (node (lf 1564827) (lf 13087801408) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 138551351017536) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 891787497707962376) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3309867) (lf 891820483057057848) (lf 110511187370119)) (node (lf 102816082649227) (lf 1080976073842098252) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551710789) (lf 7527172407557188288576) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 9002812825677532119052) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1224988445433233416) (lf 3342675) (lf 7748542345840383574084) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 113259898847256) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154513055892) (lf 860290892853379092) (lf 134154513055892) (lf 134154513055892)) (node (lf 16309182643) (lf 7305712375291212873748) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 3383707) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 1008905279020367900) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766861) (lf 882810542942093372) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727732084845) (lf 12616957988) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1597587) (lf 3178761) (lf 891810587452309554) (lf 1597587)) (node (lf 4362346513) (lf 15033172035) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 123159932829786) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 1044909887320424456) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3277113) (lf 14093533240) (lf 9597722763)) (node (lf 11745452175) (lf 1135030264486920288) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 9298122893429356281928) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211047) (lf 8707709956493916209164) (lf 7584211047) (lf 7584211047))) (node (node (lf 82814444134824463330082835) (lf 3342685) (lf 1098986069003272260) (lf 82814444134824463330082835)) (node (lf 1098981675319574676) (lf 8043591147639215128600) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553853078) (lf 107764957872164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072821) (lf 7748479269057321205780) (lf 2072821) (lf 2072821))) (node (node (lf 87971199090824) (lf 927848735286345744) (lf 87971199090824) (lf 87971199090824)) (node (lf 1135012671898730676) (lf 1008919572671741980) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 106390194929471084095537184) (lf 990899682979577924) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245757) (lf 1044943972181000228) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 7305793456577180106802) (lf 10000375941)) (node (lf 1400995) (lf 963877534721294388) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 7896026217641687826484) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 129751499767816) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797105876965343236) (lf 3522881) (lf 8117450201319434911804) (lf 9887797105876965343236)) (node (lf 63225878470707) (lf 102264245534736) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717255) (lf 1004384089891045384) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 8117477196528920117260) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182836931263069331474) (lf 3260777) (lf 120959835799626) (lf 10182836931263069331474)) (node (lf 1107989974220161174) (lf 8265042148516679974936) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104575551798932480008470554) (lf 1099000915765919782) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023639) (lf 129752305074196) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025421) (lf 963877532842246168) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 100067638165556) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 1826904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 129749620555812) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208417415) (lf 3522847) (lf 120958225186866) (lf 11208417415)) (node (lf 15503581351) (lf 1135014320964337722) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 9298059832039456702516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 846753699786424332) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301723143) (lf 3244363) (lf 127555966140476) (lf 5301723143)) (node (lf 8929061900174174208146) (lf 9298140877041540218896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16309248211) (lf 1098983321566609416) (lf 16309248211) (lf 16309248211)) (node (lf 7986913395) (lf 891794094777729044) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691175955) (lf 3195253) (lf 15838576728) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 12214255644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 990896933328093234) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 945853783786012708) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 119857706909724) (lf 778273) (lf 778273)) (node (lf 11953832472922519257092) (lf 119858981978166) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315726437) (lf 1099008064269221996) (lf 7315726437) (lf 7315726437)) (node (lf 2056439) (lf 103365233573926) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138821) (lf 2105537) (lf 945849385739550762) (lf 1138821)) (node (lf 1826967) (lf 13423370312) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 123158724870216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 1098953083654012936) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 3506479) (lf 107758045659192) (lf 13490004101)) (node (lf 837765199679471754) (lf 1008919579315667022) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710733) (lf 9298059838636526469184) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091621) (lf 909804095509299212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956877) (lf 3178841) (lf 115461874925636) (lf 9731956877)) (node (lf 64325524299813) (lf 131951596797976) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 9932627988) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101522781798452) (lf 801722103438393364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48932092846089) (lf 3539327) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221977629) (lf 1008908577555300380) (lf 35738221977629) (lf 35738221977629)) (node (lf 16980353229) (lf 1098983325056270396) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366109) (lf 891820483057057828) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 97862440910898) (lf 1409359877)) (node (lf 12953329817) (lf 16107044931) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 138553498501216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551800420) (lf 846751502642413576) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11476787339) (lf 3440955) (lf 15838576696) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 6641512492847125954576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 9298167929425630068808) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449731119) (lf 107761535320076) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 3440993) (lf 111063962566726) (lf 14161191059)) (node (lf 65424767508531) (lf 7896026202248525037592) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106505241) (lf 778276) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007221) (lf 107762072190996) (lf 2007221) (lf 2007221))) (node (node (lf 3959660571) (lf 1135014318145765392) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1135026961187029020) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 1099000917779185732) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224719069) (lf 945866977925742628) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 882803389405626418) (lf 1006706695)) (node (lf 1315106069256880132) (lf 1135014320561684532) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1044945627757707400) (lf 7379535397975390371892) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145161) (lf 666609713080860684) (lf 16175145161) (lf 16175145161))) (node (node (lf 79174300680324) (lf 3227973) (lf 7453376421863937851452) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 117657408552976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998050958) (lf 122604673761288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723052) (lf 120955675049996) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516071190675) (lf 3244397) (lf 8707809069770579001418) (lf 99516071190675)) (node (lf 31339772813337) (lf 8265060162915189489688) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139091) (lf 11409285162) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 91263223513124) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 1080971123154092056) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 112162266251316) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 15570108511) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 1099005860212703268) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13745036271623) (lf 3260709) (lf 990889780731117618) (lf 13745036271623)) (node (lf 1368201) (lf 927851487487967304) (lf 1368201) (lf 1368201)) (node (lf 129207314784459) (lf 9298086853637220974644) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 9395535884) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745239183) (lf 3490125) (lf 1062952873400926268) (lf 11745239183)) (node (lf 31339638579237) (lf 837753097467166744) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443482323) (lf 846753702135431180) (lf 16443482323) (lf 16443482323)) (node (lf 7986896947) (lf 1044916484390027284) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282175639) (lf 3252619) (lf 134155183489116) (lf 12282175639)) (node (lf 138001394393267) (lf 13690830876) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057741) (lf 122608700391480) (lf 68725987057741) (lf 68725987057741)) (node (lf 8255135803) (lf 103358120001572) (lf 8255135803) (lf 8255135803))) (node (node (lf 188431) (lf 131954482479132) (lf 188431) (lf 188431)) (node (lf 13758963909) (lf 105565599039546) (lf 13758963909) (lf 13758963909)) (node (lf 7852630117) (lf 7231754255613330292744) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 107763280150566) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 8707746001783609655338) (lf 1138823)) (node (lf 1318945) (lf 13691805772) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 119860458373196) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 7231925392399170682888) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490135177) (lf 3227955) (lf 909835981346619448) (lf 13490135177)) (node (lf 8633913991695749628042) (lf 1080981571400237142) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468941) (lf 8265105220901695832128) (lf 59929625468941) (lf 59929625468941)) (node (lf 9298240007368016167116) (lf 1062926485121597452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10805715081) (lf 3391835) (lf 129755526299716) (lf 10805715081)) (node (lf 103915996995733) (lf 7600842268271616311320) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 1004418175557320724) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955302964) (lf 882786895388934164) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 84628054252200188107194376) (lf 107212047613968) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11658900736126696767540) (lf 963880277192015900) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 778327) (lf 13154115652) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 107758045659172) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3244301) (lf 1098976173398360114) (lf 2483134469)) (node (lf 15101075617) (lf 900827139535339566) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745221) (lf 9297978763947629002798) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621357445551784008) (lf 8707745983091911983112) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13624500363) (lf 3244349) (lf 1098999263142838328) (lf 13624500363)) (node (lf 12953444497) (lf 7895891089861657165840) (lf 12953444497) (lf 12953444497)) (node (lf 8707854107422429315212) (lf 9298167931624653324364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 8707745985290935238668) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3539297) (lf 13288276038) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 7379562404179991855128) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854838808) (lf 127556167467044) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 10201096216) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 102266258800686) (lf 516143) (lf 516143)) (node (lf 843877) (lf 13556768842) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 720932) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3391773) (lf 7453376416366379712562) (lf 4764917767)) (node (lf 30239724199943) (lf 963877534855512118) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033081294923) (lf 9297996781644673400884) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 7231790286609372577804) (lf 1925227) (lf 1925227))) (node (node (lf 112159649513604) (lf 3162439) (lf 9002902924058358759484) (lf 112159649513604)) (node (lf 133602945179827) (lf 6715425569931664982032) (lf 133602945179827) (lf 133602945179827)) (node (lf 63227757748243) (lf 1004411577682149384) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194349) (lf 8707809035685718540300) (lf 16175194349) (lf 16175194349))) (node (node (lf 12147957909) (lf 3285391) (lf 8707854105766852788298) (lf 12147957909)) (node (lf 11511056563710617616408) (lf 9298122867041077215256) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9224371956933029675210) (lf 860290894866645042) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248985321) (lf 891806189405683748) (lf 17248985321) (lf 17248985321))) (node (node (lf 85835946946058649289785356) (lf 548892) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 123157382692916) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 16376127604) (lf 1892547) (lf 1892547)) (node (lf 974943) (lf 6936777503711955402790) (lf 974943) (lf 974943)))) (node (node (node (lf 9739988966106397196292) (lf 3211559) (lf 882808885621522488) (lf 9739988966106397196292)) (node (lf 15570616456) (lf 1080973874818842696) (lf 15570616456) (lf 15570616456)) (node (lf 129207314768011) (lf 9298167918430513791028) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 1098955282677268492) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3457359) (lf 9003002003250161090620) (lf 11745222791)) (node (lf 33538661834773) (lf 1134990677302804504) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400341) (lf 14966423564) (lf 16443400341) (lf 16443400341)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 3219847) (lf 990907372917162066) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 15033171996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861196) (lf 1826872) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16980598971) (lf 115454224302116) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 11677491246) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369609413) (lf 131953878499386) (lf 15369609413) (lf 15369609413)) (node (lf 7852564517) (lf 6567707497755597504520) (lf 7852564517) (lf 7852564517)) (node (lf 8658067569) (lf 8707755006783841157158) (lf 8658067569) (lf 8658067569)))))))
set_option maxRecDepth 524288 in
private def p32347 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4abe0939290a55b0abc05b829aa55721544b9462f8c5e189c3b152a98d221a5c2f652a7838e472a952c0730c6210ba951c0ff01f600c21f9c3db07e54a861e2875102ee0d3a2dcc5930b714a7e112838d253b06dc0f1529b844e24fc0f1886591a22192946c23325194a663bf83808b67166c2d95297878a05dc1a55295855a0a62949c7e70fde1f12948c3db008a054493583f2a51f0fa41f1850ea51b166c40485af244a0f3a945c3e70cfe17b2944c04f23910e0e1e18382a50f08e42dc462b8c5e18ac3fd42d784960b5a942c77f07054a0e40883d6a503185402e863b010625464a88837926220da93fc235035946ee1e0823707520f5a448d1bb11211bde07382aa8c3b187437b833f0b9e09ac4168948870b0f0c1c2527d87861dfc1c24ee78cfe02fc14e4ecf8be618ea142c249014a0a1275fc6c70d8617b229fc5170a7d3a7612480a5051516f640c85bc9cbb3a740cb81911cb93a7674e818f1ccd3ad675a8ebf1d7a123c7734ebf9d6a3b3c2468ebe9da3110c2f983f29d9f124c75aced11d9e126475a527b8fde1f943b452798ffe1e8a93bc1790a5944c624a8491226149d602083f4a4e70924056828a87eb17e41fa481f893a17e433183db04920294020881e91b724c446d52718402082c0d6526f8252010c18d91df24db47540a8485592622152374c6e90dc21fea935c8dd10af230c42b52698bb617743c549458782206c11f83d69117206c2dd488190221f2a424c231100a166c35983bf01ce0d9c4998939131e259c4338891131a21244b292670556044408986d70db20a0430b805b014a00d433185ef0516223c445893112ee20a44a288810026173c135816f0e8607fc3f181b10eda0e12933c6b3077e039c15449638ffe1dbc34485710f4a1b5c4c1898512c5499640183cca4c7166c40285b0a4c317dc3cc868ea4bf17ec3318249014a480414491b510e1497691c880b0ff5496e1f285a90b4e10ba92cc81b24b13c7e0cb81911e3d226e4be889aa4b3168c11f85bca4af03e40905255a4aa447c2fe917ca4ab17dc2fc9120835f17b4390869e835706ac10181aea4a704f42794345877a0d12928c76b11a9488e1dc9222a49f00ec1f8524d87ca01b4081842ea497446424c916aa493446424e8ed4890702d42415247931e2242922c20704320482921c59b0b620784920c935247f261442f523d846e48ee0bc81aca4731dec3bc85eca46b15bc60f40e18cee1b2a06ec0dd002e03828a9d153223e48d48865153a2a612442478edaa2a7454c24e8ec8a46f38ec727848f1c8948d624b848f1d6d48ce35986d889af16a408184d6a46302d4243522f9c76393c24e8df8a45b48b488f849b1db548b624c849f1d6d48ae76b9175093a446a914c6030ce61a8a913c59b0466488c2d89225919a24ee49e893aa44708cc1e85221809e04c4018521f82ee08dc0d6521d8eee06fc1b7521b8b4a0f0c3c487faa433014c20152178c8e1d8290ac72f0f91484e387813d05d9480e2e792030d1d4846183812702a509662fa8258a41f187c0308414a41b095c905c081106321cc3b5c97f10611d9e3b587e70ecd48264ab8874a40f1e5c24f868ea40b237c46943ed87b60fb2901c95312fa2502900c245007e096a8ffc6610d1947f6024811b01b547ee12291f9862e096a8fbc3db07e947d6331868ca3e708dc0d451f187e21a3c46b895792ee255a08cc11901ad47ae18b87990e3922268f588889057236c41591ef90f2095a413c82712e21c7240fc28b1112207c46983f4a3db1d6c0c1834e91d723ac8f5c97d11a547a60ec80d0a3cf23ac4be8870a3cb068c0d0821ca3c717f402283f4a3c304a40a951df8bfe0c6c12d51dd8eb6060c29651db844e07fc2d78867131e24ca8ecc3e10de204a427351d782a6475643b885392be214a8e9c0d123a323ac4be883aa39f1d743af87faa39b014420151cb8efa158a8e4c0b301ad471e2d185bca3831984249868e800f001c00291c0a38b02cc156829aa387058c0138131023a035a098c1330262087226bc6c909ad1f3e2d486c909b51f363e687e50f9d42b612883232159470637982d6a37f05dc0d248878b52135a416c82d110d239e49888e6a37b1f8c36c898d2377263c4b051b992fa23aa46fc81f11bd46de2598fc4a36b25f444451b391c223b28d5c663235546c645583609217209c485494d8c76208e411894ca35f18ec2e387149143209c45048e1904623828d6c8ef12ee24228d5c9530d1d46a6475897d12a521fe4bf887ea34f00e48d2c0351ced23ce41588f290fb25f443e489f913e468e4bb888aa343185c31d519f927246764b388488d5305f40c080308d4b1aa42e986a4a33705fc0bd8030a33305d40b98030a32f039c08951958b4a11c426b43cf87720f3a8c9c08b012600c28c8c4991c9542b609a870505d942468c890ad093a42428c8c4970922426a863c49d218d095e1228256a31f09342ee82e504e946368c89193231d0bd68c6919505ea0c247b65195a08a0bdc7c75193a3263e5417b904ca323464418682f506123dd28c9c2fb06223d928c7d18f2323464418083171ec546467c482fd207d463e7bb902b060a42328c6d0331efa0bf4841518b80d601bc10e43ef87b60fba8c4d189231600d401c8e56a31746246fe803f1be1462601b803d008637ca8c3c2330799) (ReplayFast.packedGroup 6 0x4cd607884cca66708942bd92eca6631e242b3532f8366078a996c533080e4cae3a381710a494ca60bb834ea5d31ac4974532781d2133421e86d8a64b039c9905323809e0362990c3cf25e60442173c78303820b9c1c3531fa5f24b7436b53098d121ffc2be81b90ede117c3d293090aa52196432898aa63b0fdc284531b87ee12ea98cc17706a14c5e20d85eca62b4b0c2d8531390060f3a988c63108594c3e1068120a61b06e42ba930b8ede154a984c8c313114c1e2388564a60b4804981d2090d1d4bbe11392eea60311c426b52ff92d21b6297ec5910b754bee23886db83921e242b246d58db61f4c36a52f9844a4bde40383cea5eb08f48e352f390962332978c809079d1ce634e87390f894bbe95e924103c94bb640483cf25d748942d852e981d2132a973d19d02254b964b286d8a5c702d406f52e183ca49042d852df8d62101c26652dd919e25aa96dc23d0b754b6696a85b290b7216c46652d78b624b5649d8968a5a723e442252d18d6e0aaa967c113259b490c36c52cb92162362964c76f0aa14b1e2488f9aa58b084c0d652c38f4a4b064af8934a57f4af4959d19f02254a5611c91c6a50300c493ac159035149be0318065043949960ff8942a49f044436b9243909a25aa916c5fd256548ae35e86eaa44f1064297521781d2044a90ac8010af616ba908c9650dad483645e893ea40f04f438782eea3f71e8c2fb87a490930f0c42451c3809e470a8f8c04f01ad06be30481aea3b7166c8ed51eb87b647c28d7c5f1235d1876123861ca3bf10f494051c5844e490a8c3c039241944c62ff91ea9da317dc90349978772489a4cad22d245516e62d185b89327125c8984991893a49d24c7c03b1da1263612692948def0efc37b488b8b46222a4c2c3b924c9260e122926e87eb0f6c1fa497f87b6493a4bec04323bd25ee2ff91fa84b3091412c4119809204624bcc045242125de3a6921692cf202c90a493d849e4712169c24b05a5094e122825287a30ee41e842a9877e0aa2143c249050d0a2e124828a851b0924146428984920a22237c3df08dd24c611791968b63166c2d8440f87ba103a20ac3dd08290d1e1de834684d7091c1354267848e099a134c24704d10996123826485570efc155446b87be11aa153c3bf054d0956122825484b7091412d42d984960b6216ac24b05a9248e1dc9186879b0ee41e643cb87720f2a1f8c3db07e1234602283ee89cb0f84272441187ba1042209c3dd0825105e1ee841689c30f8427044e387c2138a2a7c59d0a9d154e2ce855289971684265454d8b3a1532427c8d1109d233e46888ce917b234445e489991a22262426c8d1109907fe49e81fe90c724f443148f7927a23da480c93d1201230e49e8922909724f4425485b927a216a43dc8c310f5210e46188429073230c41c40139262004a496c931125921064988840921b24c4486496592ce259247fc96711fd22564b38894914b25ec452491392f6244a474c97b11d104be4c2812e92bf26144c1491f930a247a45ac985116925064c789409053263c414491d931e2472488c98f122123e64c788f89167263c45948a7931e229a3a4c95f0e9125c64af89709257257c495491b92be246a460c95f118122be4af88ae925325dc49448ef92ee23ba45fc977117d20fe4bb883e923325fc48c48ad92fe22b2437c97d10dd20764be881c920b25f448247e393261f8a4a4c9970fc5251e4c887e2928726543f14941931a1f8a3a4c9790e91173e4a185ce90df25042e7486d9292173a435c9470b9d07fe43681fe90cf21ac0ff484f90de07fa414c86703fd04be427812e802720a40094825904a004a410c8210025207640e801290bf089c2cd85b1126a261442f81b703c6260c3b887a31266263c459830706dd47e612285f723f10dbe1dd836e86e30eec1b845518b3a1542291c59f0a4514962cf85248993168426444cd8b421332234c3df08d111b61ef846c88cf0f7c23344e787c2139a2d7c59b0b5d16b62cd85aca55b093c95652a78b4a4a9a94cc3c32531472e2d291ca8b7b168c2de528387824a0a943c5a3250d49de2d39276a517093c945528587864a1295ec23124c5488e4049222a4e719b4939448387ce120a929c70f24a548c61f39230a3c70f6c8f152018bf6480290ec3bb2439483e1ee920ea4330f8c90c51cd87c6473215bc3c7056d136e2d484da852f093c14b429b849e0a6a14cc24f0531100e1f184028abf16942af448987ce1222240c3e7090113562d484d489a716a426944d98b5213621a6c3c506990d461e2835086a70f141a9438787860e1a1c0c3c307010dfe1e1837e84eb093413a429d849e0a72174c25105d10bb612882ec89e70fa4279442d87ca10b2298c5a70a6114be2d3852e8a5b169c296434b878a0d2a1a7c3c5069d0bc612882f085d7094417542ef84a20bba14fc24f053d10be1f2842e88570f94215442787ca109a214c3e5085112161f38484890f0f9c24345298b4e14a2295c5a70a550f5e1e083d6a5771af48ca45678b4a159a2b1c5a50ac515862d285608acb16942b245b78b4616da2dac5a30b6916ee2d185baa54b0f949524ee7849e3b9a8eec5a723b9484e1289212a3db0f148f652b9926e21664bd885890d321a40ff52b7808a0fca948c129252122a64bd88a8a56b4ac438d52b38e360fcc958c8db12e5)) (q (ReplayFast.packedGroup 6 0x4a4a6cc3c3078a51ec17887051bcd535e92883f2a9ab0c4412d54d380760fcc9288080a9a3237c46983f2a99f23544118ecea99b46d41454d3f8bb61a9a697cd3f0bea17cc6974d3f9b62180469f54cb8bb61a7aa64c5d10bb61a8aa63c12d103953161e183c5298704d417854c1a882224437b54bf80ba020aa43c047290d52f617582e90bba008413a54bb87860f146da94671ac152e6059829ea96f029406754b5a96221b2a59c0472716095aa58c87b04ad4dbe9b78256a95f4db431c54ad8cc621baa55c66d08d552a640e9364a94f116490c54a592162392a51c5f526de0962a50c5ff060a096a418c83104ad527e2d080f103fd4756093830323a95276318807304e9526e021830f031e4752a4cc6570ec1525e3399230a92b17ec12d920923814d069a091f6a92721ec12d5491a71e078aa47c19701055236053948b90f2210406854898bea011c21f9487a716096aa42c615081d520e034842ca90302b4336846ca8ff0e545fb547d904e21daa3dc3c3078a51e609e870f05e151de339869ea8eb113ca39c04d080551c6a3080cea8df12cc201489f80060014145889f05b151b64b086d8a8d70f0c1e3945ca8d30f0c1e39358a5570544955871aa8cf1c14175546587860f041d55463814a0342a30c83f10e9517e22083f2a8bb02cc14b51d582a2475412c545b887a185402e8414a8b3010c0a891d504b5515e2838764a8ab1fb43fb8768a8a7011ca0b54518c4a10b2a27c6fd025a1392a26c27d0ed1512e0c98150965f2cc4597856d1665312e6258b2706b23182a24c25b288f1c6ca22c97110ed0ebe3c683aea8871bcc38d54418d661b5aa1fc399130950f61dd877112814c861c781710e8e0b341aa8345130a229e45388c498af201c117932097132e24637839518ad50ee023882b07d94dce3869372a8731dc43d254379e4642e418d8f7ca86b010c12954338c1a4732a18c23d0b794dde0789376a7c7127479d4915846203a49f185b2922303a448a891111fe24cc26687d3283550be21f8ecea85b00e42ff8311010650ae418825aa853016c01d808324a20fbaa13c1c90f12158aa12c80b0e5e1d929e9c80127a5067e40a876481eb08b403e819e81e703cc07a8030a84708e49cdc80f27354bce97983d0a84306dc3b8836e911708fc445541f900215b42d8541d902a471a9c6c231271914461fb8510a83708c42d954198e8e05c41a354178c020fcaa0ad2c10f51504e8cd803105ba0d3a910c0b3049e4882a08c4f70acd30cea078c330ade2e0aa07c56d0af62df2a06c56d15fd457e3b79314a2273ad44c99113093a457a772d15d1dca12448964bb78aee15e42b58bb6a8172c643448b16a81313a4294540784560e64401835b0799501613682b6a8071b24a00c10309b14ac69588714a79f05c49e753ff916a231a9fec0b3262d4ebe9d783f0a62f19d414d52f184664bc2983c3f70b2e1df423893070e72157c25b820d09de1a5498b84d4a42315f434487ff044e4d7c9089314a713088c3ff80c927114e064a09380a7f70324111935f27f3467c08853f782b205740185383a70604420c5c2310b36044c422919d105224e40c585b2a7eb012406b53f389d214b29f8c05b04d54fbe03e819ca7db19f414e53eb829208840f153e98ede1e929dfd3bf03c54f9e02580a0a7cb05ec1a553e389964f8647f8938a7bf0d2c3aa82eea7bb0b3490e53db859a0dba9ecc13505d14f5e0c1852ea7ab05e429753d38b5e4b043d1531590024c529e8c3e907ce15829e7c747068911e623c81c70ac94a0694081ad035605748cc5281811a02548cc9280a70b1ac4422884b11f225a49c253c58042058a9a7c471278923f69a788fca79b213c48153cb82e21d1c93253c982ee06949e3c07502254b4e9698112a78b1f943f493c38aca083444353c190ca07929dfc8631175484649c87d92421217e2bd885ea77b05e491353bb841a1592435c4cd09961854435846ca77313a48ee53b783760dba9dac84311b94ece145805b265f004c4474145828a4cba9d8c35726914ebe31d93ad904623529bac3c326e94eae025926f00614ea696085aea74f137428753078efa4c1a9d2c8c303721dbc0ff851b0aa14e8e11f881b25f94e860bb81a8a6c708f49b1539f858a1a929cec913126d4e6e2ca85baa73308041eb53978a0e13029cac91f12694e4e1e7939183ca4e3e43188cca71b03a4088538ba67e0fca9c4c68926c120960b4816705ae2284412535b836e4d6a9c3c8910dad4d6e1ca935aa70b133421c86d8a7074674433538192c21b5a0cfc5b32572067a9bfc68f26fb210c4ae537b8ea61fea9bcc45f26ef1adc26553758f060e0c9b9c7090ff54dc635b82a8a6df18ec9b6c82310e523ce466893b0b6521ae479886aa6d7010406853698f0e0e129b3c77d0b121f2a9b2c87104b54d8e40785b8a6c3039c359924ea6270e6c989535f8af64d7640085b0a6670e6c999535b8ee20dc29acc67505314d5e4019355879e1e949a9c95f118d4d461fb845aa69f244c292534d80fa044a41ec82310794d2e11992eca5b34b6436b5349846201f429c85b325720672961c80525864af298fc6b3263d4d1e40785950b694d1622e84caa63f201c98f5343901e165496d534184b64cfe43d88dca67b467c2d9533ba48e211299cc77708be154a99bd19b06a1) (ReplayFast.packedGroup 6 0xdcc1d64b2f8b46169459754a98b4e16946f6482b808e20aaa32c49b23ed503639e87c896c70d3c1a882df16c309cc2f64afb95f650345b0857b16c550362b7857516cd4dc60789370a6ab089c9a9d2530b614c4629e891911a94c3e8f783d0a5cb201495e9253a5aa1b628f7d2e5119547869a987a2a3af20c40434df7826e13ca6f6c3e924a536d62d285a9090319cc2404db380d210a23d4c8010f5136be3c481c907092cee1cd8395167536a6401876f26a9369603993109b2f0e9c9424afb95f6503457e4d9390261da231cd3ad0c71363e100930e9b1717c438d4d7b847a50726b8c06104d135be0538495296135ae62391b510e2095a6b4c5c909cd358642091ee9abf18942154d5986e63b9a486d1e109ce241442848a3921a228a691c8130ec21fcc3754d198efa157a688c6750d4d343e33a86a29a170ab498b4ccd8bea095a665c31503ae475c12d4c65a6da095a62fc0a7092e033a62ec61700b609a245fc0a70cc222fa62dc615087a01742094c558cc211aa623c6631d3930ee3bf87c6970f185c9f849798c2a53aa45fc49708d51a2e42b8150876f109c217806908b50cbe12d83a1117e21d214fc03f007237da12fc12d05fa0b64a3d825a839b21fc43940eb9a6a1a2c6888ccd01d6073412f82fd0606343a12fcd93039a352439b8c47066a35ea0e9c43f1ba9073630080471a16357c18a825b10f2215446d83f30e6e08541e187f7078207340ed8d6f09ee35a42968d6b0252074c62d853702a1074e1ca838d0e5e31920e6cd8b1ab503ae3008047065e35840758d5f1ae2096c43c887710aa25c462381d31abe07341ca871e839b342c1e08155039a2e1a0e9c3c317a107361ac8d5a81d7180402383db1a920f0c1db83c7078225e46918d971996049c12d887110f221ec42a815303b6074c0e68c471bda0cf414f8c5518760e6c12f8c5f01d6164c4278c5d127e20242d8429f988e0da414f8d5892f334643798601008e3524093897904b621c444d82d7066a35ca4bcc1270de61804023825b10e221e443b889b10aa25c416c8979072a1c72666c68b199a0cb4a324ccd87860f0466683aa9b1705540c98d6a9aeb1804023825a9ac3362c685831b1ae1344669a868b1a9235846888d8f066a35d26c7c1270606010ca4b8db51b5236cc6c78253024e21c443c889b10aa0b5c0a986fd03b6369427b8dae9b67010c1818127292e36d46d9825b10f221540a881931ae936ce1e183c10bf636cc3df83b0a92f17fc379825b05ae51ee44d8870a7274c4c8f1c8291189377e11293929b170c141818d2284bf180402383db048e097ca544c3d825a30f2415c82b23ed30f637e84e6853f352412383c3078e0f04167838d187a098412f886d103a197c051829e9aa70cd41b04d058322020a681c00f05b1340633986a699eb0e3c5e94cf392e22562624c39b1801311e1e183c50782311c624838d170920b641688dc99cf171c16b4ccd8e7a0ec2345c68b1a69263e43e82688d170b2c34586010bfe52ec6da82f3064635d468880431bbe50d443c885502a2064c6d4468ba8f60f0c1e2868b1b3a011c4c78d031a0233cc0948d531a0a1c141788cf519ce0064010825b10f2215446d815107e6061c0c78431014233326a9cd9d0d16263c6818cf328f634040238d529a0734640238d030636096c43c88db19de478a681c04719ce096c43c88db23ee33be24580dc99cf0f0c1e282f3061e0bac3828d8a931f1a2c68c8d491af6041c6ce8047131e0c3c12d887910ee20dc4b88be51a06339c6a48047020e0c3c12d8879106e2f9446d8cef23ed377e09194da99df122c08d83c3078a33bc38282f11b87006401380de99cf51ec08d8d5519cd36c63e186a69a0735240238107061e096c43c883717ca340c13e8ccc9aa70c6c12d8cf98de2511a66cc9710e352f9602d818f00fd1a2e4c7947b07860f1485694c527b21bb42f182f3063e370c6d88cf91b4a36d46ba8d8f1bbe0f846a9825510e221e443b8875106e25c44ab827d19b200e45f28d8f1b6a0f1c1e082c90d9a1b943458db297cb352402d887d07860f14083807f292e52e41ac8be5071e1c5aa5ccd49048e0f0c1e283c117ce2fdc130828310dd525e6a483c7078209941ac8bc08d171e64331868a9b870f141e193d905e6011c6e18defa92625d26f3c5d50bc61a9a6efc3c3078e52e26e1c3c507864f6417994c50dda42b46e14dc580b6020a4c7c3c3078a3674023898f215a53149ec86ed05e6096443b89711b871c6c6ef498f9a323674023947b1bce096443b8971131e37146aac6f10e35263e67d898f28d635524c7c04704b221e446d8dc329b20f6c8fb898f091637ba6e1c87911b60f6c6a4861707860f1409491f7131e122c6e182f11bdf006401380d9023633826e1c6ed0e0a370a6f3cd9d008e352430b947b07860f141e382f306360ba41758123004e1bb42f18705053e34146ac8de704ae370e1ed8d49048e21c443c890510de236c27386630cda47dc2a08def1b86122ca4b54ef895a525aa76c3c70782046c1644ed18cc63b42a58c54308d9482643d82548d1b4824346495d8d1a52c44ae54eb887a18eaa74c3c707820b2244fc369113d539e30a8638a6fb03449be91c0a9cb223c4209462a9c704a40a854e1832e50b2a6fc79d292953761ac8acc9a93352413c9454a9b7))) (q (q (ReplayFast.packedGroup 6 0x872b03c58f0ac958160bc93f2ac0702dc14d5601a2da446421a913e91fb03c40b888fcabff1dbc0dc87a310cb21940f153a9a75250e247ec4070e8e23f2afed0b5214210d4849429986e60a62afdc0c916e957e60c18352847f08fc9cd55f782920e749af857b126e24d442c923f033207c4aa247a9a7521ea2afac1710a4550562bd935f073a505294dd29b0b61557eaaf8fc71de20c1c7b655f380d21352af8c7e90fe61d8aaf7c3a507520bbaaf6c2010ac523f647e84ccaac7558c7e155eb8b2216d2ab1d5631f354bae16d8d9690431dac410492390124bac49155e9900a16ca2d6c8050b59579e2c48564abcb110c21e8f96a85750ac03f55e38c2a528aaf0c04723ed475e01c91d6a12310643654e9f86b60d645e74e97a1223a7c749848f1d2d105e30f8416abbf123c1fa55dd8072560c21e805d2415576e0c18350931f263c43855d980420282aebc539283504368cf810c9ae3187c6b855d5840614baae0c43b22854fa609d95c0930b08941cd89849ca700fc6b094b69c8706e49e093e89c7f57547298e43086638faaead5d5221210ec89655d5886e11048a455c3ab8615928f3d1e708d907ae1b9832c83cf079c0f581e8aba707c40f155d18af64d7c92081e890bf200442f55cf86e60ec28c9c1c12325573605880d69f7701340504e7d9f4a39f42488fbaab97019429855c98b1e1f12ae3cfbf1f36110470855c583920e1aae1c1c9076557061ba82eea76305ac9d855bf8b1613a428440ef802a03baadecfc705f63db27bdcf791ef63822447c837111d56ee247897eab4b013cad255b9910a239c90755b78162037aaccc0172b3156d670b84371f653dee21b8f7aab671fa43f987350ca61d8aad8c8df082956be01b8e0cab5b0de414e55ab97c61a245eb55a9826a0bb2ad3c13102c556960b1802701ad568e0af8330ab4309b41a8559f84da4c62acec84118bd300601d8c009f3311340348d5e98030204928897e8da324e44b286d097ef2fdc1cc838b18012fde5fb8393181d3a8e753848f1d4539d673a8f99092e39c273ac49d091e39d2acdc4911d5d566600f80a0ab2f04e41765595870a071406f55938092036aac8c0690855563e09d82ec8c7318e41f8558d801e0342ac5cac1159e0e5456e49cf8072273a12fc6fd04bd47ae2fc91eaa9eb0294a7a54c5808a5312a4bc305292d457e2b6915ea3ab010c8ea40f58a7203d2a60c6b329814c96117932490bf0e4c42f55658c425592aa9c2312aa5550e2b79542ab13046c9fa5587807e095aa97c0432a5d549e3049526ab0b0104a6252b78be64adaa17c617285d51960209464a93f0efca4f537981e24de299cc1bf26711ce62cb8738a5db08c4976557d8c0255f2aadc17f2ab5560e01c8ccc853f011c14f5421872a5082ac0c5910b6d4c4e1129312a6bf089c9af557f847248ea4c8c3db132125f6122897c9247202449151bb902246eaabec04707e155ee30a86171ff954362f9950caaf3014425392e2aaef18049a05575814a198c14455738bfa517aab8c555090d4f5e3ad93d6aadf188431187fa9aa70bdc6a954758c0e51d2ab6c60723994b0e2bd92c2aad716c49f084ccaad30c3c1898e16aacf01c421455658cde180c2f6555d80da0872aadc27106a138e671c955b2aba10f488e555baab638ea71cd5652ab638e2ab2d55d2205558e21a8faaaac3185c134555faabe0c0c18d9072aabf3d441828f12aabb110c21b9142aab7393421a8e40939f20c403f49cd939a273c2f6555992522422993c6b101d22334465884b120225949938112aaaf1b042f655558b0e11c49a785bb040208142b287f1110d554e07393f92579265e4048996aaa303a435884cca683011c9a0554f81660a72aa6c7e90fe21f12aa5c80b0ec1552639b8766aa8f1ac497255438372550aaa2c22703c5550e11381e4aa831bcc16b553f8b4616946588ba10af632ca95bc435256d54f62808dd2aa77241427247db8aa21f6c41455398e0613caa9bc1930322335aa9ac12928b154ce30495318cea549aa97c30f04b535be1b983b29ad3150c6b48d6eaa5b13dc3b0552b804e006406b552980020fcaa84c5a70b5254226a6c5a70b5235349528dbaaa07169c2d49502a95f52bc12d4ccb8086332aa93c7bf0d41512e094944aaa4b13cc2874d438b4e16a46a155238e5e0ed2a90c04302a1350e6b292a51a85334e2d385a919be4a946694d458b4e16a46bc92a51a89547e059829aaa3b17d431d546f8c160144a37551ba99e0fb2a56c2490bde52b2133c33504cd5466176838690b7066c42d83ccaa2f065ca145515804e058aa89c05b230d544609a8162aa1f04b416c53ada75a0fcaa86c44312fd542e22194ceaa13349c9528d32aa0f1bc4188871aa76b4ed41f853cda79a132aa82c0e904624cf699e8112aa07351c9528d989bef169c2d28df6aa0304d417754ff8cea1a82a7ec543187953ee1b49272a9f31c1409a832305dd53de3f587f50ed153d60ee80d0a9e71724236441380c2187c20954f1845a066c42c89370b6553ae24786611212242c47788d908da000c1fa51d3a3a611b2a6dc6610926150c23354d98b4e16a4a6c4827904e236269fc5d11a7d5366034844b0851531624891f6a977178c279468b8d162372a5cc70505dd131626384c524c903be00f80d681db03b4077881ca963) (ReplayFast.packedGroup 6 0x1acc6205689ad12429ab80c24d056d54e677382b68853144ca9c850a80db01b421456ff845e0f3ab7ec22f100e4c9c1e748918d661b5c44882aa8c9f1adc9bb864f05555beeb7984d2adf31ac4b6956f79426285c01856f58ba2176c350569184a205cc0bb9690ade710b4036888699eb2f4467a8be2a3c30e6440191e1280d5bc633886a0addf164c44556ed8e5e552a327c901112d1916322864f2471055611c941c829f0554002814ea6ab20149aa44cb83e6132a5cdc129024e41525cbcb971735517e01b945e97cb00dc5f24fd58c023f52a09c77f282558f63a9963cabcf1df4af356258eaa5892b06c7532c1916e611c85b8a66b1adc99a5573807655ca12cc03904b15bae2fd9586a7c71d4c9f155db8eb6576a9d2c59d27494f362d093cc904b05ac41255cb80d2572ab5dd6bb2bd15ba619387bf06595b9e3e187bd06615b9685b8e99093a424a771d1291dc612448ad52b9845a4ae24e0c5ed138228c429a8a24adc712ac9715143a286440c21c911ca28710cc21f9142a04b3efc76a90251ca645b2365c6210d955b8612a96dfa88a1c7a267c629099e564246bc57f1252235ab6ec48d1d915b6e05a84ad01bd5b6611e9256990b05ac0b68c84a5af201496b86d6ada35b44b5a56d785b64a62368c8050da216c2b6acc03132e305ab69d2f72da34b74b4e54ab815a52aab50d6a118194e2e11d83a925053f5e3059634955735d4300804727152a762fe8fd693ab275454e853515554cfe6ba933f2af93f562fc85f31fa95b3e2fa85fb0c0244cab66cfc5091e3ed2a06c3a928195b2e378922cad931bcc38e56c78de21c724e7c05b139d4d4e4029352ad8b424c716844321695b0e71a90ef08864322905c05b0072482c12d40e1899e0382b60cf3b031e425ab5fd19903593ffe02e805b1ffd5186a308252ad7b010c70256b98bf6096a9c7d6b918052bf657e938ead77201492951ef900e47bc97c56b996ea0e345fc5413874e0e129c7d413271d5a86b508b80ad6f06e42b795449ca717d472956518fe21fccb2856b5900e0f42b59c6012875488e96a86d491e723cc91156b1849a09fab57c60b08b54b6640292d8ad5b08cc40485b3244a4bc2b55c09d26a13c760c88f1cad53185ca5156a78fd21da2b52c7e90fe61cc43b256a3a5ba4bdab50c38d17fd58fe39e8762ac27034c06a919a96c7574c5b14b61aba6060caed961316c14a1694c963f25095a7e101821302415a7640386d6ad37027422d5699871a2c1a646c3e507c6114a57ed4130456089457e4b97991a0e3c1cd8b96991b32341c68bb8827b04f428756978ee206dc3d248658ede06e42ba85508f4b21943d2520da6be48349ad567d838659f2b4ac491215142463149090ab1f0e14ac78380ab374f8cacd56938aee16c2b48c2ed0bd24662970c20b042603048cc51158b1a1f1275ac23125c1264e75a91131326127c24d9114a5c303242bc92e0916b0b344a388b528415a3e030826a83d305240f452fd84724bf2b46c3151ea15a2e78e902b06063dda086c10d0b615a2671884372139597616d965d07055756aea91c6882f018420b568780920282b42c8012ad55a0e10085ba906320c404155258b165492b19c7f32c66555ab40c1370a1159fe00d802901b12e4e1c98b92ace3080c1a8550f9c9259c485853a98de6543a9b6d36d04a9464e21a94e6994315ec9d44c87838a464a5cdcb9b190e0e5465050e59d5a439424890ccacfb13c42b3567b8e0a0bb2b3cc0f909a913b6276852ca27f392489f843d22d9504e1198227045a2be2637d55b282531ae6378c6d0ada31aab3bcded0a1959d67249119086e44fab39ce492232110c8b65671831e3d22b37c629084d59b617f903eacd71fc43f487270f8d4e3e5a2822117350f362fd91d683d30e5c1e6938f03d159a62be857519754e46112839727220f32538ca7113ce0e5c5245667816202bc10e566582760dd4174566380da10aab30c6790535597e05d821c8b5b4b542d6565d84160d3ab2dc3e907c61422b2cc015003e037ab2bc58b0abd59560b28352a3b715bc0dc91daaca70fa4a138aa8a38b15e48e256518e521c42b27c3b708a159361ab8be6a9331fa43f99498a7c3101c2d993e12669592e0af81aaac9302640bb927e879b08941cb83ccac8f17742f186caac8b080c2965641ac822db41c68bd0ac870e5c4f05641872e0e2c5b8563f838a0a6a0cdc801029215ec0cd563d89d614b28e5c20b239558ee0278162ac7319bc35055d3849a09441a6419b844216bc49b893510b248fcae9819aac6f50f43b8839513021e8a9dfd421072a06dc9df56358cde1a8ab19c4192c19555e3629556ac631fa43f9865d0ec122965c0839b18710c7646488a506394ae695c8198ab37586c2f650e7a1ce566c869562f803a00ac06f562d86b22fd242dc35b10b558ae1ce8b72ac531c940cf485b8456216ab12c26d2c49589e3f887f309d61cac388485b82920e5c42d562585be0d32b11d3e1099158863f487f30e4a1d8ab0fc4eb030314b4294818108555876601835917d1586e1f483e50a51586612883e90e1e17b2b0bc7e90fe6585632e8768938326f44e085ec946328b451885ecac270b7c1a756118eee06fc2a84faf9f5e10dc7d1560f8e1e143a9f1c4eb24ed399e7a993e31ccd58362758528ac1708e42de5609820a)) (q (ReplayFast.packedGroup 6 0x40c3e757ff85b65e4a73ec68925ad07ae0f583309ceb39d473e57fd837e4c2abfdd0b91f8e0c2487957f98c121a8abfbc17903513cfe7d3909d061e3cfabfac7b90f621feabf9c4a9110d5fc639a8766afdf0d44316875b29055fb6113856f25355fae316874f290511ae261846a8f17155c3c557d98cde19c43fd54b38c0252cabddc311061243e2ab8c6732ae21824bec960d0a161c9cbdd57e98ea25092ab8d5710952144abf3c48f21515b3e1878aaa89db1d3c27656a78fe65a9a23ec0fd08f93f56b678fd51f4a17bc7d147218e421cb42f657e5902e5eaa61dc81118755f8e316874f085d5f860048288af3f5e7c76c57dfacfa1662067c0a7019d5f762f986170c715f6e247916eafb31c0cb064d0386d2340c145447d88fa221abebc4a928ed5f560bc97d38e9e14b2be8c2270ade16c2be7d77b2e2157e63ad95f8a99f110ca67950ca9cb539462351bf846e46fabe6c787070d5f2e0cb94beaf93016ca4744df80ba0f8446f881d09be516abe3c5051e195f1631891ed04e957eeafd8ad28ab719ec2ad8486ae6b02fc33f829aa09b5cd4472412f825e21a2799c6f128913c2e182831706363c2a78dcf1b06060c548264f1b9e660bf478d57c38ea24c62b68c3592da15f060db839503c9390e2ba8e42af7f205cbb357bd814e077424a80d0af7712a435342639136091c379812710de20741319540ae2b12bca3a5345919a240435880e9268a03a446688cb10962594088971501861a0c25e57b9859a40aa9bdc5a726f55ede9b982f0aae3144cab8850ea5571bc409492aa999712441f7490d86ea0bc209bc12919960c542e1890c822b012c09b410f821e07b408a57b5877a05ac42757b384160e0abd8c803037215d46ef57af81d2315abd6c56b08be4e52969c22f01d24b4caa853958b624e542a95223a4464af2b2fc297016e597abd5c7510ed15ea629c85b2af431acc929c80524a65c324e4d7a11db9271e4e489c700615e9e13b95da85af04b416b547b825a51ec16b57a58bea0952bd1c12d292d4b1e9638fb4af43448424e917caf3f447424e9178990719cc2434c639682320c1ab8c62af3b192432985ecaf37179c2ec86a6ad2b3a64b4a9092ae0b12e4b8284c0953b17cc54e5799893a3f12bcbc5e70bb21a7abcac5e50bae1a7ab80c24f2e015e4e3a8834e85bb0b741a55791813e06aabc7c03d03ae0342bc6c5fb0d1a5baaaced59d10f15e2e1ac8b16af13046cb4348fd8d6e23f2bc3c6630d1d5b1e2d385a908925dd26fbcdf70a1137be2ff8def2d8d5e1630186e50d411ea640087a8af07011c0228ee8af03182ca3b543b8c021104a1d498f931e095abbfc23903514f4e2bd822727a54896b8692252d695df63a78528aef71ccc39185ecaef30f1c36387faaeef1a6c37557758c4a109abb9c5b7040213ec2b187e50b695dc62c78478a813071ca04576f84ee1152bb6c7bf0d4d5dae3c0960d0ac95da646f840ea7834f043d15435847a16da936d4350086049c9365767846e0f5abafc98b119e0f3a0f4c35b03d1595e3129482ac1b0f9c304975ea44f1fa43f39226a813070c018447f89d25834a04852b0fde1d5c10586a90bda11fc2b3447788ee595abb2c52b0a52084c3f984d8ac8b50743a79644ae27203cb89453189a613543f982130a614cc60e49330ad071a0c25d55e7901e1624b4195e68f031e043c285ecaec71af444354658bfa5192965c5fd25951d4e31187530bd9238e2d0859d11c55d8633886730abd5d7e33985ecaebb0104b9988eb07e15d6e36f87faaeb316842ce80ad0cda11bababc80f0b695d56b9b97292e895d4e40986eaaea32054b88574f816a47f2b6dc04f2db55d3605a9322ae9712b405a80daae930c6c12c48e391c6237c47788d308d2000c1f857338b421674b9952cb87e64b2cba3c6f10b3a167c27055598b3a167c37897452ab21382ba2c59d0b365d12ba1c59d0b3e1bc4ba183f4ae8b1e5c2bf5743a5961382ba0c53d00ba245c46f8410ae7f167c2cd81910a7a5cb4b9ec905122d5cee48d88e4ae7302bc05a8886ae6f16842ce866108cd52162d0859f29095cd648d853cae67029c23451ada35a5cb2b98c1d92e5a55642c0572f83b21602b96c59d0b3e04a4271572b88d25ca68dc8926ae4f12cc06e4137826e00c2b92c8190b695c8e40c922aae430174208571fa36a02ac14581bb10390b5e37e82d6a4ff111431f4089811249faaf2c66108d9542e30b950aa73b57a49ce85248c9f03c432749238466248a9f6c3c50ea21fea70ac0731c29193611c85b68c83193432085eca317206435e85bb040a13627d7d18b04e9383e70795e51f5d3856318842a9c1f385470684351c1d0dee1bd93eca89317fca2447078e161c1c3fd47018c16100a37fc7010dfe1fea968c77f070d361e07892d09b0b361c6c2821c91e7202411988f2ae3b1d343a585eca487201c498924324655c6e3a79424ae3319d4aa7571790264aa43a587210ec55c5635886d6a5e708bc97952cf845e03a440386b1259d5c4e2c985b4ae231d3c3b052278832489c10984d8ae1f195c6c951d198be474445f52f3a5e6044aacfc7512b3d54e616481030d9254e426b53ef84524fbab86c80528355c2e40587c4ae131c84aa540878e9e14ba042c08700020212b83c8150b695c163398488ae0718b43fd4c418d62) (q (ReplayFast.packedGroup 6 0x2e6c4f885051b620c445034db187ca0fa483a851720cd332e064938297370f941f48db113e20c3c503d02f0a2e40d24f8c3e507d23dbc28b8f68863b14ac179818717364a3c3898a070a6e14d4179818717360c746658db1029227c42c889f49b630f941f48f150a2e3c3a4f8c3e7032605247428ee320610c76179818717364a3c2f487c10e2615a401783e707d20bbc998831d029227c44fc89f50ede47846d8431d87d20f9c2f482f3005e0bbc998818717364a3c3e082ed0ea21c4c1c48569063a27d45528aaf14fa0884aff970f0ffe2ab218ec2f3030e2e6c94785e90f8200bc17687510e2620543b4831d0cba2a0218ec3891b62501c1ad831c9b6349645074b9b805e00740b14a078a560bcc1c485690bd200bc1f383e9140e0bb417783c50ea25fa4998837715422a643b791e1141e205cbd589ed02920884aff87ff10022a7c54d85a30dd1281e29583e3140e3d9c816905d061e5f1a503c52b13da061c179802f003a0f940a481631e123c3c1ad83570866283c52f8a79102e1974bd5452b8ad20f8c1f38a07173614ac4f1831f1b623dd48348e8f20ba1244abb4db1940e2e6c2b4852b13c6586c2f285df02be175c2f489cd063e0f8c1f48db11ece3a2482a8e8b807e3cca6d8c3e51d7636c429c843315363a2c2c8849115093aee2fe8ebb0de21c6c916896d000a54ea771c49113d536c61f183e507ce4144219905e93c700bc00e81633006293a295c3890bd200bc00e83e707d236c418f951113c60bb4177933114a214ac2998a530ea2067a295cee30372167c0a083e307ca0fa45248c8d01362694111852b03c621743ed88290a363b3676691049dc70ee41df981314793b361f283e915563eb23edc91d0b3e145c28f87da9b6336c466583e51d76145c7b49067008e5b2a75dc3e915563dba6d8cccb07ca0f9c1f4843320be3da48318e8b20ce180437892b52b09332e1f183e507d2415428b904e9737281c9474a55a7fe5082503c505140e0c841f183e914aa36c428b8ccb1ece3a24786902d007e2e6ca25885110a6241443b84e50b8654ba665ca551b625e0c2198ccb15563ba2665c43307ce3aec7b18e6b1ed6512c9358cca9d7710cc5554db187c60f941f3905f209e3da47878e8b205e5e0c30094c524d6512a52ac3e307ca0fa482a8f6f20c63c5481a84332d9d291e2b483e307d227ac5448a930a1e08940dc93130282524251dc751069928ae8dc88d32b09285e0af850e8a43148450b83e307ca580250fc6012b09285e13e8a1690570c246ba46f9a41225d22a5c601105514ae074852b149a136c51e4549a9663cea290c52109163fe450b802f07c600741f383e90a96143c0b181a30a921be45158a1f14764a0c5079643140d28ee2eb85e50d4d28ae1f483e30a12175c2f28db08a971484245802b07c600741f4854b0a16037c24585d70bca0f8c1f386f90f7a1a9a50fc3e307ce439237ccee52256444424b8eba8a970f8c1f385050a923b8c7669111092a3aea2a4c48b2c5d148650f85211f7e3fe450b802b07c60f9c1f485490b2e14243df9589097d15261f183e90a92142c28481410e264bf42a58a3b0bd2175c2f285df14620e244f0822707c60f9c1f4857b10024f4c3d4912922fe456caff85af0df253ac2738935247e05122a5c3e313c655dc52b8a530af644a22a4c5910b1615a41c483e307ce0fa4b5991112246152c38985051e76152418790968a93278c52b8a5114a615249e9454b87d20f8c89183e72222285c017801d225e143c3788163212e1d9c1888a4913c6294452994490136195c2a5803f134a4bbc52a45219f7e0f8c29096b3219914867df8ff91456148418496b330651486525859713c60f8c1f283e707d2295c1ca839b148e604c5079331147a29441df852b24b2294cc049577220e148489158099002476a295c0e701e22694c128a4c8a430f941f481650a4214ac5274a2b9ff2281c7df85e90bae00ac2f285df07ce0c2450f98332afa234c8da89e1302e0e441cb98093026283c515829b111628c42b7915b24e640a2c19c3e3212d3fe67fc82f3306544ae24798349ff30f8c7cf8a1707c63fe42fa827d22553fe61f182f3142e60dc13b8ff8b06f0f8c1f291070c3e285c12a827d10e62534895495d807217ec4ae4ecd891a126c7665835893a3b3250bc3e307ca59d450b583395563efabd9c2db069a0d2c3f797b2aa17542ca864a17991a285ac18c505097d56ee2fc95ba94831acc3588a4109b62a0ac17c7ef0fca1d92c16c54329015a3e30f968eb0571d8cc14c7ef0f8d609e1608a0eb013163cc04582587ca0f9cb3c582381ce60861188110b03f14642a8581d8cae11429fcc23127f216c2c0dc23125ad60662c8864ca5fb20542c892fd3021603e1f283e73001601ec03980f13f1605e1ce8a3a9e37165c25b4f0b9e163c6ac0ac6a10975299e1f383e914ce4cc453d58138572283ac07d80f155d604601783e3003a0fa428585090e6e058ac07c56f1551603629a89b8b0173f4c7b982fb1f0560261f383e91a31601ec0385750af62a92c03c9f50ada27c2c02c2db0651600e1f283e902f214aab0dc74f2c3550e61ca94388b73203c2dc532d8e5e596a26dc6c909b52446203932d0a66244226dc3e507ce040c26d511387c60f9c88984bf1515600635e84d2a6774e3499d93708f9f) (ReplayFast.packedGroup 6 0x5efc11c8a0f2742296c1aa852a82570f941f4812a87b316142c98591148e073e4a28a0e82573cac28b8f2e80bf586c2b483e707d2017c0958a9b1532089c998858d14d62a843b8942110020e549df88b30282260494787130f4504ae02f828d07ca0fa428d853302561d2409781cf0a2e39cc18b83151d8e141473041cf9cf20c5c18a8ee10a0a3992097c3e307d204bc28b8e7915563ae2097c3e307ca3acc5558e72825714cc1f183e507ce0fa409581d7025e073c1ec8aab07df443c28b910087b30f941f383e91f52145c7db41cf87ce0fa40e785171f6e3d1c18b850522b1073e1f283e71f523d0418b8505227504be0eb853307c60f940978517039e14147778f350c02521c1848f20839f145c1f183e5039e3e5c88583171d15073e05383e5008212441f788d311ba23648dc887b12e211b42e085c9039e3ecc41590a6839f48b41ce8714825f14cc1f183e507d2139c282812f228e3eb48828317155504be05381d7039e14cc113859f07d2147428f812f10020e741ec804109222aac1f78fcb11a648b48dc94f287b3029c1f183e91f3a368c893803f0f2225eca2488710b9246e4262846e825f0f8c1f4812f1f3a449c18b803f0bfe5b7c4bd412f814e167c1ec83e9008212441f788d311b246e44b8846d08d217042e485cb0816131c38a881d1bca04ba273c1d707c60fa479c8ef315560c24792412b8a660f941f488fb014e0784020849107de234c46c91b9120a25c423685c10b92199433490e9044e167c2b485170a32139c6c881290256078c795885d0a0a250486f88010e2907861f183e507d2078228dc3e307ca0f9c1f48aa52662162c2c68a6d15162abc1ca88fb0e9212440f0d0cb0a2e431202fc9852c36289c146961b00be177c2b4853503c2146c51184db304a4bb44d1451b87c60fa41cb89e30e5e143c3ed84db1386057c51e41e18a6a0f8c1f481e10a360e5c4f1872f0a1e1f6c43480f9133a057c4d2486987ca0f9c26a47db9396057c526451b8a6614d42b483e307ca0f9c28d80e309aa272c53b8b9b135d1d261f283e91d4a145c755451b90120ee411381b9079e16741f283e9119a23140ff87db0a36436a0f0c5350ad2039c0f089e325d9078629988090772089c0dc859d0ad20f8c1f485970e5e143c0a086f5072e1d244348829247e24cc0f092bd01922a3cc078a828e930f8c1f283e90a36147c76646f5a9225bfa2efca0f0bbe14d429997bf082a27122efca0f0bd2175c2f285df2f7e273429c841514f1186e0649552882b0f8c1f280ed8cba114202fc1b90b3a586c14685690bd2175c2f285df1316165c076822713e2604c5078a1f1542290cbdf876f1002507c1df86b701e22734499893f2ad614e448e882912825ed42a8805f0c361bd43a488e50829287e29a8533143e0f8c1f297bf303a27125cdc09b08a5287e2eb85e507c60f9cc0a49f193e22a84503c39b1012089c0dc929b0b62050449a928f12be1c4c18e49f18a6a4d2c4f1c39b072e276452b899b8e6e568a076c1b907b20f8c1f28a9b13362abc3b789e3077208941cd88fb13e2218c46193a503c607942a884c7007a04a47c690c501da234c50f49f1919a4c4a48fc59d03fe21a44a1891f303d278e3b781b90b3a0f8c1f29813141e2914bdf83bf0d6e03c44e9816d0a6e0884a4f886914fa247c2a8851912861ffc22886571559262e2a0961b051a15a42cc854f130b17a42eb85e50bbe28c247dc3e507ce0fa486b851721c5153e0dc83e307d2089c4c288fb0a9e1cbcbdf850f141e05040af880914960e5c94d454f930e117c11381b9101216c4499891d131623e42a7498b9012089c1f183e90e5e143c0a0815f25360e5c4f14987af7e283a2a7c5530a9e1f6428b84c891f717a401780250bae00ac2f285df003a27344e3845f11f6270cc0988090b624e5449987d911f2247426485170a9d23ee22f83bf26f21adc07888fb279a247c28d854e930b14d4513428dac360a32444c7510ec91e9611281b903c514ae2b4831d130e262c45488cf279e26144f6431d8ede200c3d1428d8a560bcc1c485e9005e175c2f285df07ce0fa418e89f105da0bbc998828d139a5fa43a887a52742207e11b83b48f4b2a64550876f13da06e42b483e307ce05042828765033e1ff454d8599044e5a0c3d2428d8bd20bcc01782ef06ee0dcc1b382ed07ca0a343e085051112207c5cd8db11d1e281c74a830f1cc13a3e1f283e71e820c3c84f4db1a0260c3c781466d814e19b41454b9b87c60f94847830f1e69207e1f183e51f2e3d7c739881f1f620f946998751078a175c2f283b50d420f5437497aa91130fa428b88891f7a0f8c1f383e9061e399479c8f47140e3c1a146c5e905e600bc177837306ce0bb41e293e900560f8c00e83e707d2143c0b19691051a2e6c28b91591dc23f2c8138a07224d2e6e1f183e507ce44ec763910b1f66408c503c0a7092200fc300866d173647da146c2f307c60f941f38a07051a17fc188909f1d2a404c84780a72b0a19b45cdd4cd11a50a3601285d7005617941f183e507ce3e5c7d48d331ebe39cc2fe80a70922207c33695851f62234c3e191b523720a34a5582a109860ed43508237058e5822503c3e90a2e22241888fbc91130f8c1f383e921563dfc74d9017212a029c248866d051610cc444957c93e314ac1f283e9144e))))) (q (q (q (ReplayFast.packedGroup 6 0x14544fa805f14a60e741f483e30a121c4c28c812b0b3e601c55281b90ede49e44c489811186607c4a0428dabde4a0a0d8c12b0a6603640d884e713cd06c606c81b10712146cbdf8a0f072e073c06c805f14ad06c60958533004a0f8c1f481b1039e1424285871302820a3454081b1004a0fa41f185090e26142c0a0828d0ade06e4aa2923f126a073c11383e524c66074558428d8ade089c40095fe839f009499641b181b2009414681cf036220244008a0f2f7e1cbcb2983b2851b0094b2d41b1839e1cbc0d841cf80be03620d8c713025614cc06c802507c60fa42858141039e06c42bd84e71501073e113812b004a0f8c1f38aa914a25744a0a80c30d0612fc0e78a888363050438983e707d24cc49e8855f29f206c43b692a12a8a217443188b313121e8c52b8a6f27b6298a095c0d9004a0f8c1f383e913da142428587130282057c527812b1536089c3978aa10af620041ce95ff15324cc453594f9277e4a841668a5e8257009432640d9b0220096b0d8a27082a009406c85350a66271206cc025082a0364b0d8a2713a614dc53e4025804a0364095840b141e0a3402f8a5313ea0e5c4fa80c32c5e165c2c58aaf2f622a92205c02b003a102a146c12b2c361054513802500560074299828d141e102e16380d6851b017c205412bac3610545138025018615a4095853314fe017c14689a9304e102e2b483c914e24d2a146d553257a28fc49c84db233a4e3453b412b81b2017c5298aad004a030c2b4840b0b2e162c4fa8aaf154a1ffc0dc828d058204ac9c88a0e88170364b0d805f14a6289c012802b003a102c06d812b858259240958a0e88170f941f490a10a2e42ba06cc591004a00ac00e8d7b01b1101e1cd97b0851b00ac00e80d6825f14fc28b812d0dfa5cf4272412b86aa298204dc65d0ecd00962e580251309017e1f183e9025d00962958025039e1a0c24585cb00be0f8c1f485350a66026c4e2828d0f7a1f0c3dc850f02565d9c0af8a70851b279c11382cb254229642b48a810b32200428d854114ce5a5c1668141051a292204dc0250a56073c2eb85e509161a8c1f183e508a214ac01286e5039d009604d802507c60f9c25d86e50816101c012440b8b96261204dc0250b9614ac02f83e307ca102c04d840708a2146428a859f059615a453e853713a64a842cb858b14c22abc4fa8aa50e8e1ffc3b7894712be146c93c854f8e261d9a28dc3890736261a28cc3b9077e604c52244078a5614cc2b483e307ca0f9c22884bb0d06165c2c58a8113ce101c53d440b8b9614ac2b483e307ce2ab42cb858b156227dc55384bb0d06101e3b78227140e4c545078389143d0f66203933481e3201c36c409b8b96102c28c8a45077e18cc012852b07c60f941f384bb0a3659e454b80f1013625a42a7409b87ca0f9cb3c8a970ad20f8c48092df14fa114c04d89d307b2165c2c58221155e4e94552454f8d06145436987ff0b2e2aba28dc683077e18cc4da80e70ad21b542cb858b12d22abc4fa8aa504464e9228cc5cb08161454319852b09b6604c54b8807057626d407486d9259e25a403a8901191a4b7c53e45158d621acc54b84db1489102e31980250a56017c165856907c60f9c20585152d06488a28ac8050a6a167c2b483e507ce267495085970b16269c4db899f13660ef40b88747044e1dbc0dc8515135e135426980e30d56247a28ac8050d62146a205c52b0a6614d431980250a2a15a420589c50b2e162c04c82c113ce29ecb258a0f076a27c2205c52b0a6a00942e5856907c60f941f3982508a612ec04d868313960f641f7c2270a3100962e5852b0b3e145402f82cb0ad200bc012802b07c600741f48a8b0a6a14cc4e38a752542296c3a383ef0f1a1cbc2c6840b0a1e2a24113814103721d9c3198657151e290497289ad304a2a0c2a78389100a4a6a1f7c3e307ca0fbcc0e8a8e87df2a2c549880105964a8452d8a410b3215a41f183e707d24cc453489eb059a58dc5258713142d073e1f183e507d2073c2ef83ef092e19a475c41cf87ca0fa433281cf09223b7c28b8ec48b9714ac0aa85ca8cd3145c75943ef87c60f941f383e907dd177e24e848f0bbd19961f183e507d2449428b91088b970f941f38669301e50c42e585910b0a19943688537137227444e5899d080e117c0648ec08da319a42e585910cca1614a18980f14f6279c53b89a908be03242ef4669902a10542c985910b0a5e5433286690a6e29ec5408a7f13ce1a240e7845f14ee136c97a8a3f271226a2334c9d7137227644e88689039e117c4e584db25ea270c9c4899c8ccb00bc012802b003a29d429b89c68bbf0f941f383e91d82145c76545cb87c60f94c0e452bac36289a28dc94312765f4228cc6b10da1139e04f8c8c898f1cdc19444c5902e0f5a205c9eb0b2e27e21ecd80d13e9017e02f89e0851b1cdc94741e1841606a20e7c3e507ce0fa48ab8517227104be39b8a16825723ec3a4849103c1017eb0d828d07ce017c09588150b22164c2c28a8515422a6409781cf152a117c9848ea7153e0324a1889b0839f136c97a980f148626c49c48a9e825f0e6c0e7412b8256017c14685910b26073c1cd839713c62a4c29b8815025e4bd406489b68257017cb0d828d005e0094015801d11f61d240f084910b22164c2c28a9315120f6438985050e6e292c0958149138e) (ReplayFast.packedGroup 6 0x2514151c2a304a2093c1bf9299098e2782151ca2d0b3627741138251049e0dfc94c8a0b036e22044d183bf049a0ce47ac8f65054a0a8c19e8a35100a0cfc50489eb13ed0cf6128824f06fe4a645058f6506d6268c1268f5905460a9419e8a09141e166c4d183bf04a2093440492f1119a23140ff89ed12810cf64d182a3054a166c1df8a16867328b44ee822704a2093c1bf9299141606dc440833d067209347f743398b360944127837f2532282c4d183bf054a0a8c50f8a090582283440492f1067e233419c81fe943f268c15182c113ef0944126859b13460efc50692f1119a07fc0b2834a867b28b44ee822704a2093c1bf9299141606dc44089a3050600a400d89a101ae0cf436689f7143e3a1c0648a1b0d365e348254a1f93460a944d080e70b360efc4ec8a09142f0cfc4048a0f858628324fbc6cd003600a406b89a113ba0dfc1268e810192286c34d978d1fe50cf64d189a101ce28b42cd822704a2093c1bf9299141606dc141878d0542093451a82c9100a27ac75a8a09067a27dc4488fdf0bf60b3498249f793d628241bf8811100a268c35980e70b360944127929914160efc19f89f706730ce481549f7900a166c41481ff1266258445d92bd0dae0dbc2b486830eda1f2a19ec9a301ce0efc128824d1d023a1c19e9382910327dc1bf89a305820b0c4d089dd145a28d493386b3100a225c923893b12c24af4be886d70ad228a4341877d110127de128824f06fe4a644fb8a0c940f268c4fec2a1059127e63598805270e499a4fbc9b1203527be4f7857b13ed27be4f7856d13e527de2ba8aa293eb478c1e549f18aea4faa1c5c38b13e91e864629247119a0efc073822f0dee18761a181fe86e30dbc30e837086ff0dfc1288a0d1472200c4f889dd044a4c4c46688c710c6257c4fb8a03064e0ca40a0871310fe28a430f8a0b0ee206dc94f87a103be15a42be868301864e5c50d49f786fe283451c89f113ba4c4c463895f04a209348c68713147621fc5048a2913ea187c50549f586aa5ee24f8ca0d073627724f6c73f2ca91bf637e889f04bd2766128824d14750dfe1bf89eb14110dfe2638a0304a200b4127801b102e5efc1eb816304020dfc4ec968b06ae26f24f5c251049a0d341a587e713cf080c1eb461d850618724f1c2372505131e12884c693c3280c505839113b927665018a390726282a4ebc179010d274e397876693a3201435892cd271927164b2919d049a1ac490b86d9138701d44d6c63304fd269612687da934727f44d182bb1341268e4d189fd057228324d1c9a513fa27144d682311012268c9a592f1138628824e6c251049a059419e89cb869628224d6c9fd079226b24e2c2bd1469270e4658965119a240442585690d625ebcb7e96f9268a485caa886d9093e01d4202863308b229ca4d2c9a514590cfe1b5833d067e49924dcd2d1075526de4069776936b0fdc22849b39eda3df417c8ef08e9308bc4038748935b0e244d68a0d136327741c68a0a935f08bcb5a49a593fa2694126824f135e1fa415b82052b0126beaf589a4935b0944127837f070208343f89700934b27f450d82bd134926a610982b6934b0aec4d24993901e16243be89930abe13ec3e249a7871e5bfa4d2c5e70bb21a8cb3f9713146a269476d89a1019227724d2c6891471268e08186c92e01267e2ce81b90446332a4cec61f0761262e16286a291cf1ac411996d2914343fc7c983052091220e3be87c890ff15d418e47db8cba09fa374c2510d6b057c19646458b22143230fc1c90fb5173e128824f074e4a62230c6c3056d104e00e86450dd10b563f787e707464e641c1424784d6171c16a41bb8de610dc30f85fd00760f6c02d824705f60cd4b478885110621fc473883711b622842e78413297e02041f8954105aa1ad423080e9032a06340dd93cc930f0e0c1bf867d2a3d261665b8ba30aea32c24a3c6172a3922d6b3a8869916a21a42198e40923f166421448fb8af6265a472c01d0f061e1c32048b59c7621a621d8441220520ae01d91ea90433aa487681d91e591f6e128824f0f120e1a3d3c4e92fa9043611385790192043209bc1d7026d1e96403930e8f23180c34f4749a64e5ad2369c5fd07e51b4621e908e8cd338ac21a8e2e8ccb10dc22190a28bd3204c32c87628a331acc28c45e5901658fa2efc0e92679175e45688728b971fc43e4452b902e204c16445218cba552228dc8152c29146612e82aa87730ee40dc93928a2b1dfc1d384e78b2e259a26dc81707ae080c25f84cb84f25eaa25fc75106a11056414885d03bd102e1d282c887d3208404143e784565ad21f1c23707c50f9621e852487c70e9494142c78a86160a0e7c231256506f613a827e83631adc9f0412b9202230c22f84cb261503661ca929c80bf06f4964402f85861a82015c201070900961bf838104021f941eb401d8a42586c012802b07c600741f480d9036219344fa85090a16017c0e787130282294c557839d005e2ab40959807154a1dbc1f2886313120c743d38a0f0d060b1c06b911287cb06e43d281e3141e088c16389b4825706c401280d90c9a00bc55683e907ce157c32c927a805f06c401280d90c9a073c557805f14a614644fa812b0b3e17a401783e707d214543ff83e52662157c53682ef0eda4a84530874711690f960d8802501b219340e78aaf0ffe)) (q (ReplayFast.packedGroup 6 0x201435981d1112e25a493394410db217bc11f8493092e554a1dcc5790c3507464d18a210462039c42581110226201449d85b12e1a166c1df92e92aa2029c24a843b0772147c0ff81d10b06249c8dc95e5290227e21dcc0e70d660ee44b0924724ce0aaca4091b3241d0ee635994410db257948d9945a847f52048dc91aa80c326841a0823102d620144d1806126c2039c35986d712d2212c089803512c2491c48080cb0712457c96c8a95134608fc510406194420184118880526be271449c406193461acc1188a9501ce201451083b925fe268c07386b304622a541dc88970556499c3428687100a166c0308903109a044c088805b1332102a030c9a301ce1acc1188a950772225c15592670d0a1a1c402859b077e090c974955107be02b40308595087a102c9c69553108a15b43c9894110d61d0c3a0863e8b2b268c44b926725d2554407386b30556185c3438231152a20142ef8a9b087215b4a40894d11d9102e45d80cb0712268c1df8243006a5394a3187711076250cb8f837087731a14118893b10962404a0f8113022200d497480a723a50d064ee89a1081605ac1dc8a2114721ffc2d08a0b0ee206dc11189a301ce1acc1df8251049a271445c88670fc650840b283411395102e0b583b908162834b778a2c8817088c4d180e701960e241e4880718ae5bfc1d880c9144228b450d859526890ee64d1816b07721b3406582a1081628e21dcc9a10d6e1e340658a0307460ee235bc16b0f1a268c06582f3076a26849c48a1b274628b20b5c7a102d61adc51689dd1326032c1c4856f269628324c9ca0b0c3e28a23d0c9a102d628b451a82c31442032c1c489a313ba28340db88092d5a4bc49a593251d6a2334462856f018e212c4809247047e24c235bc2c3146912164ec8a08847f4ddc99a93711b0e10eca4088f511da20e447094bf0a6a483a0b5ca350d6e032c1c489a3077e0944014824f0036035c0b589a113ba288407382230b42121411f85952736508c50684bd040226f422e92d126ee282c48181b7119e213442783cb031a24c2242c02902d6179c24287a082d700a42f3869b090a579c4d183bf1342277450d8a2901ce05aa3d0c0290036035c4d183bf1342277450d80e7132628a40b5c16b133d1ade4d08a1f05860ee606583b10c3e268c07383bf0bb2179c51489dd14722884506859d0ede06e411193130d6e200c1dc88c502ca250439f87a114e6282250fc2c3143d2ab64d18a35145a5e844d04aa98c061a82553c0712ab925de1fb877d0e5e202c51389770a121ce434a84ef0bd92a96408940c95473e541838f64954304040184a9f8b2e1f3252fd34f14bd2a7627493f30b1a472a54dc231257d262e3038051094e112420146f98bfe0c4437c8d8a81b702d402884a701b6182c339898a953300040058150952f16142dd820327e52a562bb8e7c8c7f56e4b47463d8c7e16fc31e4a93806e3412547c6292e051c8613c82b6803b00743904a8b803a5f3a08ac01d02292a2600e979c950b0074bbd4a83803a5daa3c0c01d0f0111fe00e847e8ea700743a94a81803a502253fc01d2e2d29f600e971c94f7007499b4641803a190253cc01d2d7d270600e89c094ef0074b094a75803a4b82539c01d16c529c600e8b6094df00746434a6d803a58ca535c01d18dd29a600e955694cf0074ab240f3803a03ca532c01d27ed298e00e922094c3007475f4a5f803a4c1a52dc01d2755296600e928094af00749544a53803a49720d7c01d035d294600e9238931300748cd479f803a4662354c01d0d5100c600e80308bdb00742f6412b8ae21ac434487ff0ede04ac4c4879e949f00748e7867d2ef529363a797f7064a1d92525c3a9147129262bd92e4948f010473d46578cae29163a78d929103089c44043d1845e0f424d3c803134d21fe1cd887e81e31acc0784a4381f25fca520c22d2f5128fe03997c4947b1244bae4a278efa4452119c2332449288e2fa94d486ff1d2c1bf4a1f876a032a50bc8152bd5243609d890c941f1df4b03497b807e25ea4fec601153905d62fa952e811305d404442dd82f60b724fbc4a52f0127d625a80dc93db1d2cb8449eb874e5b5a23ec6c108f9278600e82a113464a8a4d8d5250a252696113929a9103200465048258aea57fa3bbc2272bed131e125882483d308ac0f441b18a6606c20cdc39d03350dfe2ee961e86d71d2cb14433f858a28d219ec0f9110d0ce604f89a4854b1d3cb7640cb81962772151c02d003616e40b140cb854a268419c82a505460944127837f253228344d8822504a2093c1bf9299141606dc9a18a1b134617642f382c50d4628d419e880725ee28a446687770ae6230c2a98ddf2672032c8e8931e86730b044d082a585462514128824f06fe4a645058339141a0a9415181b90b3a268c11180e706fe0efc0b5882903fe2764462889711762824b7f83cb243a1f4c19a86f682d70944126816b141257e4512816d067d05ae0b5833f8b7226f219cc37f0546203c4ec836b06722824514816b0b120cfa1b5c37f04a2093c94c8a0a867328340db89d90672268c152822301ce041c151837f077e0944014824d0036035c5048a29067a1a6c50d80c91d0e3a0467b833513e90cfe94389bc867b203c9b343399346041c4fe42a5854a0ce41c68a0c86730944127837f25320a944d88a64854b) (ReplayFast.packedGroup 6 0x32cc2b78ba48e3b120c2b496c7096d1ade18b825510ee21d44b889570e3a1724930468f958e2b0c2b68ac48c3f14d429c8cae8c3b3614676818f1a41186e02c83e88bd705b4a7844838fea509424185a30b4a165465f8cbb0aea2ea22efc56f0af632f22cacc1f0ada3092261c5e30baa1a8a241c4c309063702261c483092a12342ca84c28b9f37dc28945958cba53da2c4c8371525120e6da84828ad7016c02e8d4c8987130c6d0946f19fd151e0178c7e898737742498dc0890716942d484831bba127c67f44858b2e1cbc94944658ad6498a1fac58925b50f2e400934886a72cec57b838f15f10d163a395f485ab0b54b2e834f0fca279a19cc6e72eb50a8e34a869d14f907a6401857d019207a2121c577124507ee39a87250bd9077e07e810114c9074609a963a82170c4c0c792aa80c317f424c8797104e0fd2017cb8f0aea31ea00dc9a103a2280c4ee81d1005e032c12183a90b9e07ec15189a301ce0e2450581b70036225c45d88cd2dfe0f2c3e887d306de0aac19a84848037173c50581b701960ea415180290036035c4d1806105420b2406583890bd617642f385e10d7a042c51888091d6a286c32c89b68217203408580c9268e286a085c84b10c6268c07380cb07120efc0f281df021633f42b481ff0b76062411c89bc854708bc11189e4848700bc51c41fb8196280c5258a0c805f268412182c303f6074403080cb005e280c1d182a3145255544d180e70bd617642f3824d0bc228d451886b325ca270c54d42a39346039c0658389077e16743b78a3513ba282c359822303720ce490e82a3248e20a44e686f68547032c1c4825110ba0a8a19cc0cb0712094445d88b310c60a8e4c081e324f20504151402f8052006c06b878d00c217642f38569111627bc238802f0979090e3c680cb140e090c19c83b10c3e27ba19cca070486032c1c485eb0bb2179c2f08a0d269628c2121c6cd03f6122c03084c301960e24aaa8a0d13ba28a41178803079e101c2ba876f119a231c9ab88c312be4c348fd824285471c4c19641fb8f1a0184b3f8a1b054607ec503979b0196176401485e700362064915865b0806454c4ce848685470b0c4d18a35271227720fdca0d01960e241418a2c83a307ec0e886590ecd0a0e2bb934a84c339b475083051d09090e45f91a923fd07ee51a8a070196268c35989d9067226840e880290036035c1a28465074a151c505835313460944121824d05060a8c504899913ba08c416681b71ec63a147ee81fb007e17fc13087752969151e128903f14120b34505446585e6032c1d9836713b21194504434593b20ce40e888050ffe0a8c51c80cb074a282a151c2f3019609441b383b3141228b416682a3207e3d8c18d8f0883f7268c07380cb07120efc1b788b7117622e445e88a9112a1bdc2a381fb0fbe0d122a3c61d1291147e3be95c88a3b1ffc344944087bf20eca31433984a2093451d833906ae282219cc9bd03a20ce431987668673268c150833905920f7c1b381d105e61474509851f0a8b09f43b3451f8a3e0a8c0d5451f8bd617642f385e114622ab4299923d1449147617983b301950f7e1ef84659346268407381d101960efc15082c9146a282c4c983d50d660e942ce89dd1472088c0dc87ff0ede4f2c51284638e9e1d921efc251049a282494b89bc86a70944127900b1eba0c1480c423f837227c20e8c1d105e6196440980610d7a032c37587bf143d07463978353047e07444ec85e70196549c014801b01ae0f7a205c8050db10f7e03089a3005a008c014801b2dee282451a89a1145a28e440280e7276226f41ef84c1097a141c23881ab145201d42b68a9a87bf15a42828a9b00ea06aa1a9c1d113461cbc50d8a2d146a268451c86b304622a5211fc1d10e5e0ce432e89a305420934295827f0ed21d3c03a823e8687039c54d434186063c8a11fc5eb0bb2179c2f08a39146227044de877713b907460aa88150bce032ca9385b50e26032c1c4802d004600a42f3801b0a0a1f042c885850a0259fc24381d113562a344f489c715222a1c11181490ffe20920e8c2511cea3a5c17b830f1e1a3c442488e5a82d708148e34061934605ac1a0806113420744088c23101ce20142cd86b3120623e444c884d1266258493382ab02260444b8685b128821b6402d8035093e198c2f784450d1e254c4ad91b510fa20dc4208c47170e020ca3181b72f6907460b58061134228841a08231134620142cd86b325d255440e89379047e4b5c96c85450a8e0d4a11fc9a30816118c23283df01ce090c11f92bd1536554caa38933006a01742f78615123a1a3c90189530ee65c7c26f8550847f268c20582310ade15142a38343271a08fc8ce89392bd10d0e1ef82311346039c402859b0d66032c1c483bf06865e84af485df0bde24cc01a805d248e22cc4a094e506e20aaa1a1c405100a166c4d186b3077e0944126851f0db246f44b489610e7e1474a4f924702ca0d0c155451f8bde185421c91c1129a2552205c4650462039c40286b324ce4cec44b92471276212c4b085b12fa2044ca2086d9006a17bc9be4353880a268c35983bf04a20934a6086d7270225a439f851d293e05941a1c34306a614bc52e423f8462268c07388050b361acc1df938d270621149c2851f248e250415583430c7d07464d0816b00c2288497483411346))) (q (q (ReplayFast.packedGroup 6 0x27061048a4e8827082420949bd8412569a4dbc2092fb126ae10497f493430824b2f499f84125eda4cec2092ef1266610496668e0f082438346ff84121bfa4c9c2091f5d260610493ec928708248f24923841255ba45dc20926e5215e1048a62909b082452d47fb84124dd23fac20924dd18ae104862a8fd7082452947618412473a098c20902611d0e10491c28e3b08243fd421d8412087238ac80d0cb21cc42f287ef0e9a29fc3e3414b801e052a2d4ca7d0ec9169e104824d0f561ed434a862b0bd916565db85948b4b17cc1f9442981665622108c3eb274d08266e785a504123764108843f0851082610485a91f3236ea2d2c211086610a6108871d155634e2108c2090852374c3f587f5042236842d297150ec116966d082111bc637746e785f70b4a26046e445a5842236846f186f10852374c10494d91b76145c2818d1d02522134272456ba40200fca38421192863682104c4291ba60844104871519b908261088ced0852374c1f5820919e2169c27c85a4841334e40238211041233b42b5871d0852374c27b8ce9282e237442b944b12451c56280821119da22ec67845a7842233c42b58ce90de2169a2b5c2110fd61fd467687430ed1084610487151b9e065c1088de3041234e42b5942c8e2b373c2148dd309ee082469c80390e3a084438a850115561c746d389931a2620d4429944a93275f24be59502904f21cc41194e68e8710c43a145a799a2337402385a68b4b3344389882711763374023850f09ba169437985a6917733442ff84291ba6140c27a8ccf19d21bc4094884d09ca145c66f96c729ed2136378871d120a25b438d48278fd61fd421887610e87209c4268cde8d1706e4bf6421b992214d459f4217896255b2108c431088a10ec6ec88271b75082610d82170fd6082410887f519ae1a2c2188d8508761da44138d788d17082410b874319ae34b410d82110d1654dc6c2468b80721c743458d77117620d4429898129c6360a4c0c42909ea374a45dc039117652fc6a2468b8e3a10a46e986012522360c27b94a91b1a1a2c6ae47438e863432345c5fd0d15169e38e8cdd245a33c22d2c5a70b4a33546f68ce892b700e4a0b92511175255624e96b2928710a4a9e49238a0a333a468c441296522ee01c8dc4852f0ae414b471d8e3a35fa45cc43b0c391e8600a93c48f272ae41aa8aba8e3b1c743f587f50ec91dce025809f2a211c7638e94f70852374c27b82170b4e08242d4871503521dcc952827b0f42348468f8d15199e145c0cb87928f431c74a7b87150ee609ec2148dd30412085c0d484f70b4e0c3c69e8d3b2a123344a9b85170f2710ec32e8b4c8ee734241878d268e3b1d0c45d87f5042e09741a887430852374c3b984f705e634f469d8d0703260be4694870505da00842808d3129ee1e4c38e8d328ee71dcc6a083131a0d1dce18783111a491d0e3fa87150fd61d9238ec4330fbe5cec29f4715885214146e941d1863e0742345c307255d173e2218aaa885310a4a7b4151824e0be40a845a384ba09fa244d1b9120a35a2017c02f0af615b45c644838f1a1c52214c4830916085c2d387f50b52168c21883f7117225542148943254a3e643c9835100aa1a2c24484ff0b9e1d0c3b980472afa234c44d87a119d2335438e8cd2917b0cd416b47a1a91e248a3b9cdad19ba065c01c80828e8720bc41c889b11ba55f4a818d631b4e1c7619a82f705ad12264a185a30b523e644aa88b909060fdc21884890b9f120c2458d3d1a625424a8b8cd08913250c3c985690906168c1fb850909121c742e785e308521fd410b85a70b524a941a8868b00aa1e847cc8955117210c43b987431b5a538466e468b8ad2169c2d288bc8853255445c84830b460fdc218848b0ad2169c2d284290a16048c01094a90f26366468a8d6505f21a2c6de47938b4e16a43c9468b8326011434588d092ab10144a1c4830b460fdc13e8452917b37b485685089173168c218848307ee35dc241848b2d6634b23c9c625085d187628b87df294a513a2d1cd7f0fea085c13c83510fd618744a185a30f261d9439b88bc8f271fd4a1287928b47250c30e87f5042e09e41a888270fd6168c2d28d330eca1cdc45c90ad1aca0bdca128c6a929b09f40d648b98fea085c1a887eb0eca1cdc27f85071171250e30e89430326065c13e8cce928734e410487f5042e06a4a1287eb0eca1cdc59788bb861e347230ec2170b4608242d288bb0352250c13e861d15f5250e3fa9424917709e43fa821706a21fac69e88bb0ec922f621984ff0a0e42b445e8d309247086c10b82090422361445d8d3c92071cdc3b248bb8a0e42b445d48b9a15a22e469984331a6122e63fa821706a2120c24588bd1b3222e46b248bd8b4e10cc6a38d631b4e0cd417b8517189d22ee241848b1b5a35b445cc60105ee4d0230ec21b042e0824108861c912b012c0b1486b996e187c5a8484d8876339237ec3690df912262d385a50b52007c01094bb0911209e2d385a92ee920962f9951a8fc7192c2f647df8a2e483a3d0c48307ee15a42d285a90c4a496c00f97048f27168c2d289852a7e15bc2b68ba48e87120c24585fd07da23644b8879319aa1d0c6a147938e821e34bc247738ad2144c241848b1a9e35046db8cf10c021d0ea6994292682041c0c382f32b491d062ff83052d911cd601c8dee8e4b) (ReplayFast.packedGroup 6 0x1c823adc75b14e10dde38683768f0b089c90a44778f0a11da4f8c81113e10fd640783f489db12acba6444d889a595a0bec17d09d93a6e162801a9d2f025c048809d003600c237ac6970d220b1400d85ec8c57097431545cd84461bd226fc5cd09bd3a5635996d084930924b8f4137808604da747d24922dd3a06bf390b6817702dc05d89429cfb31fca1b4e7baaee4462486c32d121a0cc273cc1b727d539d618b83011ee5228e61e88a305ad39ce1a795d31311159e2b384f50ac939968a78ed70922446a59ccf7d2966424a1a5c34b06a209443aa4a7baba629ea598ce6516620d5459c4e6586b20d6c6284b3598960d541ad8b349cc300743b24e378276087265cd09308664282651c027038a54620abc1570351327e5a28537193d2d5629b8cb88d531aa4296456b892e15aa5a5cb4b0a6614e45aa4b4b99462d2a570cae10e3933d65f18e3717a52fde5fb8cf49bef37dcb158c0e91030e544404e5d94fa5bb272dc04f01bd395e19683a705e1380e53e8cd10f561c721bbc37705d5369e30186a69a03380c5844c29a7ae2c466808b1118522c52624c38d1891295e4f6872f2dda1fbc3a68a571b4d38de1cd8b6c9c5f1df438e4c29962214dc6144e2babb630223e5c7f10f95380e58c839b15e537ee60d839b16e937de1cc839717052c4668085330a722c426a2ce3521d610ec86c4d019616305c29a8c14937326e41da462b9a9218aa0e9c1d31b3930762528d0094a72c3460e85351841261635d8d448e4b26145298724847b08f4090456195021582060c20b018226221c0c385038229fc1c04df5876a0ec46f8c2db265129de53b969e9bcb007c2174de3808a395a6eed2c71ced376630594729ba70f0c10e4dcf8e5e5c2a6e4c039285535fe3f687f90dd529e66bf8a78821700dc0854dc59f563efc21d8e109b830bcc1d54dbd894e55b2651c535194536ee90c8503097936d66da8ea29b6f18342014db5892e431a6d8cca5194e2e742bd8ca52696323a6d6c35315fd369e40687c69b471c341944c7f98fe2b1e56383111ea136864cc91f09b3319cc4434d158426221a689cd151a253646257850c9b1b02ecad64d8b86e60bac2f1954e9b0b180c3b14d838c061a8a6bfc04f03551e0e1c387831a3935e637f87070a1d35de33a94ff2a6229f43dd87649adb013cadb4d69891a45726b2c7f30fd21d926b1c7830f0e2a226b0c4412125357e8579033215242e485993a9114653f26aec7bf0c121d8e4db86a08c5f18bc3b1875104e9353e09c8a7e9a9b1e24ae24d478bce17643504d458d722a14a4c4d4388ea221a6a0c5d11325279e40b89e69a7b08242164d3b8c56264a69cc7550e3934ce3f78377069d07ee0fd87629a63206c94a4d2d8ea21792694c80b1301349e6e1963a9a4b2aac75b4d218ce21e0c2f64ae1a6f61d5c2f64adf95c22adc1ac8ade9a3f324c03e8b4485cf0b9c1c38d1d8f0e17b268ace5d1be2064c6fd4d139cba37d2686ce2d216a10f485047558eb21d542f64d0995021592683c2a113461b1c3618d05950a57c233dc67b0e3933fe280876699ef4ae45204cf192e2362a676c1fb065933a61fb86a48437086c6494cb38f661eec38e4cb19966065c6584ce5ad4a58e266fce2720fe11048424cdda0fe10fc8424cd399a63aa266bccd721a210e48624cd7886610fc86e4cd58d4e1de42f64cd3a1da4384796815321d1334653e8762999f26dc4d586a6997b32f485d4ccb99221fbc2f24cc7983e1a8265ec197031e3d4a659ce03032638da658c18f1e6132be7138f1d2109313e62790c8994309746a4821d1312264a648c731191b202c3e34c878fde1f943b14c7f958e3bc263dc30f28b131be30b8fec98d71cac19846398c2a18e2543ca8721e5313e876848d21c1309686c8e35086e432260fca7d0fd518e62f98638976f591c5334b9b9b261d9c3048a7c971f04d40184b8d823a045c10e4b6383721dbc9e04b6180c657ca5a8d4b905d62d360bd84be967729443e242e38e6e548a14ac2e3052a00c2597c3b52b9e0cb257cca810ac52bde18783131fa1298e5319478958f0c3c1898fc6958b522c1294ac38f3a1e6c8be4abb8a0e42e255cc03f1ac2033e01f80ce95635cec29d4aaf923614ea556c03f2b3a5baa553c7f70fda1d92551c74f03012a4e54285a8952319848f340bd817a02e44a14a8fa17242cc3cb90b6951b45c4182906c950f0c6c7964a7f91760bb2539c38f16e1239629b8cc690a30f0c472871c82a704a40ec803d091221440a9456b814e15aa531c6db1bd9297652e830f05ee3c4a52ecf23060640ca52dc303061e40da529c57b0ada2e82527c1c5038200c2525c7650e960bb251cc59728e928360d081a31419121e05e8486946b180cbeb4a31a126064c79b4a2da2865802079c0f3024128a61da8380944b3c2c5518eea94431cdc19842d585b60e8c16a4a1fa51619d425d447789d211da50dc4e90b16509a509c373240d28364cc9322941708e4bfb4a098c0257824f0c9e1056d281e1569734917b0bec45e406f80de01ac10e4a03913622aa4fcc48d305926f602589bc93e31dfc1d287c893df19746af49e9817608724f3c7510ec527963b8839527a5273660c8c110d12306a4e5c31b1555271e3a7876888571fcc316833d085527162fd82548413082455349c384122a3a19cc2090671)) (q (ReplayFast.packedGroup 6 0x42ae7c496b32139374e3f38dd29ee73dccbfd830d06223e3a745cfc122ee3b5c7459162a14f504c1784f73aff63dcc7be4d219a420e12851c2792bb5427e22a9091a93a09fa294d0910a5132feb348cbe883f107c29450999efe4da284bd24d254a0ada58fc6b10d662c7a10cc2190ff2221a84ac43d228131e60178c78a11f106c36284d2a0f7221c26a86c508590dde1bb96651a7541d6550906994d2221a7d1cfa320cf00f40218e769f473bc401f8e62904341144104423aefa2a8c2118d42936304f44d8498f807e263a62cc0192bb127f662c89fd1f4e17c47d15063a19e55dc7c9505f9542136282ec3c305d14156864854b1f1d39ee73d8fbe9a8700c45508d42a0a33e3c0ee8e769e8f51f412a4e21886a3882664c5091e8e13ca3a9c75327a932fe65f8573199141160ed81dd1cc53d1eb40851299173d1c18a82fd1e250e4e6458392a07f1644289503789365aca644c81519a12eae102941c8a93152477a4ba5807601146fe4b93ace62e4c21f84451c752e4e88e84411c992e265c48bab17262e925d5c39d0722322217fc2ff1de12e5685692130a150e4e5d58393172940d679b94b31de1322e1ce8391191537be3cd8dee954303f45505031a88a1c62035c06b09b140ae8bd9121088639427e9c4d901fa320a2e5c7e90b951e2e36985fd25611c2e3d8870b0f1539d62ff947d04b50f6e1ed83e1222d263e30b898e9a9f29443e44c75a19252cc7c74c5993fa17fc2fa9134834f56a46a781a6914339d44504b8b98ea2e2c1ca8c589e67010473b4e759cea3f4c17e907a9ba71fbc3f987f715c1121e33984869b63374c1764a87950e3ccc7e383191de12e765ce8db09f2b0e8cbdf4f398cb209fa0e5cf39003e00840e549e994a21f1a05bc0b713d11fee3fd8f949bcb5cd49984adfabf630423c9c79315bd26a64d484be8da3300c5fc838f183519a623e8de48ccb1b44332866899035dd4216801f0202320c4434c4b9c62110484e4b3598962cd459f83571901409e3a88d92a047221c5aa81010859406e58c962d181d406603e82312566290280bcaf306b22dba714ce291569404e5868beb980a0d645f54c6f8c2a31ba784cb1518160d645f84e29a9ba2b426d1d61d1615327e6d1872a96870c5c84e46d1a1321b4471440c18426030205cc0b904392cde5558f7c86030c0418c8f08956708c41138ab29663424c99f8f7c8437086c64f85390a662d0a596cb3516622cb429c853306aa2cda72bce5706611a362fd868d04b53806718831b1c013d9e7b382fb1f4d402e8168f79060a4272395c32929860cc2275c72b09d6143a7fcc2132fa53a0623988869b5b5bccbba4b49a2de3b5424f916a967b3a04849435386a636b45a4838d16793fb6282864c9fbb38b47e5c1911e45175e1b285d704b53e7670a8f9c9c6f38dc1764f65a96641fa639cf6520652d2e6398b4a9f6f5a9cba94fb38a0e60c27d8c2f30769270612789c09f5f081c10a81ac9f5b0814962429385260ada7d4cca3076511ee23d859886a31d541a84f9dabb6109cab3862d06a13e5e3648f969f33123c8ad4f9782060ada7cad3690bd91c7e06e85050e3e47c2779cdbb097500ae33a881707ae3bcc015899e9f1b3f0424a8fb49f0319e433e87609aef093c6bb4f7f841a0ada7bac77f2b29082671b82f08397072c10440df8166037a557caaf11b11c7e05a84b68e331c7c2e187189ee70c5c8414743822e1d0a7b7c0b31ed70ac4b304f65a1720c147be4f6394d20cf27afc69509092bb62ba8aec9ebb141c22d4b2d8a6614e45964f538d664b6275dcf03162103de07b9602994f04ec1c24c73af763e441868fd096973e0484283172179131611d84c48abb15745a54c7194fe484c09a850c95cb31c46398a9b15c92d5653484d28abb10c45aa45598ab2157425c4c8f8bc63aea5cecca7191e0e6c5ce4f399e7210b231fc5170c7d3d1e82283031e593cce18b968c950f2a1c7c74f158bea185ca574e659cca3ccc78a4f4196fe06dc5fe4f3b9f6a125c7e24f39a4d2270a79ac7b50f5634e2799c49b2db90b9e20d84730bd907060e082e69e63122cb594e37827238da797cea70d493cae40a97aa9e4f3c9c7c2830320753c9630489b70f561a82790c5f526dd31a66368b270a6a31a278ed67b0e0a374e09d81391ba60baa717cf9b2f3239da0d7c1af0ecd19ee4088e2e8cef19dc33d4f159d6e12548864c65928e17d46324f119d86124489b4ecda23a3b348a84f0b9b66520c362833c94a7294c58849ed93da29847014b4b96963292783c72d0fd504f609a813c9e07205c2314ef3878a1d444db4eef8ba2532a765c0471d953bae2bc8ba49dd31f649ab4ee590163342771c087162137ee6fd8c029dc3202c3e44d39878a34e276fd0ed1dae075c7a54ecd89223b6250fc5db0ba6178c50f49b1ac1e26c25aacb4b16aa2d5a6f1c0411bc53b2e01f80431cbd3b1e39887cc9d8b1b6c1d84a5387ee294a760cf491daa075c8754ebf89b21fcc3f8871114d1380e4058e029d7717543504eb9ac1a12e2759ca6909b13aae30584a528e53a9e30487b5136e1a8a752cb6d17c60e545e848519026214214ac24f0529169e34e85a68e6b0c4439a4ea388765f2a2f5c5350bd53a561158e949a9f08546a74ce5858a33925dbc6dd176d29c62fd97868bbf15e42ef47218d92) (q (ReplayFast.packedGroup 6 0x2de45ba853900fa5414402880117022a765c1872f23a9119640286ab0fe62a545c196ed153a18cc5be86d925aa1192539c2c5170208b43558a730a722dd4b18872f013a19745c19351152a2dda8f1c09d0cba4d42539c22d030e20142d587f10d561fccaf492d912721a0c4b286d90c660b045b98f7511e60e241ad901716da332cb2e8a73170547861608b72907b08b440286ab13be276cb8692d9126624e449f924711f246744b286d90bde05bc5b586c916f2541448a9551271a01ec24b80a712f220f4068416f8bde08b42cd83bf01ce1bdc93398210226016c30b8663006a029403e863b129621f440e824927e205bc42751d58fe617a28e9c2c316e5473e3f487f32ba90fe623884b92786423c1fc8780a3972b042bb8801046216c449c89650a3a471e15c8b6aa38b1dbc40080892f7e2b041c482310f464b04a0f51c38ce65fe28e0c7231d654376ae9834d0e0a17b21bdc37b21b946ae331828aa35301049da936aa33726ac25c4de39d96378a52aca55262503c6b5180f0a33303c496e92f09cc3202c15186951cc145fe8bf8c0c9e8f17fc7a3517f81120b14bc58bf2a2f721dc4b8871b28861bc4835515fa06225f2626c35906b63132066c03f28c203328aec027262d1f2e3f487ca985f5144617515ba49645ba60fc603183d2a5e2c284e9152e16ec3f795eca2b302349384831807220c2035d49d00d609d2082c063020904fe106813ea2af10845a8514f8f2e1c6467991c08e8702243a151478a06182c11a5143810225444bc513b80a6444289cc60b294d444630384029c67124c8884c8d8196552c64382a31919382e35996d293fb27f47199139267e3d6402d8e0aa2735b0c7198c01267e382a719ce331f1544de2cc91358ae243b2883ce35088a43ba83ad6f529fe215a719cfeb241638ca7d7d6f50c16351ca7f87828c53101c61840e18c5203827bacb7f2d5a2dca47ecbd516062f6c29b88fc88ff0ff423f48a5914a3032607c5790ae52e2ea3f8c0e87270e4c5c54d418c2e09aa0abc17302ad34862fd93032dd510b64e1842c996b5b347cd4c978cc65f8264ac7310d3a08d2528c24d00e600c24add0c921de38d4a858fee90af032c690464b8c060b1415d8649176e331a229cc952d5a32d21e1ccb72d5a325a17ac3210f0508d60658a511dc1035606a8ba282bb17f44e740d5ad5a2e6204cc821150e2db2044d6490132046c04c82350786032c53c80b5035605740af81ad01aa05cc7d78fad0112215c938923b1a820b14160895b0862116c22986550c9610bc83a973909861fc4b35838527b22fdc17a495b858202640d5815d0786032c11a81ad01aa3ebc7d6808910ae48ec6a08a9f12b64e3c7ba8dfa92b708d491d83c30112350454f82bb030e441c13c8fef21923e3c4ad8e34a20f06ac0af827f04ea1774ad482f5a1923e3c17a8aaa99eb37dc67a44e78efe139a71bcb75072e300a54fcb9328a222d23cfc72f153d035606980d50f3d0f0e04c811b0582441c0af83ab07860ed404c8235022e02249388857137238dc3849424a25f394470883051c4544ae01d94d69ad312646b450778976454c5eb4a5d91e62dca4d9ca5d1365026604c9076a24f0b041da4485890a5092889ca850a11439e6d282b71f2e59ba6dacdb521cd3c963f787e51e4923f65ec8bdb179e23f45dd50f58f3e29940d44d41813235026d9cdb32b221d5c93b4d41a226026c83b8051046a06b40bb82150416444c16082bb21ea1e7c069956d239a350413f50f5849e094406586e9137141de11a969f035930be6d2827e8ae730bc2b98c20a05340a487a907723023f348bf86630df9353e35294c91a9d429e35284c31a1e429a891c60b1a1d44561da83ab0b2e1dfcb8551138a0e441e04c81aa991730cc88342ff99163db417f8f8ea21f1cdc1da506f8d6647ba09fc213027e2a82780cb7f186e0e545fe4e699eaa12747344e599e02127472c505d8cba116a824ce771dba0c6c7314a7fa0ba29fa289c5970a250be652e8ef105f23db267bd09d060a40b25dcc58b08f12ea67a591731f82475483745df803a29f44ce45958c5609d2060c751018115c62ef859517522ee42b88bb4821b04340f991c4817702ec532464794fa1da43238a92997f3e4c82482f7210d30ee3728b9a971f17d49b6863a96870c245a141fb93b207ea35bc7990d6d2d466e9959a8bbf177c65f41c1805a070238ac0cb0e29107e3ab841e8e1719c4385467b902a271a149c3c10cf503ee07d82928e430e9461d410382061c823ebc251171d0cfe19f801a86e31f5c1b843078e0a2d42131c30704c5328629c8cf683f71d440fd4b638aea2d8a4bbc24d19411ade2fb86b68b1f163c4bb46fd85fa1bf2541c6091505295e0658a568d5b1ab4357886ea2170c4483f5107986e30bc2ba8b7e883b10746a150d1a1a22a1a20ec41d20bd441688d933f1f8144062e59638a1ff350c2174ac5807e2b12872d0c9267e3e3a871d5a104265012870cbe316da15ec5ef50df802e545286ecf6b0e393b7e3398aa8994f0bb465382ea9043208476f4b378cea4ab21a7cb3721250306060834e84672dcc5bf8b8104662b022b9c57316fd436e33a928526b1435e0c981971c0d4346ad4918c956708b455950c785da0bac09d927ca17b09b41644487ac822f4a05cc4870172320a85dc26d2bb5) (ReplayFast.packedGroup 6 0x2bcc0448ac1046257a449988b31272467449f88cf02de2dbc1de9247100a166c07497bf0712062c8dd83a516da2dc49ee8b7d05261cfc3a78b7b02e20ae45b586b324ce039c4a0836d1051062e07a8af301122b0411895e9126622cc49c919d127e233c0b78b6f077a24dc4898b83037e1cfc3a78b7b068a4cac26e840503e22dc43b8818a83e303d4579808923962ddc47c8ac103e21dbc5be933108ba11c49748b7883e320142cd80e912821acc3588b6b28022de20dfcb8301ea2bcc40b83c101122b0411895e9126622cc49c919d127e233c0b78b6f126e244c074871d0eda062c90d8b7d18664714389982e831703d457980891706472c5bb88172f7e08dc1de891d100a166c5b883b3149a2dec3a3932b1282101435986b116d62de43e7845d08e22df461997fc82df201407a8af301122b0411880e902ee4a843a882cb2fd205bc11b97bf102e0e244c0876d1a662dc41d9836f063e07cc9e4416f81ea2bcc0448ac116e65bfc5b980f515e602245608b8319ea269c6f88b7081eb06fc5bf822d03e22e0c400821117020e0456081fb01ea57a40b7893f057209b44678b732dfe269c1c4818b19e903d60fd80f516ea19740df8b7f03e214d4bf2809b16f62dcc39b93b919ea30cc9a541fb837e2dfc07a8b7503e2061c4ee838b16e6405c4cb88f303f6090a1c5c0f516ea19740df8b7f102e271c5bd8535057205be0df8b7f045a08445c08381158257a449c8965233a24cc923893f03e22e0c40089df13b62dac359816f2f41090e5b980f516ea19740f88b83037e2dfc5bb82432a9233d21c0c211170207c45c181bf16fe08b41c08b77152a1acc15d8b6a870303d48f18b7483f714d42b48c3316f613a423b83f7083e444a07ac0f503f62db207ac0f5037e2dfc0f88b831002290449f88cf280e47820fdc1bf16fe07c45c1880104222e04520893f119e0e045b981fb07cd0e0616080f483f706fc5bf81f1170614e40c389dd16e63dd480b8389071e1d445b897b32cba1e1c13987e51ac607ea07ac1bf16fe07c45c18801148224fc4678939233a14e41168187158201f409582b901ea2dcc7ba9017134e0e2467a826d03175ecc5b840f590020f2c0c580f4842308445bd81bf058a2b045bf81f117062004116865716ea290403e8939233a0a9616282a5158108460df8b7f0a6a08441618a5c842308445b6835b23a508460df8b7f0a6a07c45c18801045a16cc49f88cf04210a9615e812a8423204c1628ac103e22e0c0df8b7f045a061c1618b730422405a0fcc93903ee4b9a0f8c1bf16fe07c429a853916f62dd432e82a483e3274c0f88b73037e18cc5bf82c105862b045c097a1238d07c60df8b7f11e6061c07489dd202e0d6c1c08d28831707dc0f881f903150e065b687790ef62a2469641bfa4b22dcc1c581bf0e262054115838116d61cdc39795eb16da2e0c67a8b77287e231c465895f12ca14745c097250ad2161418e8b7c871706fc1ad873716d9084640180e9130227741e789a707122dc4bd98d630f0e09cc0fd41bf87022dac0df8b7b02da026c5ba85371af62b0411480e700fa044c423885911d2244c0cc81410ece067c319873f088e0844291438187a2197440a82b9037e2dec28d809b1e5649ec3a5874d0e6e2dbc5b9822b078e27745b682e3150a1cbc5c1838126420a445b8438196da2dbc0748ca707020e2c5b843d185760ae45b983c7030e03a44ee83d106b6405c5b6826d0ea22054b128a3b0e3a438c16d867d053a2a24acc827e87a306fc5bd8b750a6e0aec56082b916e605b49f78859119226bc15e8b80837f06fc5ba874f0a3506fe0df8d7b158106fe0df8b810e9e20540c380e900fa507492c85b52c8a08141038b730ad2137438e83d10eda155c5bc8b7d110e11742a68921124a4674467893107ce2dac85d901687a34b4c3a4840527ae405a0dfc9dd01d20b14560874f102a507492c85b52c8a081c5b9856909ba1c743b6855716fa0f445b8870b037e1bac2a88413124a2e0c46789a687a32144a96416b8832489c0b584d88257465c5b540e988ca2dfc0aa8d652d4e18843198af301d22e042328b7f0fd21aac4ee8713150a1cdc39786c116da2e0c5bc87ff02561b6496d888b12d62b045b988cf06b60f42095c5850b222df40958b7681d311945bf961716ea1aac16286bd0d7e2b045bc8b6b01d20554579807d0452485c42288f907b213345bd8405010e080ca0e4465ac2e2dd44ee85ab08ca2bcc0448ac1046214a42b4883d17021af435c86bf0d762de45b58985170620040d88d0516f64f8c32049858d761ae43fc87f10fe6007419c970a907b1fcca1285ab08ca2bcc29486ab01122b041188b83152a2ddc619961716ea2774b538d650c661884b5d8a850a6611dc5bd45298b561194579808915821aac2948b8125ca18ccb534529953a16ac2328af301122b0435e8b7901d21afc5b582312c2e2dd435588012d0a06c420289d716f511965bf8985170229cc56084650d821b143f489dd23ca20f45bd853915162dd43288a6c88cb4754232865d1a0d11961168b8123aa29cc56091e516f611945bb87f316d6479c95e9425186611dc2748528a3cf201435589df13b624cc49c893f248e46744b286d902df05bca2051d594e647524c2cb7f13ba0b1435e898523a9479629a883ca39f10648e751d59582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f467294690cea093c15d9735067a192ca7f823b149a2894646423b8cea36340de8a2505764d6414c8d97047506f652681bd05361a74893429b9aee06f615d8675057e0a6c00f835115525bd40de43518cea0a6c01382bf149a093c86d82ed0bba398215fca4d049e0afc34e8a770cea093c15d829b26b2436c00f8027147e0d4215fca250cea08ee554876682430afc11d93fd0241293651286751b061d9a51fd18f0bda09cc1764a258c121cbca7f49e98c1619047b1491f8c163072328c8130c8d18b639986510ecd17862b484bd0ae1109601c80431c0d086609586c509a61894318827e82571b1444380fd042608142698425067a423c2f0812b009a00c493a80a0825704ac362888701fa134c316833d0432176c2e8891f27ea1a8c8cd86a0923f04ac36284d30c4a17842ed8b9a884310847e185f31f3510862fa8601223904ae362888701fa084c10284d3084a0cf4847812b08425a1a095c6c509a610944438205042603f4095842183521784532412ba11e1744362833d09a61094443820501fa27a4a3991530c6218942ed82130bc20d4403a80e3084218b410c85dd27ce3164a0e96ed123e15a4095954905da26cc572491f8ba251cc312927b041a159448f49e98bc212ec0268a590141277e92c82c893bb182435049dba4f65a9c34049d78092046cba541eb865a07aca3c482d886e35c4416897e934f125c05396eb1522198424b82330aea34824c7c19723bd20c60cb88308c570bdc839457d8c5615f42bb8ba28c573bac65b406b8c5601aa4c2c6910dca0b1400d86971cb9168e2d18d488ae703a42b98c0f24690f061d583b3078232ca4b3ce9903b23c8a4a6d04501d101b66d28f9700da439a498caab20fd1bf60dc8bfa878b15ec576424b8496531a0e9c1d3154d083e13e816f29d1074e39b85071a6a367430082070fda14142dd82150fee13fc2968dcb03a651ac1e290ad0782083c065865d0c922a1432f86fd12622cb410d4931842a081c4a641d39b96352412e827f0a0e074c283893112a3122c08d80dc926334d4b598d9c841f51ac10783c113711bf66a88d731ab61bf46c049259afe53a23bac4450b8e170c31d439f8ffe201c1cf42d18eea0b449db47f98ff21fa43f986dd1b0923ce8568a4a8d970ab413f42b185621b2a474c13302c50e06408883e838f07240e383808b9f45cc7258fc10b9e446a465ce31060a3872454c65d2d352226952845890a3321c4b34847866a5e8a41fc23b07ad20f641080e8904f5a9c70146418ce619023eec221044a2c223e7c2f31ade2a1a3e5c03f18c91f1627a90b28edb0c9c28383288a3b1474a1a4749949e49f207dc5ed14c203ea39fc81711111c56516959117251c2e64084819fa61202375c67119a91afe102821303511aee0138017051e278235cca3f1b491abe0eb80e88cfb1e6c38c46598bfe00e4a6a465780d2112c05046418c16129435146358bea560c21e88268b6717d421e805d1061155e3a8954a8aa31d0cad2454d95962ad41ab8acc8a5327d425a87c3273d148e3e1851d895e1a9228dc1d901d111964a894be888f12bc6ec441f894e4732209c0a5234620fc4ab8c4701a20e54bc343d9858a45fa1e8c0492b9a47c405789432b310c0651283012cda3ca21e5cf9923010e5e40686ea8717032c40586490ca627a21c0c03104e20bc21b6c6b32d750d1e3f398288567016c41842a5856609fa141c7c505061dec149c77915110a0e64387c484871fcc3fc85cb1d4e1f2a119c03f291a561a108c39701d107de2be8579186d05ae8e7816a837f09746a4824d1e0d062e35f96388257204c66786ea81eb09f40d540e983162e041088b7301d203d45798089158206fc095863324862dacacf8b6f06aa2db413e964a825706fc0c58b8104222dcc40380f515e60224560822f01d255243b38b6d0e5e0d5467a8b6f2dfe567c466884b025506fe07a8af301122b04074821116e6062c5c0880725e603940fb822f2d6a23344258931021e04ac4658965119222a4acf8b6f037e18cc36a87a50fba1abc1a3826910fa09f443896eb1c1106fe07a8af301122b04074821116e6062c5c0880725e6039411796b5119a212c498810f2a921d9c39782e319ea389c844809f04ee2dd47f28f770c6a263a0c5c0f515e60224560821116e608bc0df8b7f1012062c119919d11960f3c1c4865914ad08ce07482a4831708445b981bf16fe202407a8af301122b0411780e91706062cb7f934b05062334a078b771096485c0898b7901c64aea0c5c21101ea062c5794211842249645bf421181ea2bcc0448ac104625efc11b80e913ba296416182b917022dac09588050d662114425924712d21bdc93386d904ba0a0431997c30ece49ecaa4872f0e463ea20dfc0f52c162bca074c0f515e601d40d580e904222dfa074c075037e2dec074865d1eba026a074cb750a6603a2108c0f502aa2bca0fdc507013507c62828994837f03d4579817900ea0224560964b16da1d3cabf923d284a4fcc5bf8b731bee30cc976416f84f23ce2074c0f515e616ac0748b8102de0b0c7ba818b8712266c67a416f81d22e042d582c316e63dd447983890e2a5fa45b6835516dd03a607a8af301122b0411895e9127e233c49c919d126622cc40286cd0b5605bc5b780e916e608ccb7f83550712266c5b640e981ea) (ReplayFast.packedGroup 6 0x16742cd849511e25cca511c1ef1bc233f45118d9f14572dac3204a239456375c69b8041198621dc5114cc38b3e166c48d8dcd087e14ea5b7c04128ca237443d8a231a6d28ae33997850ce61e3446b8dd109521b946c148d78b3a166ca32849b11ad23d62ce859b1bb2122c25797331ba223c6478890b12565d1c2c08dc703b213f468d47e1892228acb99457f99fa374424d8d9e8a534814a4243f5887e2abc36943198bfe27620fec81508c507be6f081ef0fc223d40fe809b063212b491494ef0a52167c2cd8d9f07ea375c69b80470236338c22192cb195613a46e343198a5236fc18c8d9e8a53026ca37431983de355cbac88f11256242c4b88de10fc223d43c697471b8e15fc6e8852909f2365468d83190e3115fe2ce859b091a15fa47ac6a5091612b42598d571b7e2dbc6cf41fd8fc207bc2ce859b03fa23d4661878d01ba27d42458d571ba236fcbac97290afd330e352848b1aae36fc5b7d7592372234c574ca091a6d23d6b938d9e8fc30b14b938d371b3e1b946eb81ef1aae378402387e11b7e5d6447a887b1447288c6be47e1858a07f625680dc83df4ff407b80c30d061f842d0859d03de07f43ea8cfb16de12b426b8ce515d2493c6614cfb857a4ff2672d71901ee27d436d4ce18b42167c02e8437082132762479736848f0cd417b8246993735a4719912c87970f2c8944c998b3632742cf8c990b3a326c54bc815152d179615185e499ab1a94631954a999f56ac5f047418f2e1d02663cf79093a3e1a3aad5b51f4d0ce63aa83388173265405c8e64996f3ffc0414cb38e961d92653c4dd10c929e60248a788fb7027c3ed4c83872239e2181c30324d910562fd930304ad0dbe0db836e831b06340c7841495cb05247964883932a39948e18c8311061a92075c0eb15c904860758120841303ac104482781d6209a05ec0eb01790f4607583d0816f03ac05b437b81d60dea3a1c0eb0e85307e0758c1e86ef03ac1bb442d81d610b205dc0eb017502e607580b8839703ac0e54c7181d631c2015c0eb0055270607589c0992b03ac7c0476381d61d8a646c0eb1e4919de0758676990303ac6ae4c6381d63cba62dc0eb19652b860758ae0989b03ac6bc4c4981d634f2619c0eb1a7530760758cc680df03ac0374c0f81d6333a5c6c0eb171926f607589bc8b4f03ac2d349c381d6270a19cc0eb067126de07589b6935703ac4d549a181d626824cfc0eb133d266607589988e0f03ac38346ff81d61bfa4c9c0eb1325250e0758942924703ac49148bb81d622ea426c0eb10991fd607587f48fd703ac3f5476181d61d82098c0eb02611c76075871c843b03ac10e4bfb888a57025cdc0eb04ea264c08e80ee971741fc8428f7711a2389a5c1cc130c9e2f0a5c0c2f7061e3c6478684351e1d19e617b830f1e3117a6114934c8997431c94c42e5af864a8417284cb29f22e0c13d81aa85cb0b94265c4cb2f7e17a2172d2a105ca132cbe1808900361ccc5c18627170217b433c936904f649c25c1c4cb2f7e5f0c3a880891b2642f25c0c0eb0c4e34743b04b7f852a4da2265cb7f102e132cbe14b7f8ea250946fa45e98ea25f0c04485e921792df60748b7b98922e2a39dd0d72a1d1ca6394873b0bd92de66268c6296ef1da43298a9296eb39f4a3389b296e71d3c9f94b7185ce41a2197c31500860cba5b7c0f701b92db607586030ebe1d7432489b7003a1d8a596d49d23ba4a9217ac2f507612776282911a924b316ca36429b85362772416c5fd10591fde1ad8c028fdb38dc5ea465b80a654422d1d0cd21ee25547c84215811a0254527420782ea21dc4b8830f0f2e1c62075d45501d61fb43fb820709f61d92103c21504fa081c32d8925034a168c3f687f71b9616ec2968b108e6b1e5c39a492581d61fb43fb94568cb703ac3f687f70a021d922d1c65d0b46196c6a4825d124a046c13f45a38cb62cb4a7685a2965b196c07582c52e4d196e5968075248a196ca744b6b930a247a32dcb2d00ea196c2d14b2d81d61fb43fb8ce1089e1da2300c08d012a00c2075c0eb0c01074e2f993ae81d7074c6978d9d01d635240208dcb15e750bc21f93ac95db08ac705460183a63752075c0eb19f5083e300804704ae21e446d899083a709f40e99245041d074e06180eb83a603aa572c9230ed117862dd85e0959b2a8426a4ac1ab1a0532553c5f7229d075e75b81d721912a7621e805d22852a468da889b0de6340a545c3dd0c2a52b2212c4251de200dc7084a778e9e2c42539c6b3055529b664a8ec694d748641984a5d8c2a18ec790894b000256c231dc615087218ea526c5f71499243e2fd9493121d295e19094b8949b27644be4a3f866609d2512d1d9121e21ec4be49d990ee25c418d8d548e930224162940a8533276414c40fb81961d22014c02901f50f8630196ae84970f8412549a78bf6269a158c679056128363de809a93fb17cc8c949ed813a3c2a4c6c1d31419195e026865682df09f40b747fb87d6378a07bc2c501ed15460e98550805719c401547e38c4a320232aca6920450f1e1e389ec8c97032c3fd435183a6368215fc6251b590a6e3048f3485331d44535423b83e63ad20dec6550fc504864918e6081ef28942a2867501ee29342458a25020e06f4179823b0532174430586030d3a116c5c981211bf627f468582ad131a007cc0282748533)) (q (ReplayFast.packedGroup 6 0x375c06f813700ce01142cf859b087e4c441fa40df832635f2033c0671b72367c09b80df02d610c4225849282d7037c0b585011ba218342d0946f083e123c6ed8dbf235a536a09bcd1b086a04dc0f781971af904de09b81f483df04dc0f7844103eb375c13e8ce283df34dc0e8c59f0b364c44a2941379a6e10fc2cf859b155e514a033c13700ce037c6e384ff1a3504de0e881ef026e07d46f4413783a207bc2d0859f0b3610cc0fa8d89032604da0e8c1d11b3d07be0f7840f091607446cf8dcd1bb617e4219849507da234c46f841704f6352a207c48b03a205ac2d0859d0b3e12b46cf8dcd1b7e10cc20885c10b7e119c8d9840e882316842ce859f11c61f84208800908d107be06f84ab09621c0c6ed86e503de1efc27080cb14cd07bebcb8eef03dd13863d5876083df299c30281ef0bd912c60338dc6895709f424ac49503a2019c6cf8dcd1b8e338c2fc8ce111be234c4bf945f0932346c27c8dd0892b074424a8dab0876336a24ac437086633aa247c48f01bd074606f848f00cf373424a8d9f01be183425584e1120e238420b890911de10140b58d1b1a9607441268ce300ce12c4253841f28ea10c4a428dd68963037c0b585011ba2014430684dd0b4236fc2b0975929b612c46ab8ddb2e265c94a7f44e1892a10d2255c4952e5a10d468d44958b4216742cf8dcd086612ac27184e1000a1252255c5a10b3e241c48588e111b2103c20885bf2a51125600585c329a21042237c6090f6a1a544e185ec82d7037c2378d1b0a0a05aa241c06927cd05ae2378d1b02d60fac06f859d0b3e166c2bf84831b2a13fc69b8dc71412234c48284e3187a048c6b390ad14ae5c1c8ee94271989120e6e8816b07d615fc67e859d0b360774241446f81be11bc6e384f719fa05ac1f5859d0b3615fc6e881d90907120c2c0446f99fa05ac02080df2e5a242c46c89911bb6182423787bd15d212446df97d70dca375c1fa8dcc88df05acb96890912520fac67e859d0b3615fcb978dd082d733f406f8d9f0a0e05ac2458d1b01be16742cd850109f63744b988dc682d705ac6cf846f1b9a037c306843128e6338c2228dd688df367c67e846f01be140425580df0a0e346c6e88ddb03b2127c2ce859b0b02037c24a89268957129433986e52ff111be6cf8cfd01be141c68d8dbf0a0211bc6e8447faa4e179c5b6416b886a33f406f859d0b36367c68d84ab1ba207640b58ba32ee62e820b5ccfd1ba2076406f85a10b3a11fc0b59773175905ae67e8dd103b2037c2ce859f02d65dcc5d8447f83b2037c30685a10b3a167c2cd8baf13e62ed45d9841908fd12c62d0859d0b3e166c66085311989124e2498ce28957140406f4495920a5cb42474493ae7e123e27d8dc6886b037c2838d9e826f04dc29e85bf2ed2245a1fac43f0b4907d621a8529256d07be338876083a3167c2cd8191087641342d0859f2e4104de2d0859f0b3610cc29e89171236237c46c852281bf0fd40f78cfd1bc204dc6cf8051096207446e39747121223bc06f8d572eb255e46df41d187ea04dc27a8d9e826f0fd42b48de1026e376c2fb81ef19fa16740fa87d50b3634dc02381d11b8e123c8fb88d311ba46e443d8c9d23f236fc2558555174e32ec6ef92591931123e0e88dc709f2346c4e5848f19c611046e641d1808e1674ba3974329d6122c512890f1b7e346c1828317016a4c8c6b38d9501120742247c48b091e5d3c6df43f59bc204dc6ed8dd107ea367c24c9745090724ac46c8ae887eb374409b8ddb1bc207bc67e853b1a3612543cb859d0be217442e9860707f6375c69b831b0c86124c5128dbf1b8e48c42748dcd07ea120c6dc948319c5190e3cb9745125a25cc38c44958916129c24a45f1a39a17c46eb8643089637341fa8db88c87338c6eb8797090637322f8c4310b42167c2cd9475089237346718db903225d0229dc1ef19fa01446e881371bb6378427e8dc72ab2122c24992e31b7d1256baa8dbe8907167c2cd84450a76246c48c894f12de46ba0f7cde1026e376c24a8dd11a6e120c6e381ef125e24ac496887b12b225cc900897b1da21d041798d951aae284c6b344959bc204dc6ed8d37092a367c02085f7093a47dc46e887b0906371c4be84f91a35125624184f51b8d120e2418d9f092a37442818d1b149a34da24ac49f2ab1120e020849d2e85105e2d0859f082d11be05385a10b3a1254b9585f087eb167c2cd843911d907be24f9744826f37840f7813708de367c2fe843119fa010451e92cb1b7e371c33983f50952374446b878d16de375c3018aa90ff23a6c32186e30e0e17b21fac5fd086228f46df867300824b2c6e384831bae0fd46e644839b06369c321880d0dea1b74383446f826e0fdc6e681ef19fa182c09b8de111e236fc05384310b4216742cf859b0a76245c48c91b912de5d642378d570b8217242418d1091e3182c3398641123e0b14372880d00363342476cab129091f862d0859f11da46e447088d30a4754a42084137826e288c0f785231bc10fd62cf859b07e917c62ce859b092a5cba291ccfd1b7e367c2fe87e0826f288c0f78de10b3a17c447a8cfd1b7e375c4788dd109ea371c3728d37026e148c6ca48f599fa23d42578dbf11e2374247ac60b2432346a2f8ca2303de37842f88cfd1b7e23d467188f11ba2140c27a8d1b1b8e34dc4ec974891e3) (ReplayFast.packedGroup 6 0x9dc98c43ef82ee565a1ecc2370dba1afc78e4381830a0f620eac0c901d106160c2832b0b2e1f0c06587b90f621ef4301892304fa05bc2fe92291a1e130c23182bf0caa0754b738a8709960ce459a84871a890ce615c88fc83ab1ee42cb87bd0f6205bc231922912461f0c06584c30c06067432a827d13ea140c0ea8adf182237747b98d2486571f0c06587b106561a5c34883388657165c3dc87b10f7a155c2fe89808603009c35d82ee833b06143e18381141a1ef43dc84630f6235944c082bb033906163de87670cba1ee43d889230c6606143de85690d06165c2c9858d060213e48588d6508c61b943f1870b09a642bc850851719562e7c65683ef19510c062c685970b5a1ee43d88923030a1f0c3de8d6508c6143c626870b09e637b46e1832b06025a5463345ad8f721ec44918603030a1f0c3de8a39095e451c535859303562a1c858846318d106161ec87b90f62248c30184310f861ef42cb85930b5a37648a384030356005400c90b12fd2118ca2881851dc516b62c685970f721ef48588d6508c610c43f18cb887b31ef43b3419d811203a43ee83d9135615a434185931e1229dc2d68f091b461b547a98bc1177a2c040ce8bc691c3192453648d98d4a1d44631855691af1474c0548cb90925c32428c72f10a123264658e089133011c5d24045808a010cad7486797762f7c56597a117c10db65648ad906da2b6a427cb5f0a662d9a40cce4b212a45ca374c9850d4518aea3985d1290516f618f95a88a3b0c4431541eb84fe0aec0f5418bae261ba4b92859103161ba42de851d012219744278451040a1b7c40c97250136379c69f801b0c12583460797632fc5213e37497250cba33fa374c65d2e0e213c3748766909f164435247f98d4a5bd46478eb883170f8432e845908b6062c4c2865d08b20f8422d818b2e4a12bc2de82050dbe206460782bd123e5d8c2d2c1eb04fd062e92c851d059216940c593471fad169628e92590592169467486e9901e1ef42da45a58a3a190426b801b0cba20546449751190e270c33a90968a3b1974162809d26c6147422d4527840a085e164827908c107ae952852716590756bba913b1169037e04d80de821705bc16440df9b7a037c0858d650679042e06f8dbd00a2006c6b2868c81bf359413e81d528de181c8e68dbd042e192408580df0b4a60bc160881725121a0454940df80a20bcc19680df2c3260bc34080b3053207aa2d2d46f042e042c14186490c0e473450b886704fa36f417984fd02be0c7c55183b106ce213c6af410b8c9205bc30391cd142e219c1c4827d28de36f410b863305e609444d1801b0ff21ba416084fd15fa121455183b106ce357c2d2821b01e2275206fc42501be17dc44c897510f65ae47088f7d1de2042c7de48998bee1c6438d87970de2458a06fce4f236e42dc7a791670bfe037a433c649042e51bc13e81d50c0e47342458a1713360cc427e8aa3109e3df485b86b72105213e58885a48d1b134c44382bf02fa2a820ead46f1b7a085c8aa917d22ee3f1c0ea84fd22d209f472880390bf60bcc12d949510e21e7448290f329fa0c7c83941d59f8e51bc8be85fb1b7a4554330821722ee181c8e6848b01860bcc7a8833100860e2412d868d292a42e443888790ffe46e442a81d504fa39420eac5fb031e51640a7800f03aa2d8caf2482990fa226c67393f0893f210442a81d9093e2b02406ce631e6e12747a742338bf608ca2c4d45910f2002c2c447df88761f7a233c89908cd1fe612880cb00360cb416091148fef323435087b50e391fd61b9954f1b16178c17793e9003205ec5c691c883a31d7433b81d08fdf010401d80471be51f863f08ac71c011f8670495691bf91f6e15e86408fab361c58747b786aa2c123d6d1750f3245da3a9c80b25261d923a0c7ad0f6e1c7239ac72f01350e5e0b78985072d1c1e6b1927a87cb027c32e87db24e208ae93d8c32833b14dc0b6822b06b21d1c1f388c910b2244c1f2819c8deb18ccbd041e184020782371c08900362d443128752815f012c2a8811b23e2573405789428dbb08dc9d0468f80860c6c4be94a310ee171c67846438fd21fcc481440b8b5a102a2fec7e90fe626dc6c145f9986a5ab460645f18a121c1c66445c397aa17063fb8b0a885b1fbc3a7842c8b7f37e421d8ec28b4b45bc7df916b1c92458439a91708b433f3c2a5912c8b3f17fc6e4459d802e007c05e80a08483250c12089bc8b370644181458189323f022bfc0392d790f1634783c515de15bc5784119ab320124b4395cd02321fd2138c04f04e2060c8f689990fad1586ae596868aab0bdca3d89c48a7b17f48fb453b81664fd2298c7c10f7e1ebc6e740958592278404a827e8a53259c8594523a33e5c320c6c2a113462982033c067031913a6033926489c7019c9c044b180ce46f2255c0672f691256033943c8927019c43341ff80ce07fa247c067105111a6033884e88cf019c4a4443580ce2502141c80b050510ce03293e6882f1a543128c1e882342fc7c1830520710fd63398da707ea1d9a207ce9729050fd6304976c87db11dc6e943cb95b2022458a427b99360f2a0fac2c5003630ec34980dc83df1b943b341d18c0a1bfc2f6416b98362b7403e8b18826f1894551977481bf0c3c0c7953480cf373469b80df19c604dc03384410322074206fc13704fa))) (q (q (ReplayFast.packedGroup 6 0x82c0e48c312fa224e48ce815f034a01d410a811301c608723f7c2e5162d1f8e1ce823a8fb3075461146c18d822f5a0efcc7303be56f23e9ca7d0ed11f0e40b86468f731bdc9d982a88477200411d93fa8cd3176c33446e195ea15ec599466f96963efc8758e4922d645c48b085a3807237ba2ced3df2631154e4c9915904e913262d18eac88bf117c0dc859d2f5a154c3e9892111fe13222cec7d10fb2588cbe842a390160a8a095c391025508fe1ce823e8467125c119447f8dca11fa075c74d01d5005e00b859c888f1fec223462b889618aa2bfc0470afd0ac637082b0834f22ec0d341c7858a27a2086c251038d0326064810c805719bc01547b18a3a33da328c62d0ca11c5621887148eef10c454f46478c5a191a396c2f321a102ee12780ba8e1717d42eb46e98dfe583236ed4831b4a3ce21c9cc6115c64bb4636426184c214741c98e7e8d8b2e04ab146c183aa2b2a354cee92da517f62cb8a5e8bc31df42c68aa48bbf2004b4945ad8b2212f220bc4fb215d08665348219082d0e5e2d686e5072e17662838766872f0e5c0c585ad0dce182c4c286a7136e10c437286cd2f22178413b85d90e9e294a2ecd0b122da3d247df900300860c3c78a43978b5a1b9c36f86e50c1651cc2018015057a0e5c13f86a71a7e09d433889808b5b182c34191230b5a1a9426185d90bfa51cc90c8403239a5c4c41e80190f7e0e240d582931cfa2ca41d48e5713d642f4a9c85de8bfb07ec35285fd0f7e026a2f0d7910bc117f62ec85ad0d75176630596350d4a1ef43e185031356026ca3991cd2e2603a47608a8714ee592c5eb45ad8b5a176404485e185262c322ecc5070bb1177e5ac8b531682239c5ab45d98c16026c90c45ad813a37622cec027016627822b0c5ff0bf645f228fcf23062a422a28cc30f06123cb2189c31306223be2268c5f315e5132e7fb968f2205113607397a12e1a18cc226893288fb039c11788072dfe03c44628633089b491c28c827e88671acc422884b248e25a453986d904ba26b220dc5050e662654a3b8e6487270bec73542a38e5a177a14fc7510ca61faa120c8150ca61d842d441df8a3a31ca09bc137008e00fc75b41379e663e6a099c449026d00ce09991a5026600cc7084133806600e401f8df8823f1fbc14f8e0d006a39c208ac1151d7a00fc7d04115808e291a07cc80b05461c72050c1a1086500ce050809d00363e8c019865d01225524316809b24f6274c282872309fe141cb838af908a2106c542847d1d2e1f5c09980f9102e0b0c15c811507660f4cbe6915d2e6a178428f411587ae0e0c1028b71110615c41c980bc81f3141c282824105c633d42688c4f097215c405eccbf20c502867d18033014209f407c95490112047c4de40a1803602f408081df014102f600d844d00d2028408a80bb017a1ccc265444d803613643f987e90d821b145bb41158ece006c6b2888709b2167403497eb089a045493b80a08a3f3f0401f8ed689ab33d41da808e88eb202c151851e888f3b2c738803d1dd910b630a81d28823235c20840db816a12b4b6d80db085a0b144c2801b1a7e55c2216c4ad0ce61a8c2ec94c901b65b6c05a9570885719cc37486a6883f1c7493d89c10ec90fee3a88a7a86db1c8c53487608363107c0d8880105e6061c1ab836d05821534aeb8939233a17a415c80e717790db60d882c103620b0c1fd82b9045a14e42d5836d0c665f921fdc53907f506c629c81b107f701f43bb80e883632004116853905e61e34218841f06ae0d6c5f38ad107f61d44af48933248e10b4602842b2d7618cc15d8bc10362301c22380e9076a33d40a4857b2d863cb428190ec888f03e4aad809304ee5e9c53d847520f506c66c381b104ba38aa215c6b3085510b63448f5308570aec5e0441f8a7242c21fdcc0d058a2b420dfc80b1b4a10b40df97108507165c141431d8e620e2c66541f790065d7c18e412b836e4f6a047c08f04fa1d9c28097070a0e3cb439784fb24f6013406590eb210643b40c9812b089601a46d98af915f504ae13e87670a0e3cb486c90ef21d610e42fe408f8256023c796844b089e10c42fe408f8256112c065804d011e417c283844f2be1023e065804d0256112c1fd850709fa023c22385030f9a5d941fb844f02b604d475f90eb040a03a42db8a5303ee348c87e88a1199d023e0478159017a2b32095c5450dba0134065850709f61834a19841f16c2135409594830ac21fcc21588870b5a02822b0d2770d52034c2b046dd8dba183430387668dbb1514283804d08061b74251883c8e07023405e46dd809a100c22384bd0dab14042a244cb8b5a29d4443907b2c7a29a2223c27d0ece132c2238eab28de141c27d8f2d2106334c1878f8e8d775c9c41e44cb813a0fdc22780dd01d21d9c28084ca8d23185479044d596aa13543818705027d17f68778f8f21b2420c18780432bc5179e67c897c8b97005c53c45ad83be1afa2c9c19318f513ce044898c800f065c19a8361115622c444d8837000e5f22270c5ff0622511c32c44d38622578a20bc8871ff21952149d50f0e763f720c2c65d05264a0c10289e31022006c0c28b6d0c06006c6a785cb082e1362149c60313c6204400d82b9030a2edc2708d4f0f921a5414940f38bce17643514023802a008c010965901e5132e2838820817b02f45324487a43e) (ReplayFast.packedGroup 6 0x1cdc3a8819f186a15e40c1401d821e051456d87d901922c5c00e8c2b08be037429a8ed4828b043c61180e91af630d42bc82c1030504ae09597131872051439b8be11af603a40648b170292043c6118adb03d2303444585051e4505160648b17003a30ac04d8c190a6e42c2095c1e31869043e0d281451872043c5ff83a509cd043e0a28c39034a043c0cd8be0821f03a40a28c39034a055c61a812b10b2043c39a8c18825703a41c880c9162e05240b687d1028a30e40ab8c35067e218445b96b702560dbc6188bf305961cbc23a834d04f2155a0b6c145187203a40d2801d1856032458b8157186a14d419f81b517c2079c2b78c310b1e30640878859126e2902087c0c9162e052400e8c2b0a6a08b40b6810f0331079e11685af2482320a0dac145187206940cdd38b0752165c3cf818510a1051607481a5003a30ac0648b1702ae30d429a848b10021e142bd8933126a22cc91f895f028a320c1ca877128422794440935b23f61bcc38d8cf323e9051600e8c2b01922c5c29a8785126e244c400881717fe05145f083a305aa20fc5f98adb077a0d1426e82b9003a30ac0648b170a6a05b45e580e723b630c46f28dae828b2ffc00e8c2b01922c5c29a8785126a48fc4999247126e21642bd8817045a05b451b8a33029208fc1ce81b103364fac0cc81e71862051460c835703e606d401a878917e6260416082b90cba1aacaf88adb17960aa438987b90cc61ea20f1c0c9162e007461581c98a6a42c20d2c157186a3034404801d1856032458b853502da03a442d8be1030615ec61c85152d4217e20c1cc0d003a30ac0648b170a6a4a340d2899682af4d1c61c92592e0e03a44528c0d0b0e30c440180c9162e08841e788c712be23344618863037215d443f886503c61c4c26e81410c89043e03e87fa8193043c60680c90b7230e4074808915b6606432687d90b0a18a2087d2590193043c11b80c917c20b9440b8f950c861cdc0ab899f0d6903260878183011206ac03a80c91272467456d8c350462044c07382b91795032610e810f0306205c172808915b630d411881c90192308c2ef8c390e5e39f2064cc350b2e03220e4cadb186a08c40e4872f26ba30e2166cb711d6508760c1810f102e0b9461a856903921cbc10e8c3883930bcc6b28c712abd043e1668c350392303497888cd1096060c0448adb05ca06ac5f9807506aa265c791851b021d0b365f08183035607de13e954883930724606821117c20e244cd41c987125efa0c1c15f01d22f840c181c907120e744f18c388393060c11b815f17c203a40a08c35003a30ac0fb82cd07da30e41ff81c9102e08dc15c83e487ff022456d87e3184615ec118833f0f0a24d491f8a592d6e03646188bff0f122ee21f6c0e9046e022456d833f25060e945ff81b71d6a308c3e18f5f28490b360af8be102b230d43fe880105ca23cc61c872f03bd07de0c1815f17c2056461a801d1856306429981f70ffa200417297bf11e630e45f990b1074a1cbc28e8bff059a3dc20fbcc35003a30ac60c8533011203a40a08adb28361a2c49a8c31247e07dc2b4858b0fb2079a0fbcc35028203a43458c31030608dc19f83ed187207dc27f92a714b10fb661a801d18563064299857b22d507de0448adb003a30ac60c8533283624dc48980e9067e1df440889f1144e2ffc0db8eb518461ce434a81f709ba13bc1a285ed17e61d6424341f78a12129468c418382be30d40a08be1181a084407492f1119a218cb5b8c31003a30ac19f818303ee15e461185f90a66163c60c41f7986a4d2c6064183986a30345f0821125e2233449d80c981d24d7c61c401d83062c5c00e80c901d24f8c27e850302b2057c283927723ba0bb45f087e7250e30d40fb841081935c6c06441f7803a060c58b833f0af215bc6118c3107fe0fb4b0240c983062c5c0648a0b186900760c18b1701122b6c00e8c3501d2088c2dc8a97187230c40dc857508ee30344528803080e07dc2e687d90e26050481f4477803a117e92c8c34803b1d3c0748183162e022456d80c908ee165c3ec80dd18461634618801d046205e4297840508be309c9de8c191d6e3b54220843f1bf209f476c447781d200740c18b17019211dc61881b90b5a1d3c93b84dd0eae144c0a086e30d3a1f341c496b710ba48fc48e88c72c224bc45ff83a518191b8e0c18b170e9e03240448adb0f4e1b8cb7647a7867e176c34a8b3b0f9a1ff440883890b9a30323abc72f019116b600e8183162e022456d80dd0fb23b5a23bc1830f4e2c5a00ec183162e032419f80e90af215bc6118c312c0a11dcadf87570039032661c80c9043b15ec07440c981923034452934a8193060c58b823701d230e4400808915b605e48f9923b0282057c03a80c917c25efc611839d07661a2c50d8c30830703a4110971b1872087460688a503062fcc1ac88fb186a211498988cd1186101c2ba8da9261a030c4cb868308ba125c61a85ad1845060eb8d8c3901d208746069313119a230c0c18b731041211654b8c30904347746538c30843b49643f7821c8ff70b0456d47ef8e9e1cdc40b8764843b30d4b8d8c3917c206c460c82158e9e205cb0a41c98a6a1fba0d2cc0d04222f84b5088a50712303407481c90402082c0d28b1706b25ffc5f941c9981a4bac5f9835913362c5a0d2cc0d1012022456d8231067e)) (q (ReplayFast.packedGroup 6 0x98c79b803f0bf6096c43a89571da213e488d4263828216247cd85fb0cc600fc052831b24be163c2d082a112fa21dc457897104c60d7c38c42639f3625f443d887910e20c6c0a087130596098c1968a0484c73e6c18d889b024e550419986f3048a004c436826300aa183c13a8ff686bf0d9c8298a5528f20ccc1af90928b433e6c4be887712e20c6c6aa91168b1f3e6c18d897d10f221540a0858d829e162651891188b0f029499795748b0b12d40ce939e8af31abc79b4577a9f2414a2b6d103223a28b43484067832a019a2aed3e322ae29a4740413f827e41a22abc5031e450a5e14b83b0890f306c5fc8881182d0d3622090b083470cc419683a328f102de4058486812b1c8c044801b016e0d34bdf872f19ea13fc0ac8505034616dc39981810a5a155c13b80948aaf30ec3499761226914b633a8c3b29fd02debdf872f19ea056428281a30b6e13fc28382e5215a0684044801b030249ec05b8089003614b464587030abd14b67ea902921f63e4c8678cbf29110cfe19f852c898b38d47088e510d6e393a19fc1810aae0ca4262816f067d131640b83d7040204d426292890e7e60bc6b2852f870a267a19fc1810aae0ca409a8575102e0f5c1018201098a251429797bf067e178c00e85770ada0bc49b4867f052219748a98bc508c6157450e8ad51842286446545778bc612ec50f867726d21d44095433f8302032c54485d5067d15d6262818500565e122abd7bf102e118c4a282c10aae0ae4319816f0cba2c444334557a31a205c1eb82030aae15b49ec4557902e0f5c10182012f7e437c2ab856d84f212fa2abc1352b5229fc3868f6b070914be13e8181102e2514bdf865d0a5a13f4a2b850314ee19ba296c18106622a1c13e97bf0a4f0a4c581451b8b7a1afc6d84515998e39b2249c6890aee488a20fc72522090db63be977084f72cf405a96e483c716d42db87e72ce106060b7818083a30bdc78b418186da1414b83864903c6006c3af875d16ee19dc1b686050cba106c13e823f03a2141427f85070e460604588827b083e16847cf8f611c263f347dc8fc90076577c47589f8830313fc00d81810a5a29a468a441f84f6152c88c41e383a209f432481e309260b0413c823f0eba1d7c39b83b501962ddc33b857519ea0a4c28387430a2a36d45bc8b8a883719243ae875f049e32545bb436d83c60c1e13e829283c71d740e886330a4e078c16082bb003a50946808b0923322c020f1c01b0c921d743af81e30cee2dda0f1c527003614bc2ab87370af20db43c682790cba08fc0e8860503c60c1c20d436d83a218cc1b692e52a8e1acc595841f16350db63c686e083c708c411f81d10c0a18cc6b1876106da1aac0f1851b152a15a42b68b0d0db62d6c25e80c313a115e6293852f0aae1cdc3c6827904fa197411f81d10c0a2af455b85790a66106c55f90a302fa59ea2bcce49200645bc7df8687139d155e39b801b0c921d743af8b770a4e0744559852f003616ac13c865d047e1d743af86050c6619dca128b3308360c1c6b1876106da078c28d85690db62bea20dc9b30a0e1544779841b161914be0e88b16883f19243ae875f02061b2420f452783a2149c58a92592e0e1f0488745278a5e155c08389450af23254293941c8af3032c324875d0ebe2dda2abc557128a192413c875d03a2181439b858521ba15e22c2c7370aae251413c81d10aea15e66bd87928aeb325425f8a3b04164da4183455783a22c5c4a280cb0c921d740e886051612155c3b087eb0e0e0d4c84145578c661aac3d2821f283914be0e88b148a372c7c9a944938eba5092158c43b2141074607a81d1047e141c044871e83a318140e8865d0c4a09f40d5875d0ebe022400d8a850e4613fc33b97d50caa5dd20e8c0f503a2141c13e823f04f222d47fb8e831eb6255480241d184fa3eb4044801b0c0a470413e81ab04ba5f0c856875d0ebe19742838f391fda22d493880890036181411f864903a21d8415887830a36124c25d451ba84a141c28d841b1739146ebdf832507650746324823f0ebe141c30287f103a23bcc8a98c108a2b2a1433b8fb287071e1c1c14513897a140425d44f3ad663df2022c0451dd913a627f832689cf464472744dd9c76063c79b44938cee2a12243cd650eca60bc07c929288fb1cc43bf83a708fa324223fc6532fe107e61188a4103f2328223ec3810f9111dead9818c88eb21ac427861f11c9117e88e8ff718ba38ea203cef11cc63d347298f0483a7185c0e943ffa2e62064a73914087db3ebc1d843e5845e201c92743bd873a2b921c8c77b0ef22a24643438b90160e2cc15436f9de23d0c7a685b31c0d0d56a41927118910d3653396a6868b205c3e9433f902e16a205bc0b70c010b5616a8e211c490b5621b844320c908fe23f875f0eba26dc06586490c0a2a4a116c335105246c2110c613294508762fd81910b125ae20f5c4f32c7507a618a908283c71b0c6b286c71509071e466847d10964f1a0dac74b0e21044e089919d092506962e985e30ce62d520cdd7230952462a0ccc6b1100a24520c1cb2f066105b65e78b0306b22f4a0abc1b70ee213a20a4cc59112905166588cae82571cac17540f38cba5aac454809b0cba0b1426180f318c6071c04e81eb08b103262de81de803b04ac074810f1846032458b801d181a0d6c1ac8be117e6) (q (ReplayFast.packedGroup 6 0x13fc88b860921263e6c19990ad20a60ed417b833507aa3fdc38e80eb049a29f43749761221a150c0178c7c8157004486490931f36108479b81f120a60c840ba83332cf6048c0554175a12644747cd8f3702ea21dc457830f09f107c679b812721263e6c21080ab8b264462054ce1509ae1ae2033c127293500468498f9b0612004489080670f1a02a488e90312f4902a6033801121263e6c184807f8f1a44848498f9b04fa38ec818865880cf3e6c00891210bfe000c88f90930612019c75b807f0dca5e14352865f096a02a488d90530712424c7cd830922421e6c5f18331026a1b942ba95a316fa601480d407f9f36000c88f909306124474bd2887712e200440338eb7224201fc25a867d223501fe0f786a480cf3e6c00891210bfe000c84983091b3600fc052897b10e221e443b8873236a21044b888af104601fc74e9273050a17142e486670cd6019c88e87170c6e1ffc3cd84e30dae25a44b088f7248e128406894b707361bdc19d835c80cf3e6c008912112f621c48da807f24e6443474e865f00ce21e4420803f0006447c3c88a35015501fe1b380671f360044890897b10f2210443891b9014a00fc1c48003223e1a9400e848b01a253d4a5b8b7b223625142548f01221a606c35894aa80cf3e6c008912112f621cc411803f0bfe000c88f86cd0dca1b9c88e856d0c6e18f430784312e221b72008d0931f360c240c0911d08425e944388873236a208c0088eb700ce3a742e2807f0d9a18da03fc003223e3e6c0088eb700ce01fc849830903024474bd28871236a3a7432f866d221a04dc43c88410c121a7cbeb80ab891653d488d407f9f36424c1848181223a5e9443b88c10f1a1ef41d081dd2235019e008836706d2414ca7c8f370712075c074401180063e6c84983090302030c0088f9b1c7600e4849911d2f4a21cc4118879106e21c421082452232116c5c981970eea49fc50a8831010a175c356805707c90046001911f1f36424c1848181223a5e9443891b50236275c88694fb24e6414c1b394f91e6e03a44fa81db2235000e7cd866303e2092c0088e3b00ce432403f811b21260c24055912103024474bd28871236a0a2c939800301464434276911b0f3a105424595928157198c2fd80ab236a0a2c00180a304b621d44ab926109164c8a055c95312a24982054c6f3113e2a449b2407f83e23e6c2fd807e80cf07c47cd85fb00ce01fe75b81371ad5019e0088e3b04963e6c0579093063e0c9413190528023092c0f886631f3617ec6cd803909ba3adc849825710e221e48da88370516002405180a9015600448f880e9020e019c03f40119f3607c401c85fb2126095c43891b524e60ebc33182870d660a2c05480a30022002443b88c1113621f446f824b09ba3adc0278d9b06120e7c1239053026a0b4c19b85c704d63fdc32782ab14a2491c4929102866f3e6c01c85fb04ae21dc4b8887110fa013c122886f066e44740c0913122410cde6a086151fee294488142d3866642b41d5424786120a2c054800f00120a1c68182d3048e0cdc37d846705550eae7cd80390bf6095c43b89710756448226ecf9b007207c42fd8d6a875f3e6c01c824b03e2198c2fd825712ba21c424591b5188e0a2c75b80a326460c0e162801c849707c43318f9b0bf63cdc021824b21260c3c26e825b10e246d4145800f18f5092e7cd8f37008607c433185fb21260c3c12d8871236a311c1458eb7014656220f8cf9b0bf60d9c125830303e20ebc88b947906663e6c8908f3712fa21dc4579093062213e62c48360875f3e6c8908f3712fa21dc4b89507212507c618191211f36424c188824b06ce04d40f893d905e20c7c37690c90f323d1a0f8c24b026a07c475b804f060644847cd909306ce0ebca8086ed2a2205dc2ce86f904f244721d7d1211f36424c18889c510ee25c418f90c907571e6484991211f360c4438c435f832e0d82181d0931f36092c1b394f91e6e010c0c0911d061e05d443c885506060eac0ed911b09ee0d7c88b43ab84960d9ca7c8f37030244747cd817510f22154187858c86bf512c88c430386ce432419082cb8a620eca125cf9b20a6092c79b85890605092e0f88eb706d243247cd824b007238ec05783252126098e890827d0de60b2a125c36921920d9c7cd824b07620eac3c682f3064a44843798e74849707c475b836921923e6c2fd909305ee096c43b89710496510c890424ba1260f247cd83250aa2061c2eb41f186ce198c7cd803f014a092c890818121265bac438887710ea46d4457895705120a8427c826329f2414c17b81f107920d7a0f8c32501861a0c0f883af14e10d7e7cd835d0ada0ccc19a949d1fed098e7cd8367049644840c0911d21265bac43c884109f23cdc34180a504c61f043318871236a0a2415083b30642414c1af8333066a0b3c7fb949d1516440a1afd05321263e6c2aa835e89f3092c890836721920da482994f90af10d7e27b911684c73e6c01f80c3223626548f4424b8496414c1318f371f3600fc1b385fb21260c4412d887712e20d7c86487990e310d7e84981351f360c7c17793d90dda1c241af9319112a0f6e2708e3a86bf09e47cd909305971be488e424b814a3e6c01f86630bf6091418286f304b6497c438887b0542226c84982cb07b6445c436824b117a0b5c3078055147e3fda165cf9b060a) (ReplayFast.packedGroup 6 0x3e3c84190f321d21bc4270412f80060046008812d8a0e033e13c876680cf1e0457c403f8ae20fdc39240118006141c00840338bde3f12016c11b07a100463b3802d05e60c9418f80df04fa004480190b11c9245c48368fbf234e0cd4a4b812d09fa4582008c27d002200fc27e81330066019c0978f7d1eb63db47de8197019d04be2ff917b04b5019e7168e191c4638444238e46807f019c7168e191c4639047088df9066a00fcb4781cd2941019e8d380671efa3d6c7b68dc5000d019e2ff825b10f220dc0338fe71d463ff2033c5ff04b621dc457897110f220dc03381971d46354c83040678bfe510c819401184fa42e4728900720e6065c008822c805b014c27e802d0a06141c0ac827d00ce5f0c47980bf902e202c1da40678c9a061c94b80bf02c604bc71682b100cd04be0da8e191fc63ff4800843b025d06d60da8e47227a45a4835843b05f6001a0dac1b5019e388c830843b0a7e5cec3ef41b59ca241cc45c914482c7022400d8449026660bc6b291110d1a11cc0da8a88819f0cd417d88bd14060d8205fd003216245848b8916b20da0bec19a88a318a215bc5c240679fce42c485790330c3a4282016c0670aa200b203fc6491aca05f4211402d8a0613f4016827d0302014c04d8d652e0e2c440be97d308c62784b4f852a805b00b40c084fd0c0e026c324982f1b764a2c7738373036900b60c0816f0c0e196c6bb805311d2181c04d8d65305e44441c3816307820ecc0168f5f14f9019e27e8053200642c48b0818104fa45c47248fbf0cb221c444d88bd2a2241b2008c12d09fa45a2001c24f0156447c7cd80671d6e04dcb75887110f246e44208011221a12ec8a98661019e269c053846d082a041c88d85410f1a16644ef8f9b0156447c0338eb7002212ec8a996eb10e246e488688bf10f22104067887d049e0074001901d05420ab410382b91fee01d46028d7125a500460088003203a3b9c1b9905303e2424a008c0ab223e3e6c0338eb72dd621e4420887110fa093c00e807f08424474001901d2192004479b81d704664434b9a8a071dce0a847fb83672ac20cbc00486892f1d0046055911f1f36019c75b9093002202fc82981f1221a269c4ee41f18156447c7cd80671d6e5bac438887d00fe4474001901d2e6a281c1508ff70c2e099a05fc1f10156447c7cd80671d6e5bac438887d00fe000c80e94f906fa42b41918135066641dcb9a8a07017e0abc36582bb0996250c74b8482802302ac88f8f9b00ce3adcb75887712e200420f8cf9b03e23cdc187909283e33e6c849831105ee07c42bb9120840f01fc001824b2039019e001901d1f36019c179820721921fd482982f72125081e7cd83092125019e055911f00fe3e6c1358e3b0072019c143807f0ecd019e001901d04d63e6c03f911d1c760964438887d04a219fc05980ab223e446c25b8e5b1e6e019c89082072125019e001901d016609ac7cd807f223a38ec12c887110fa094433f8263015612dc72d8f370a6238ec12780ab223e01fc88e8f9b199e0c84849806720a5098e7cd80ab223e43241358e3b0072443413194df2235098e055911f221a1984864826b00fe098c145848b0d120a8c14b873d08b62e4c5ea4297a19202ac88f910d0cc20a2c13186891f3609ac03f911d1c76096443b8971052d0a8e7cd80ab223e09ac03f911d1c76096443b8971049e333c39b82978e324482145cf9b0156447c135807f223a38ec12c887512ae00e49309121050f141479b911917260872128c07f00064074a8f893d04a109ae00184292039098e001901d016656247cd8003203a01fc210911d1c76424c365945d03e20964439882324fe4462128c2a108bd093e0558003203a1b347cd82511c760af4b9a824f223e443433082c519de2572128c2c50d9a000c80e82bd2e6a14ec127c0ab223e44343308f9b1d6e454cbc6424b85420ab422f41f1800640747cd830905ee43241b99052815701fc001901d03e249ec05541f18fe63dac36f8f6f2be2318c05f860909721ef4b1c40ab80fe44747cd90930006407459b867501ee093c055852b27fa4c5cb9a871d026e007c4438a7d2fc618248818a2d09a64482055c003203a19d412780ab22421824151852c8157153c03fc003203a3e6c0c0912121260c440b780ab0c0601fca7f40aba23e3e6c8498003203a06048908311015602cc0f886f320a6271443b89710e321e343cc90c906e60a5a0f8c003203a02cc8498f9b03024484ac483da815705bc00e911f030244847cd909306223adc09b80ab0f321e543c790c9289206048908f9b21260c449008871237218cc001901d1b361bcc377905309620dcc3588ee7117e4432055d11f030244847cd909306223adc81892008023448488f90c90f323e6c18b87188007000c88f8011219202ac372824704fa07c2123c6230c42316cb7a41f18006447c8498f9b015606048908e3b0cb221dc4578879106e00e418885ff0c061b9414091191aca026c0cb8ea304f2175c1b091031fee0f2419a805b20a637241288107183a042c10b81032cc502ae055876682eb0bb453f8813191d02ae001911f21263e6c00890c90f7e02ac27f8325222e141439196a724f605d40f8905304a216f417287510aa2364c3fc41f185ee0ed416b83c9113a22b41ae41758006447c00890c90f7e0c9428297072236))))) (q (q (q (ReplayFast.packedGroup 6 0x12b42548471145a000c210813707e2235441182770e4a0ffa06dc6e70202030405c98010d7a120403581ef01b501ae05c9403058a006c0d286bd0d2e1df469c806a81b7030405c9801058a006c0d286a7123e182406d813715be0aba080c0b901820b1400d81a502021b9c34c82c500361f4a080c9850182045405c86bd09b2040407e8205041a0b1400d81a530021b340f781530d4e247c3048f39000604dc157804b109a1f5c9f281df05160d3cafd83f5013e0ca4161816c822b1af416281151e7107be05c9801123e28b20a9cfa3018202e4c0081530c120abc73e82c50d820fd4198415381720304162801b034a1a9a060c0b9058a006c14780c10dca07bc0fa8c3b0d2619cc15e8451072e141c28084fb04ee054c7c68e7682a70b1c85a8f4d1db245448b99165061e054a163cfa32af63c8215ec1f50dca0b1400d81ef0c1202e40608a4518761a4c339828f28e604dc0018c13182230547888ecd1bba102479042af9d323b0c76c8e7709a63b72145d33f05163f0a060c2c500361b9405c8a2d0c1610c414780c128e50a3e147816f01720ab689f8bfb1c8210e4726428f851e0ab40fd83eb00fe0a5a156c16f051e02e489c82a388b20a5e14981ab16150a3e37282c50036030416280dd017211540018f39058a1b3408f828f030e2b7c7618df91db211944fe428f857a0b0c12e828f05e60a8c05c86cd052e3df4716863521410a8e85a8297a04e2cd2147c2971db23f0c147933e852f02e4366828b052e35d443988230c790a5e73b828f89222e0a145d33f0c723eaa135caab00050456b9c9592817309ac14781fb0dca261469f80b9254a10bc034827e81730a3c0fd89851a7e0b1436f818b05161b9400d86e701720f8422d82c31a221bac48f9763041a192c2b38b7d226d02e605c86e524f502e6162801b0172174c61d40b9851e07ec135862b0dce261469f82c501ba1b7c0c5843105161b943668d110d4e19cc3349763041a081410982770c960f5c5be8e972cfa5f7c2b880b91fe2045486797dd21f50a3e162801b018209ac36e89851a7d0a2e37282c305c61d9a135c6e51489099e93d89c283f71a4c162801b0ca102660fd826728de026409f832d04d603dc0ce827d1b1e0b04c1789b91dc109ae133946f013204fc19680f5003660bc6b2880b01d6307c07c84630ce6376436082bf0356344c76a85bf164d099e09f832d01ea07ec22797910a4d07ee09f87668133026409f81ee813304fc19686a5095e12cc0fd9127013107ee35284af13ee182cb78813f065a12cc07a81fb11160264ae183890d06043c5f18bdd15962f7c074876f258507ee1da883c827f019409f8ce900ca03cc3de87bf0d7506a61ac9418827f01941fb82c3057a1b7c37386ff00ca1b94079801b0c1613ec1fe8985145604fc35389b70352552426a41a98b4a1162060c6931875019606081730e6e1efc03241738a0251bc41e40c18e5e182c4fb84fb02e6006c28087370e46086407a89f70c1653fc00d946f0d4a5bd441e840115460ed406083d3005e0ce20b9c1730eda5ba41608d4728de0fb41d88a6f1b1d05ce397850128de449c41e40f59366141c8c6801187d60042032c2c30769014e0fd8166805f00bcbc881fb005f00bc029804d035500be017816701e9009e044801b004e008487a402f805e09ac13381870ece141c5d4402f84d64a84133864d0112006caa489d30ece5a9c93d84fb0c1a141cbea8403035207840d5806502e6158c01f8d43078a26cc0178c790a8e314c4888c7684d709ac0b381fb04d50a1e2ff85e684d709ac38281a90e6e0fba135c5450355099e28186d5035505a604482c507025bd43528a432b21059e1f5807e8027059c0b4801284c706dc0ff42598886000a128cfc3085a3eaa127c0032dca13ca125d577000508ce0838f7d1d322ae4854422da01611044644015802a23a2103c28f06f507e601d83f283e3202c23e41cda0361a245f540d59bf62e744e680d50786114c2be92110d52324a0dac6490ecd067e0ce86a482c749540c08fd482bf3cac3a88181033d05660448da2826701f40fc412d83f601fa02fc07f03f6000a02ec6610c2a0f742f7886f00ba0f748dc881d09be017caf2407f825e000c002c507025a001403f848b22764864281860b036a023c13f407f800a141c281807f026605648768ea90f2e51bc8784159836a1e6ca378ed6826701fc28180050a0e030c7b981330f3613f474541338a0e04ca03fc503000a141c8799177036a51bc1cb8edd094a07748aa80a71ee62b147e340058a06141c029807f0c1651bc20184fd091612940ac90f322ee3b748b4915503ba150c2c18927125e122442180052f790566283876700fe014c3058403094a122c27e946f0a0e09f40ac815f1ee6058a0afc30d0e3225cc4ba892d10f6057c32c897b1bf1057e7de8fc11f6a4144163407f8a0e01fc099c08f09fa056203fc5070ece141c03f9177217245c43e6827d1ca2065c0998f7317c504ce28380df02be3b740ee8afe80ff01fc8b785f703ae3efa03fc0530a0e04b43e685d904fa13f4888848b098a032c7b98163039a1c644b6897511be21ec32c8fbd1f821f7c7d581331aca5c1c03f868d08ea262c0af90511721075e18b96e0839b401c80286b71eb506d656187ac82c738b47be90b9215e168c85941599c6a) (ReplayFast.packedGroup 6 0x2c04584825316061acc43c833110aa0e248f7814b019902ce187808901be2c0a053c181006501ce019818101463f1c0298c7f0126384402880330c660c0c0448107057609e47ad8be5106a25c442988af0e32053c1b2839b044a03c4580405d8126041c7038ef11dfe3d4402d859e80a3024c05180530e7500ce02980a301261cec15d808916020144049827f04ba0b04029803300ba1a0c18186b30126022458488072d3a22444b480e303da24ec11e8e0b162a2534931405d822a022402e8b09022a0c0c0498089020e03a435780b325f20f2c46296d9248e1f52019c2c500a20454019809304fe097416082bb00a60c0c044810708ba19043278b09161e495cb6c80e9043e2c5405380b31c0e3bc4203836f079a1d24318807301c210c40df40b38d5e07649a540a78d663d3c98f81db25ad014615d81372af2047402880c30066024c13f825d05825ac418180890d66029c46688c510c6491c6c382ab03da07cc5848b0f067a59e43f487f100e603a405981e50ad216ec6848b150ade2c4a059c3892d3203ec68040a7834a0b041818089161203a497c83890422340418e8b028067024c13f825d05820aec02980a30606022414080f7140e056435982a7112e491c4618901118a25840198051022e0474059951f28ba176c4bb820b03360de44d98327160500ce0498425022a05a402e86af006501760838ef11e9e2ab47a2403386061acc0198fc522f25a74187870a80670454044816d1f863ed479d8033161a12f42b480a70112041c4dd91d1025a317c99a805d107505b61818089020e0c3c2fd8dc91612002497c80cc82d3024c0838e071c22393c722830f0ad5056615d813781122c02096cc5f092e19849bf40a3812638b47be812d014604dc85a8445216104de0498e2d1efa04b4051834d026d046e04482f3023504de0498e2d1efa04b4051843104f23f9c02d8181020e01fc73e82931b9104b62fa85fb0bfe42d485b823f2171028e0968fe704f204b405190b4825b3df40498e2d020e544a08dc5511cf9028e7f382c1012638b4162801d020e3df4aee8039199a17d48c390a11e4221c443c91d70012015402b80590b8a184430991b51082236c15d949d0ea2028c80a82890556224c44b92471226240446284cd07ce301c60184191af6302460585350a49028e0498e2d020e03dc50390b7215256ec62f8003022a014449e945d0166071a04ec7512ab6027404990a30eed02765c9809384fa1d9c08d82c10126141c28080a2812704b430480750116046c049809d04fa0b1451697eb026e12e433984cf0fed04de096809d058a0674b1c8168825b01d4045811b0126027413e85450a2604b42608a2d2fd6133c3a080930a8a04b4160848b0e6e0b8c67a9054825b024c08d85450a260b04251850701470b8c41e40938126027413e80750116028c516409382360b1413e809d2fd633540518d7b0112041c15d8115012604dcb9a812d161a308429c9024825b000cbcf849d025904de08d82c504fa0274bf58cd50146058c13b82c1011227b48a982332bb6404a079c43f0005028ea39860d0ecd024e03a808b8112022c049809d0582028c0478dfb271e07c43f640a381260b0417185448127022c1f5809301e601fc71680890e762c2a049c08b012639340518e5100a6381c3478e108147022c15d80931c9a393c13f85071c2217bc7168e07061e54bc43b8873115e208c1498e490c760d8472083332939024e04582bb1c9e38b408381811ca238441888093022a5bac2b588751c8a255cb9a8e1b1da2392c281816f1c0d024e7168e110302394418880df0cba2f52045c2c10116024c0448e2d20ba368a049c09d02360c0c04482bb058205645f48b0b1786300c12786831d29022e09b816d03a6032c04e811b022a09f417980030606022415d82770126022c16082dd2f6600c42108bf90146300c0fd849d271e07d20fdc00321ca0e348d441d38006027408d8115008209f417982bb04ee0b040fd933f1eb6074c7e141fb87120c0c044849d03eb2c2c5e18aed180505b60b68e1083df0bcc99f8e10826f04dc82e80890582170c71641378582046c09b827d00060b1413b81ef1eb63f0c0e9848b11b238ba0f7c09d04ee02242e1811b022a09f485a87cb1fcd071e14a8e72834b03cca37419b86fa26820b7ce5109ea2934723416da966000a0a9c3212961048e0b78122806717d4019412d887e45ba091c06b1f6d04560918df9022a3b52091ced504fa3b6409182771d05048e00783eb026e134208ac00f088252cc73b400f9daa04b4731816d001e3b6c0968e63022a3b7473b897d209221dc4b883191da63adc38c879709ea3b5a007c12d1cc6045476e8e7712fa0c64769887910aa4124a9081271d1a1c3c091800f029e21dc457897110e246e42ff8eb720ce1a0c035860b1d32175c1b087190e36089440183330f1a0e6c2e482ed13ee390c4868ec908da122c85341159cee04b473181151cee04b4731830f1d31045608a8152825b04b475b4115822a3ada0a9c1531daa05b60c98e9882a751642fa81811db1045609484fb1da5040603586a481b708bc07381c7079d0306304806b0f7e54ccb7a82f48173088c1178b9880d71b9408080c101721af4c0086e701b607ec240806b123e5dba06dc101018202e4c0086cd01b6122c34d84a50336)) (q (ReplayFast.packedGroup 6 0x41cbdf81dd005509c6083827708c1074e13e8767005a01ac28385050555073e0e7970c835f09fc02fc06b0479003e080806b2992003c2e98603035d003e03586a30ce658d4a6480dd001e0b5408a87671016118c04d827d2df6109c45a81d2801f040413883eb05aa017c00782dd1cfa5b9c14042dd85aa0fac02f860b0a1a5094bf4842b0e9e298c04c42d580d61cbc35242d380d61a84b1c8d98859b1a740cd42c9813e487a049c8170125014e0d5805308ad022604490b2858f0efc0738468858b0c541879086808b22642bf804485072f7caa98bba8037006c14140c180360302033c01b00cd0b0e00d852c8583006c2ae41af803606ba15ec01b06890aee00d8600803f007c7dd40b7803602da157c01b07210aae00d87f88293007c0a442a780361ca214fc01f072503e600d80f88537006c14f42958036172a147c01b21fd090600d82408433006c10c428b803617f2144c01b0e0d0a1e00d85a88503007c3604217803e085a0c2c01f030909c600f97268217007c0854119803e04620b5c01f02d5028600f80a084c7006c237424f80361792126c01b19d9090e00d82cc837b006c0de41218036048211fc01b149d08f600f90bc8467006c4134225803e195a10fc01b1dc9084600d83f883fb007c2a641fb80363982082c01f020907d600f958a83e7006c32341f1803634220f6c01b0839079600d8af883bb007c62c41db8036374a0ecc01f2bf5074e00f8ade839b007ca9541c7803e0d420e2c01f156506fe00d82e6834b006c3c1419f803619520cec01f1c5103be00f80ee8337006c1e3419580362b820b7c01b183905b600f84ec82d3006c544416380362a0a0aec01b0f01056600d8a80829f006cb06414b803629f209bc01f2b9904c600f9598825b007c8f8411d803e4a2208dc01f2391045e00d898881af007c06b40dd803e0372083c01f059103ee00f8adc81ef007c56540f3803e2b62078c01f1569038600f8ad081bf007c56740d5803617b2069c01f1591033600f8ad28197007c57540c3803e2b5a059c01f15cd029e00f8ad48037007c00d40a386360a1a04ecf7906364272049c1810ed1022e1dd826280bb01740fe40899f820c3c7a54055a8221592020c09300361d2cbf58eb28003000427f808f012643bc020843119ae10fc66e80a105ee5fbc0444041811e010402a907f1fca514c46a8823128d0156304804b011e0bdc02a8047011613447ef408b8096032c856870529f204d4aed945311aa208c767860f18de103c2f68069038a2dfa02ac60900d617d406590cb1fd641048d090ad0e0a53e4282894b066621f431f8d41218a0154527907516fe323423782430535010604790d31fe6011c268400184ee0104877808f01e624c42fa94891fd64684b54894b000221f46a08333066a02268569040808343bc04780931f163d6421f861709a201044128cef1cdd020628396c280e7430c182903c80df0b5482c904f087a387a02ec1810cf5014640b874f289a48f2019c18104fd00c6222916e804714042228b48803f00cc0018023003e55dc0498051014638440cb8fbe803f007c08a80330006127401880a300a2024c72781971d1d00c60198003058a007c08a849b0916008c04986a5033a399491485ce8047028c0288023032e3efc05180510046065c1888031030245c2018c09304fe028c028835b057600cc02e969b0582300a011c093057600cc0518e1101160c44728818100ba09fa00fc0a3012600c4708801f05e60c3c3a18e06803f007c018809300de384200fc0330006024c0188e11008e022c00f85851c9e058c08e82bb0582014405183030112122c91b8689013a095c05a81cd10ee156c40589712dc6008c2ca804f04fe381c0c0830f0e323942018c0510146065c018406f8066092a018c01f00a200cc0018093058a0a4c7df8743009e0bccb71914d2aee5f6c245819e803f024c00f827f0302046c01880330006024c1628e111c9655dc24584e7091a48a47224031803e024c13f8181023600c40198003088245ac00f809304fe060408d80310066000c22091710126007c13f8181023600cc0018031007601bc6ba887911b61104162853d091612348ad9229229901be01980932b8d00c60198003020e022c01d803100b6020441c876b11ba21cc6ba86d31f8d00c65558f5a803f047408b82bb00a200cc00180a3020e093413c842100ba022c0c7803b00e6007c053804f026200c402a806f1802122c6b640a7820e3d3454e8f42803f04740518033057609e402e82c1012601cc22a85b700a2022c0cb8195058a007c06980d510161cbc317407384f200cc049845b0576527408e80510146024c6d282710e7501460198003020e014421080730126014413f82bb00660172039c08b2256021202eca2d013a5272028c6330606022415d82c100a2340402e8b0101e22c2202ec0890fba03a2028c051022a0b0415d8633060602249b18b0100ba03a458a86b303ba4d52028c0510302046c16082790066000c0448b0300e6197458480e91a0207c4b4c40738126041c7f78e3521e605747c740518712014202ecb011612466458a405185820aec3198303011203a4580906f161100ce028803300a6028c039818104f231fc02e407380a6024c2128051006618cc05183030112041c039830f014e0aec16080b3022a) (q (ReplayFast.packedGroup 6 0x1eec06a80050752041c98080e3254a270c217809104fd038e22884590fb601340488159141d0356002806b0752041c007869506da0e9c14e8279019e06f43df80bd01aa13bc3be85632ca23dfa06ac0bd001e0c7c3878510819f003c05e80cf0c0601ac06a824702ba11e40c0800503f63b7cbc2855f01c61cfc0d1812d09fa02f42af800f0ab2159206ac0cf0c06060405e806b22020cfc324816f02ba08d416186732776085a067c06b019e035400285e1191e5bd405e881707ae08040b1876681ab033c06a83a9000903e624380e881ab003c03580bd01f219cc64786710aca5d84278801f04fe0354200810d00bd035600f827f1b4a035400240f9800a01ac00f86a10c1609fc6d280d585e6007c007848b01f1033e00f80bd001e122c03580cf01aa0014179827f1b4a038c350860b01f328b400181ef267e00ec12840e38ce63b1206ac00f0d3a1a5406787bf043d033e0358107003e02f400780cf0d2a0b32067c06b191e5bd4002806b020e09fc365823d1b5e1cac646814f0abe51e427440bd8b16003a056c32d0009026644585910201009628c81e91e450016002802501350086012802103bd001e0ef800316624cfc7b68fbf1f8e38440038f5a800b0084002805f87d601fc04c4005804a001440b846300be180c0da80cf01aa19cc05680bd1aca007c15f88b4800b017c3018025036a033c06a8673015a003c05e806b305e359407c94ff003e008410b8107076a33d426b80ff000a27bc61240cf80d60094c17800f1aca03e464740bd804a00840ef8bd4815b017c01280aa800b001404c40ab80d609e492c8107305e359412086751756118200ac275002a264a032c51d045a2a32031d2711371017e3b3802580420194031818108a20194055805f004a01ac04887bf07aa32043a78609004254ccb7a800f012e58e414781c1076502ae010806500c602060c0845a80cb017c92c802500ca007c0c0802107aa01ac640874f0572020471c8c190c121efca9395330156310434183b32f9a35349388725182e071496b40ab8ce601ac64796f5033d020635c827e804b18240078081015a0194012881700bd009602f802507ae081430482d2804b008402f860900d64964a7f8025015a007c007848b030202ac5c98b891c6a43bc875908312b600ec2f98e15131e4362056c02100c6017c035800f0302182405696f5191e205c4e383d7040a090cb2740ad80d6003c0c08c8d0e4e098c22840818d2a060411940638a0e04fa02fc00f00be1eac3da86090d2a0484119405f830201ac083860900d653fcb5396f500be33a4031809704ee27847cb817d2c9d018e080935100bf49ec010860900d653fc1da8a2917ee43bc350865f191e5bd40a780630202122c02f801f010201940569271035601542828725017902b600f8e35019e2cd4840900f015a41fca67950d0c2e234c7f291b908d63852032c0210a0e0192040c08102e65b0a067c01f1c6a420c8758bfb1669018e50b810080bf008402f8a3a8043038c03180212cf6033a071c0e300c600840cd82ec81c7018c01082ed00d6038c11c810f2736130a087c06b191d038e031802105da178c2ee800f01c6007c13f81fb2f09038e007806300420bb4b3d921300d6323c2cb931c8043038c010826f00d60ad408785e30baa05ba087c0e3004209bc007810f0d3a1a5406a410f80c60bac01080e3057209e409d806b076a41d430487668043018c071800f004201ac0838275297a17740ba96f481c70064071810f09161c0409e410f826a04e4071810f00c6484c09e8397095e00cc286413d826a04e4071810f04fe060409e410f803e5dfc0ee40e3826a04e4031921300d610c40c5800f2f225f4c04d860903021c14646827f2d4e03e403a96f519d2142c2b4964f0486038c59c810f03fa2a6c58a8bdf06ae2fc2082caf7158e3bd2031c105034a2d3403141a584f25f92031c10500c6182439f4063801e041403181a505de12fc03594ff2dea082c1a4885707aa1d8a0d2c69d0d2a0354139834b040604e4146406380c60414164819b801e01ac64787050e1e165c05b41758b2e169c4f8410580c6026c0358107047a18243828033031a025c18083fa80c704140808063101e0cac2da410580c649642c8805f03c502de284865b0a19018e031801f03025f940d74063801e01ac3b381b51aca180c13c81fb02de0b0c03184bf0e7e084c10b406380d6003c0da81fb191e484cad4802b9b22143a00fc545016e04c400f81f700c60ed415c9317076605240ee806b2dea09f464786092fca0bb403281a5041a00ac38a89b317a902de00f81f700d6018cb7a8c8f04fa0ed41d983d300d61d9c93d97e50c1254cc651851b03820aea031c01f0083003c2cb87bf016d007e035800f003e1a74020827d0d2a066c0834041801e007c2cb806b2f7e06140ee81312b1220f444a873d0ecd00ae0358041102e1d8a00fc1d300d609f4647800f091615143048c8d29fe1a84b1c802b003e09c4bdf97e5102e07740ba958f16ea1da40328a771cf5007e2a2860900d6323c01596f5029e074c13e820d00c61afc83a9789003e077409882ab05de15a427b82ff0432041438a82b91bf60a7a015c5450c12074c0358c8f064e00ac10682130d7e41d40ee8277097e0bc2015c1d3064e01ac2a286092c721a84a7f8277056e) (ReplayFast.packedGroup 6 0x24fc1188a01140a201411d82b917760a0c359834324ce0294a2040f9830a2f4c0be8007090a03e20c6cbdf01ee00740be92bd127225940c28bd3100a51040c5c2b91775061607b83c917be05f405e92ec82fb15a400390e102771cbc3a940f9803a0ae407b82810505029616386630dee016c05280350275022639f81812fc901be64f87c680cf01bc70740558d66292201fd27b13a61d9c04880970862496402a85070a0213ec04481e5007d015610a8817027a593c001817d24b2274c3b3812305e6017c0488097086218b40f9806705f22e5423d805480cf13fc282806701f215c408a917512aa3f020bec817042a04f41fb964f01361974b5386ff012e017c31689b503e606fc4ed811b263505b603a806907d609ecac496e4824701d4081c0691efa10c4a5940fd87d605b428a40c1847e0e1a04cc103020d0106003818b000e010407e9756808303040028007008205f40c086090586061404c81dd0a0a0c9ca0e96a724f63cac40a82010a5d0266060804102fa02640c08421172613dc2828293024506160be860905860014020800704724a543f28185064e31ac35f81e127420e14104418582fa1414060417d82fa60bc002804106520cc409a80070ece180c6b2941d102a057c07582010c96267a0bec6752f0a1d9a060d707000d0266002800700820fac03f83310a025c1a020c0070182010404c40c1800e009c00380050ece507410080c082db0fac65a816d0b0105d6b448305205d032639680c91cf904e615081068127024c3b24013900a5f4449c8965233a24cc4599247127e06e42b78231077e1acc1dc80e7058e29cc93398230686510497280590c2e029406385ef002604e20b9cfa520b6097c8924123800640d4a598c7516723ef41859290803b048c00e416f8246333a0b1c1230479058609189cc82bb048c5b2415b82462d720acc123168d029e0918b6880ef048c00e8c21178a029c50c80771619053656383131fb104a6b568ca480ab1d9c4e9927b00aa166205ec3890179037e54c8082819f03ec06f838f01c100de71680371f060b1410e405582b2015205ec0ff19e9028e17987a080d3000c021ce2d017a42c413e90b51efa17bc0518043025e01fc218844b214218540678b8f0a2e3dcc27f90ae808709f485a8f7d1e46010c8548ccd10e6208c2f790b10c764284225822500d2061c85c8e7d13062a9c3e290ae814709f485a85ef1efa42c405190b90a02056c791804302ba05840a68129082d0586b7595790229053613e90b510f221cc42a8823029a18ec0c3822521410576abc852882b709f455d80a3a16a17bc7be80a321661e5c0ad812f03ae420a0adc7131efa3c8c73e915e814713d485780a30aad055618d8f22817b38b405e90b6829f0bccb3d4069844a01a4026850709f618346db86bf1b660b0483d406f85ee01ba09fc3550c4a099a09ec6490e9a1da203dc4330bd101de35980e7077e08c4af481cf1ea65e840158933127e01dc03d924724ce1bdc33180a5002604ee124813b07bd004e255848f170e004c442413b81ce06dc0d987b88273198c052803501060fa44178833236a21bc20982d12355048622e8f1a820f048c08340e58af64af449a895f247e24cc459893f10020eeca1c9421036e5f043b8920d018a1e8c37984c7058e0394247410f88823a3a072c0e50b0d043606e8114820303740ea811481ff1cbc405838b055e001c02f87c901fb05541c040b3909216c2055cd1f0165009e0c080aa8033006401340f99b8607aa076c32100090086179802081c7496400340bd84fa02f2067c43914b902b63e7955e810f04d44794081807a127a035c6490535017e0c58006803f089c11180f2800f0014aa480070302026a003c05f00d65bd4003801f015a02f4bc280810426598c04340bdaa920012056c05f000a01ac33a94ff2f0a5fc200fc00500d6001c007801f095202b200fc01f00be01ac00282f3001e122c05e84a51dbe11c45c9841e817b01ac0028007015b135c3f7810681030604781821680bf01ac0408007001e01043bf86950d3a00143ad81db020e017c3d98c9e8103202c002800f0d2a001c34e81db00d60104083805f0b2e06543e4818d0d920dfc0208005001e01ac083869d031a001c040831f2c4d020600783f7000a13ac003405f8f6a1eac4ce82a6808300141d4800f00d606141274007800e0012015c5233041001e020800f00d6001c1fb81f707c258e402f80810056003a02fc15b02c207b404d8181111200ca015c9b10159001eaa48041019e038c1d183d5017a0f4c0e5801f001e122c0c082790056017c0768869000d00ae6f6831f005503b600f80410d06017c45a80f881c7033c06ac33f2a91033e03581070a42007c15082f3017a003c24580cf0e6e5524bba827901aa000cabb8fab1eb638444168fc681ab1cdc1f584af00be01fcb3b40cf803e0104a0184d71b4a19ccbc2827e8083003c2cb86950d3a0014020873111c2087a05ec0cf013602f406780d5001e038c1fb806b2dea323c0c08c8d02c611e40e18e9708b5038e002873d0efa3b8206ac0cf017a003c06a83f701da0fdc03596f501c61fc4b78860307c20edc8ca821101fa5622071c3f700d65bd4071860307c20edc04b809108e207c2071c06b2dea58e4350867309724f0c077842e81ab033c007806b0efa)))) (q (q (ReplayFast.packedGroup 6 0x64bc882e901060fdc28185070822289c2b940838026027c11b81ad02ca5e44044805307c646ec90f801905d2029400380e9003e00f440884310132047c0418181213d020e00e86b3077e289c0bb912f24aa07e446e8839010a020c073805b0dee225c04586fd03fd004e02980a5013203c400e878d162a04444df89bb015a001c21880e900262c4c14583f7161e04849744053814a10c404c805301e2007458a8b19137626fc0e2803581d215ec0588395006902c640280e7077e15ec9af803506864fe449981b7018e031408489a4806b1acc073981b0686554c95e8685006a24cc9238a730552016c74e888f010502960528d3101c9029640d93a3252a2c3204cc0b10131026e85881910205026608380a501360e945e680a501360e8c01e88171792035411b805105ca014c00e80d301322f1c0178bbd178614cc0b88747273a10140828633030209f4929812f0d56069a082cbc901aa014c5e18051178e14cc1728bbd003a02640b88747273a101411b802f1459035606a8b0080a71974172809f2122014a06ac09b014a0e8c01e88171792049410a865d0ed21d445e3853521620d5c5de40a5814a136c08340a582162f2408280d5020e205c1eb820101d22c0401e80a5024a0ef40f98087070504960d88bc281ab0354083410baf7e041a082c0a5020e062c5e640b386b206a445389ae814b041c04dcbbf01360294580925905ca2ef45e4801d179a034c074885f0af602ca052cb012e26001c4f180e907122f2400e80d3036e201475a813b0b2e2f1204dc0a5020a026c92c8c44820b026cb898bc8813700742d58007014a2efc402809b179a03fc09d80e907522f0c2b4803d0a72079a04dc65d13a6085432e80a5188614d404d97e5216230fc1ab8146814b03a45df9259003a2f241ca89ff13f6029406940abaa9200f2053cb4b00790266069822301d1015632e816704fa06ac02a8b0b02ce0c1a02ac27d02ce0a4c082827d0302059c07b80b503560fac31980a7007a026415c83a9163203c400e8b151602015407440998712042c05580991ab2135a082c27d0302059c07b838903560facb899259052e029c149803d0156060c04c40ab803a2c2405580f081c3065c7e540cb820a42c2055d6fd161d029e0928f7280d719740c08d65305e09e413e86330666428c03584bf1476057c4c08071042605fc00387fd014e1ddc6e283eb0ac201fc12a829310ee22bc1b090b1056238b2053c2f30156029ca028c2929622d2a055c0ab0a7242c457b835b02660382055c0cb06b6086c0558e1306223952065d0b11c5a14dc03e80ca814f06640ae815b02b2066c053419981e206645b38b4516460e6406d419981e206645928b1d1642066e1cc85332d59066657e92332f4225ac10d8475119e0e6497b41958cba060401e85c30e7e2fa41ab8b0a80e3197413c827d214612fc0388c2e83130624184830d1f4e110470b41899c6a11047c7831121a905d65838395163104be8978177086e04bc28e817480cf019c332412f8eaa3dec17d8f6880ef287403b4125825e39f2084c109091e0624092861a814b06dc3ff857b10be02920c6d64d1611062e1d280fe830b588423b417d8f1e10d20a9c53102a505e61d4803c8297081c148814a82ef402c3d88f6682df0e8c01e414dafd61b14afe41478e6e00f20a1ce4f04b245e209bd64b007904b67168d612161049e402901880e7147403940298c92194c14c82df0051043624581d90219046e0a68f8702aa430a080c293015903e62e885db0c4e0af2077c9d30769038e1fb80a881af0c9c17f803c816b0cb4aaf803c8163496408340ad81ca2c32044c0ad0aa202b402480b5046e071c0bc804f01ae0374071881106da165c0588181011255342f840b181ba165c02780d706da08dc0e389e310220ae40bc8177034204dc13f80b1186617743d78089199102d61d997be816309fc15c8b9a815b0354192804f01ae02d4071811b102e190c23f982f0d020a1a044c3eb07ee01fa024c0b1074a0e8c0e680ef007a205c07c963b051201240568387011259ec52540ad902e04f421480ad0066106c36597e51735012640b83a3007a082c11f837505725e4c02485950066557a07cc81701620e8c1728237039a0a5414481370236035c1c38ca32cf632ca058c0f9025a04740588289070903e615c81cd01ee060440b83d70402261c51097e52cf503de543833100790396078848b020100f60728bd324b200f2072c0e5000a0f2401e971319ea0ed40b7828101ba3aba072ca170079029605281431349036693d8181305d02ce95e893512be48fc49988b3046220143b897c128724834a10839523f649e4aba82cf19b22232052d2bd126a48fc11880e5028e036201ecbdf01ee00740be818517a608c45008a05100a03e401e83891d4a02cc0c5403d81f22f8c0c6816f01d202945818bdf01ee00740be92bd126a48fc49988b304622804502819517ba06645e8942101b2049cbe0803d01c906662c580a5160603dc00e8bdf14364bec36d8bdb17b2117429a8198832b1a243428687257a24d44af923f1266247447c96b72a861dbc432930d007a050c06292791aaa1bc44b691b9120a21bc40e8c5509ca1034aa840a581d203e45f1818517a601445ed82e5179e05c4bdf838917be03dc00e817d257a24e44b28933248e) (ReplayFast.packedGroup 6 0x65c93f904b2086475c36780db293a0ccc1b1404f801e234481640498c6603ba023c00f000210c435c8066808b003c000826100e601944aa8176805300a400780011c5a0c3c6ff4043a1de0c2417e903a806f003c858830905ee411a016c03d001e03d2014c2f7068100960078a5b03a242c200bc00f00025b0c221844505fa415a007c029006e005c01e8089004a005c01482b9001e015400083d307aa011413f4029801e005c0148507007a00b40124037808e005c0078507006e00f402a83eb00020ae4024851907b2010c79190b101c20c54883804a809300dc15c80470e0a005c007805500020f4c1ea93e904fe5f941154047806e005c00782b9008e03dc27e810b0a0602da023c0370572005c01e800f00aa00041e983d504fe0ddc73e921f0cb500de00b8029001e00140008507231200f402a83eb005a14640218f232162147c07083150bf63a44883825710f202042808036805b005ca918029801e01543b34017801e0154aa4400f802e00b40c0800f04f2011c07b4017801e00b40c095a3005200b413c801705720604007800101fe359432e804f0092368c3688b8a809f0b840568168809300b432e81811aca003c07f8029002e0ae4198813502820bcc319812b133e1bb41b587fd00920d4c0678133172d012600e80011c6a337c01c816b033a3c24a24849321f250ec86a4029805a003c0c095a3005a005c00781810662428c16d82df003a09e415c863301fe11dc035865d02be00a40b48c1b1352300c60b80cd0da22c440278493143e04a2016c017001e000413f826d009200f404390ad0059012602483230ecd01260078a20802f02440468017215a1d9a023c03d0092011c0029255014e000412b8879012a0c2418b8e2d1fd2430c62590ab0566255424581871a4e045204ac8db106e38d4ab984411fea5f24846408d811a0246007833f020d023e94183472ce10236bf28106805b00b4a5980499686442c86a4017801e03dc0c0808700920bcc0008033293a06ac71c84571616043499f8016811703342268c16810f000401e85191c5a3c8c18a907f21de110c7b2404985b60bcc00780f70302000404c8107128a46fc043873d0091021eb6181450097004c585404981d200740008175009207d478080170a720ee499f4049803a00040fa844d1e0100fe078844d162900b601e800120560c44b62400f801e04d418f802d0302359401f80bf14fd00fe32e818104f21cfc038815f2f8601ac0ca8c29216100b6007800104fe1d9c85697e502c5003e0078321007e0124016403f807e0f541e98001001e0604190803305720116bf28376807f003c0c0800108b6003c076832102a60e24000818103562e4c01f8b0b0002344c81b8016807f000402281811faa095c43c88db10e246d40d58b93007e3caca338b3506ce52cc808909b188e3a4a01fc001035600fca298016807f2cfc9a58b4e805b14c419083b4801f00b4007803d296600fa007c00f24aa000402282f304b621e446d94530005005e00b8e2d1c7a064c702402d800200b401e87e1007e1104065402d805a012c001405f80022e4a025c2f32aee122c06e403f958e055479f402d805a0bcc56380051e46046c18d80c5013900b6016800f800e40fc007402d800600b4abb810f155500b6000922f2aed005e78f96c0800307dc01e802d00ea040c01f851900020224083827d04ee0c2404784312d4e1dcc00b8f31020900060168075020607dc01e803f0a320c2413e8277011e0bdc188805f08621324000808f00be10c4758917d12aa4352000c0010ee604144aa8e86807f012c02a802d03ee00f404397e5007d021e025805513a607dc1da404980920b2a025c1f7005a19743b3808b09fe02bc02589d301b200f403a810304ee141404881e5076a205cbf282b9010e0264029835703ee00f417b8309005a10c400e808d17de2fd435989632d65022e016865d0ece274c0fb803d00ea040c18782f7086209dc04583b500925f94a3380dd1e623c32045c02d0cba07dc01e807502060c3c02f84310115023682c8e890f963f82045c4471faa095c439882301165acc0588e668117397c79e87cb1df900b6045802d03ee00f408c82e504fa07343b3967b1365022e045804b04ee02840fb80d9097e052413e89d30ece025485683b3011a02ec060408b811609dc0fb803d00ea0fac021851900aa3e8c4e980d3103e00ba069c1f7007a01d41f58043158e0c3c17b804d00aa0774098822507f659ec0638efb1e2e3c3c21c8c64818b083c750408b83ee00f4012810904fa034c06a80c5102e07dc01e83d90ed2022c0a682f7061e5acc78640d383ee0ed439780d2821307dc01e827d03ba034c084881724b20354bf28769011659ec53b814d061e1522084c27d04ee034c397844703ee00147ea825710e221f48da81dd007a041c1d68109296226ca084c367054200f47cb89b3022a59ec14283331f3a3f6cb479020820b07dc01e807500d20c2417b904081ab07dc002803d101a0c3c0b6408b80ea022a069c1f7000a00f456396e5018b07dc01e80750189031e33c8f26818b152c5638068816339a4a178e58802f005c8fe409f8452027a056c29121310296179824a813f0efc07381128117152c03440838572014a00cc2b90131004e05280070026014c8dd83e3007a027c90f82371022)) (q (ReplayFast.packedGroup 6 0x400e87ff015618cc00c86b324a628bc0738181000e015492a827d0cba0cfc002838902de03a436c843317fa3d0400f8961232e491c459849500f20dc437b400b81e63d0404f400581160072001c03f0039000600580012e26000a000c00d0cba0004006827d1f5a09e40c081390016194c6b2804f000a03fc405807f1b810016006827d01d2060400580551f62011c002400d8016274c001cfb100ee000a005c0ab000209f409b40059806305c9998c1a8003003432e801d000a0034010827904fa060402a8139001601148588031007201240968029006e016cab9803b1806033405c8b0b11a65ad440380e110fa2314000826904ca010430c874502f9002e00285c100d6002a006c0050ece274cb53800d0022003c0058df70085003e09c8163147612fc019870500da025c08b400d801a5a9c3b38139000a17040058163147612fc040803302a602840bd81310049002e0c680590f6d0016007804b02720014b89805d009a00e40b5800b00aa06040968027006e2a3c2c8816080170074005803d00ca09fc033806104ba343460180cd16162fa40598c14809b001402580ab00aa057c02b40058096001c0268039006e02ac02a8181009200a409680052da9013602580ab00aa013402bc0571b4501360388c290011012e0a38544808f2d2c0c4812c808347ac2e4878a804b01d4023876701ae000c0a7830b07f60104012804d087e012a023c047216210fc03440819352026201ec099030a00f2009c2a10025014e150805280ff052c04c4001800203f2037c06f007901de17980bc80e70a8403b401585e60a8400a406d85e60c0404c406780da0262032c2a50131018e17981fc80c3501404c405f8542165202cc2f31d3d015e00095c6809f0adc04c404b80023bb2024c0011ef1011e0008f84808b0004695404380023dda020c0011de900e60008e08806f00047c3403180023d5a016c0011fa100a60008f88804b000477b402380023f3a00bc0011f2100464e98fb1001f148401e400d80023df2004c0011f7d001601d849900c21e5c2e4882a80073e3c000c00101ba000a000c00d0006003c0008055094e09fc071800100aa0ab400482a280070104002800100aa000c917800500aa00b2006c48b00590016aa4800480130fac22c807e8007010400b8181001a005c002800300460bcc555800d00720014004801700060c9400884ff006d005e00b848b01ba00e400282f3001a495412d887911b6005c012800d00061d9c01c800505e6495412d8877115e003c13c8030802300440c08011000600040068e3f00720014179800f24aa096c43c883711b600a40218279196e065c83c8deb230a45240dd900880874424751912c8053426c8589573218500460018001001a38fc01c800505e63f54008825b10f220dc0148aab2212263c8964037800a0bcc7ea825b10e2226c000827f001e416c8698173224a0da416b901f06661b2ca4e4031a136416c7fd912d066a0d7a014d1831d46452a008c039000a0bcc12988731046000c86085f5218225e48524003802200141798aab001a000a008c00d001200c413c8011054200e400282f32d7221c443e800f000611048589003005241b2008c10701120042018c00d00bd00b605280048053016c19a8264802f001400680a4802304541078002801b0024002800f00221db2005c6cb0131002600081ab00120034072800505e6003c05a8009002e008c005933f030244ca011c0010302050a00bc009001a00e400282f3001e094c43c885500aa002c860907d02a23d52005c009001600360708cbc8017002c00282f30072094c43c8837001200c4006400b9e9e0026004800b002e00e400282f3001e02d41298879106e215401180df000206045c9402380aa003c8b6859b20e1005e070818f2161003642a80de80170004319800505e6002c5c9826a80170024005848b01ba0024005800100720014179800f016a094c43c883710aa008c1498039000a0bcc06f400b800206ac01c800505e6094c43c883710aa0a4c58680df000218cc00780b50066001421882ad1c2a18c405484730499002600483eb005250ec7a440098012005c000800f016a00cc13c8f3c80130024245800103560402004c039000a0bcc791802d044217ec000800f04a621cc4118879108220dc438889b01ae0e241228f4905263c4c68b88310eea49fc0428009001a002c02b80591e42175c35682d90d9e17141178c57082a055c068402d888a3d22014c48b01ba2032012c9c92ae63a3a00bc0551e99001601e800f004a010c01e8025006e001400b8089057200041e9802d008a06040148032804b005c15c803d001e00944a280d7231a013c0038507008d0096000863304fe005c15c803d07a60094014c0f92fca154c00a4025800200a40d58025088a03840254017807a003c00b8049008746340c08042809300f400b8037000a00b402495230089012600780010aa204740314037801e557c0c080c6802f00b401e800f000218cc2fa8049000a00dc0279583002e011c43882a10d9646d4032830905ee20c48258c972019019601b800100ca0bf45c54065809e003c816903d2876255424580dd1d09013e0008e35061238b2023c0370002011c17e82f71715011e000863304fe560c2fa8873104625e443b88af008e0264007804f0612) (q (ReplayFast.packedGroup 4 0x4c001801d001a197410a97e513a630dc5fa8c2d100a0d5c04d85ea8013000400c80e70006007400480ff2f7e30dc60d81271631002600088170032000c1e9800f0e9e002409f802f000a06043978a2d183500263a78751003a29dc00486f50015003e00088170125002e073801d00161cbc61b816b039d002e000881701ce001c00e89e72e2200240e7802b02d6006c0ea80728013000461b8c17162a32141d2807d0015000e0008003067e205c00789c701d25efc3c6800d0032014c07383bd01460364bf2805f001209fa007c001001a000c19f80e9073a5efc40b801714ee1da2001c78d0006003c0c380830001003e00080030cba0f544e3878d01b25f94075800107a6003400c805301ce002413f80150525002600e800d00ea048c1ab8bf117da14d40e7400380020f54001805107a604fc0178187003a00640028181145a305c5088a15046200d2002c00107aa0b9400687650e960322001c00107aa00743ff80030ed229dc00440038002006413e800f000a039c00e807b000500360009259001a02ac13e8137001f00040c0865d1d75003600080070156060413c800f003200743598633004600b400680f301f61e5c205400d8002001c055818104f2003c00c801d0d6618cc929800d186d003e00081791022023c390806e801b) (ReplayFast.packedGroup 2 0x92590002007400c86b3000603cc003800d0012001407d89d3027603a4319856926a9002600080130cba08540c397e50186018c0e440058002205c09e800301e6003406681b101e208dc028802f2f7e0d5451681810009000e00080090032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32347 : (runProg 6 (evenMask 217) (s32347,get4 s32347 0) p32347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h78 h82 h84 h86 h88 h92 h104 h106 h108 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32347 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3267 63),(R (R Z7377 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R (R Z4257 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1756 106),(R (R Z5362 u22 22) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2551 49),(R Z6736 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3501,(R Z7635 u92 92),(R Z164 u20 20)⟩,⟨Z1023,Z4588,Z1023,Z1023⟩,⟨Z1918,Z5598,Z1918,Z1918⟩,⟨Z2750,Z6921,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z344 79),Z3686,Z7733,(R u79 Z344 79)⟩,⟨Z1295,(R (R Z4937 u22 22) u86 86),Z1295,Z1295⟩,⟨(R u106 Z2179 106),Z6078,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2943 113),Z7066,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3873,(R Z7844 u108 108),(R u79 Z556 79)⟩,⟨Z1495,(R (R (R Z5085 u22 22) u78 78) u86 86),Z1495,Z1495⟩,⟨(R Z2370 u42 42),(R Z6470 u92 92),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3162 127),(R (R (R Z7233 u82 82) u92 92) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7454 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z4282 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R (R Z5386 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6809,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z189,Z3559,(R (R (R Z7653 u40 40) u92 92) u104 104),Z189⟩,⟨Z1129,Z4692,Z1129,Z1129⟩,⟨(R Z1945 u40 40),Z5749,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2801 u86 86),(R Z6981 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z401 u104 104),Z3738,(R (R Z7753 u40 40) u104 104),(R Z401 u104 104)⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨Z2204,(R Z6152 u108 108),Z2204,Z2204⟩,⟨(R u124 Z2992 124),(R Z7109 u92 92),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z593,(R (R Z3986 u22 22) u86 86),Z593,Z593⟩,⟨(R Z1525 u22 22),(R Z5152 u78 78),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6544 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,(R Z7253 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3378,Z7578,(R u1 Z42 1)⟩,⟨(R Z810 u78 78),Z4336,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1833,Z5465,Z1833,Z1833⟩,⟨(R u124 Z2678 124),(R (R Z6849 u40 40) u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z244,Z3602,(R Z7685 u92 92),Z244⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z4752 u22 22) u78 78) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z1976 u104 104),Z5828,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2846 127),Z7001,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3765,(R (R Z7778 u40 40) u104 104),Z459⟩,⟨Z1357,Z5003,Z1357,Z1357⟩,⟨Z2295,(R Z6232 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3030 63),Z7137,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4060 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5316 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3222,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3454,(R (R Z7598 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z935,Z4456,Z935,Z935⟩,⟨Z1874,Z5532,Z1874,Z1874⟩,⟨(R u49 Z2706 49),Z6892,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3644,(R (R Z7705 u40 40) u104 104),(R (R Z299 u78 78) u86 86)⟩,⟨Z1268,Z4815,Z1268,Z1268⟩,⟨(R Z2104 u42 42),(R (R Z6002 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2892 88),Z7026,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z505 106),Z3826,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u106 Z505 106)⟩,⟨(R (R Z1418 u20 20) u60 60),Z5047,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2343,Z6410,Z2343,Z2343⟩,⟨(R u124 (R Z3118 u108 108) 124),(R (R Z7197 u82 82) u108 108),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨Z693,(R (R (R Z4128 u22 22) u78 78) u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5337 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3244 63),Z7322,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3274 63),(R Z7390 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R Z4262 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1782,(R (R Z5367 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2572 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z172,Z3517,(R Z7640 u92 92),Z172⟩,⟨(R Z1046 u22 22),Z4604,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1923,Z5671,Z1923,Z1923⟩,⟨Z2767,Z6961,Z2767,Z2767⟩⟩,⟨⟨Z354,Z3701,Z7739,Z354⟩,⟨Z1299,(R (R Z4941 u22 22) u86 86),Z1299,Z1299⟩,⟨(R (R u106 Z2183 106) u108 108),Z6108,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u113 Z2953 113),(R Z7095 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z567,Z3878,Z567,Z567⟩,⟨Z1500,(R Z5105 u78 78),Z1500,Z1500⟩,⟨Z2377,(R Z6483 u92 92),Z2377,Z2377⟩,⟨(R u127 Z3166 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,(R Z7479 u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R (R Z4294 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R (R Z5404 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R Z6819 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3575,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),Z4708,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1958,Z5762,Z1958,Z1958⟩,⟨(R Z2805 u86 86),(R (R Z6985 u40 40) u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z415 1),Z3745,(R Z7759 u108 108),(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4970,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2236 u108 108),(R Z6184 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2998,(R Z7117 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4012,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1539,(R Z5161 u78 78),Z1539,Z1539⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6550 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3203,(R Z7257 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,Z7584,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4384,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1847,Z5510,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2682 84) 124),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u124 (R u84 Z2682 84) 124),(R u124 (R u84 Z2682 84) 124)⟩⟩,⟨⟨Z262,Z3616,(R (R Z7690 u40 40) u104 104),Z262⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4784 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z1998 u40 40),Z5865,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z7009 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z471,Z3774,(R Z7789 u108 108),Z471⟩,⟨Z1383,Z5011,Z1383,Z1383⟩,⟨Z2312,(R (R Z6266 u40 40) u104 104),Z2312,Z2312⟩,⟨(R Z3042 u60 60),(R (R (R Z7153 u40 40) u104 104) u108 108),(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u79 Z660 79),Z4088,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R (R Z5323 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R (R Z6632 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3226,(R (R Z7278 u82 82) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3462,Z7611,(R u65 Z118 65)⟩,⟨(R Z940 u20 20),Z4480,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z5545,Z1893,Z1893⟩,⟨(R u49 Z2717 49),Z6898,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3654,(R (R Z7712 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1282,Z4878,Z1282,Z1282⟩,⟨(R u106 Z2110 106),Z6008,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u88 Z2903 88),(R Z7040 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z517 15),Z3831,(R (R Z7822 u40 40) u104 104),(R u15 Z517 15)⟩,⟨Z1452,Z5055,Z1452,Z1452⟩,⟨Z2348,Z6426,Z2348,Z2348⟩,⟨(R u124 (R (R Z3122 u92 92) u108 108) 124),(R Z7218 u82 82),(R u124 (R (R Z3122 u92 92) u108 108) 124),(R u124 (R (R Z3122 u92 92) u108 108) 124)⟩⟩,⟨⟨Z697,(R Z4154 u78 78),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5342 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6679 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3250 127),(R Z7342 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3294 127),(R Z7424 u92 92),(R u1 Z14 1)⟩,⟨(R u79 Z750 79),(R (R Z4273 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,(R (R Z5373 u22 22) u86 86),Z1787,Z1787⟩,⟨(R u49 Z2595 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3536,(R Z7644 u92 92),(R u84 Z177 84)⟩,⟨Z1064,Z4618,Z1064,Z1064⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨Z2781,(R Z6971 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3716,(R Z7743 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1303,(R (R Z4946 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u106 Z2187 106),Z6130,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2961,Z7099,Z2961,Z2961⟩⟩,⟨⟨Z580,Z3882,Z580,Z580⟩,⟨Z1506,(R Z5114 u78 78),Z1506,Z1506⟩,⟨(R u106 Z2385 106),Z6497,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3184,(R (R Z7243 u82 82) u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R Z7570 u92 92),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),(R (R Z4300 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1818,(R (R Z5409 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u113 Z2636 113),(R Z6828 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3586,(R (R (R (R Z7668 u40 40) u92 92) u104 104) u108 108),(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),Z4728,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1968,Z5779,Z1968,Z1968⟩,⟨(R u63 Z2814 63),Z6991,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,Z7764,(R u65 Z434 65)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4975,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2241,(R Z6196 u82 82),Z2241,Z2241⟩,⟨(R u124 Z3004 124),(R Z7123 u108 108),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z618,Z4028,Z618,Z618⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5178 u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R Z2478 u40 40),Z6558,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3211,(R Z7263 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3412,Z7589,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4404,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5517,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u124 Z2687 124),(R (R Z6868 u40 40) u104 104),(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨(R Z272 u22 22),Z3620,Z7694,(R Z272 u22 22)⟩,⟨Z1254,(R (R Z4788 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2016,(R Z5964 u82 82),Z2016,Z2016⟩,⟨(R Z2880 u40 40),Z7014,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z483 u42 42),Z3799,(R (R Z7800 u40 40) u104 104),(R Z483 u42 42)⟩,⟨(R Z1392 u92 92),Z5020,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2318,(R Z6302 u92 92),Z2318,Z2318⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7157 u40 40) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z680,Z4104,Z680,Z680⟩,⟨(R Z1631 u24 24),(R (R Z5328 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R (R Z7615 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u84 Z951 84),Z4516,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1899,Z5555,Z1899,Z1899⟩,⟨(R u113 Z2731 113),(R Z6907 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3666,(R (R Z7716 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1287,Z4900,Z1287,Z1287⟩,⟨(R u106 Z2116 106),Z6028,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2920 49),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3847,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u15 Z531 15)⟩,⟨Z1471,(R (R (R Z5076 u22 22) u78 78) u86 86),Z1471,Z1471⟩,⟨Z2356,Z6446,Z2356,Z2356⟩,⟨(R u63 Z3128 63),(R (R Z7222 u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4172 u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1735,(R (R Z5348 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u49 Z2543 49),Z6713,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3254 127),Z7349,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3298 127),(R Z7433 u92 92),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R Z4277 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R (R Z5379 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u49 Z2607 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3543,(R Z7649 u92 92),(R u84 Z184 84)⟩,⟨(R Z1071 u86 86),Z4676,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1941,Z5719,Z1941,Z1941⟩,⟨Z2791,(R (R (R Z6975 u40 40) u92 92) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z390,Z3726,(R (R (R Z7749 u40 40) u104 104) u108 108),Z390⟩,⟨Z1307,(R (R Z4951 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2192,(R (R Z6142 u40 40) u104 104),Z2192,Z2192⟩,⟨(R (R Z2988 u42 42) u60 60),Z7104,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨Z587,(R (R Z3911 u22 22) u86 86),Z587,Z587⟩,⟨Z1513,(R Z5138 u78 78),Z1513,Z1513⟩,⟨(R Z2398 u78 78),Z6536,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3195,(R Z7249 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R Z7574 u92 92),(R u1 Z38 1)⟩,⟨(R u79 Z791 79),(R (R Z4310 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1826,(R (R Z5416 u22 22) u86 86),Z1826,Z1826⟩,⟨(R Z2670 u20 20),Z6839,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4738,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z1972 u104 104),Z5803,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2834 127),Z6995,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,Z7774,(R u65 Z446 65)⟩,⟨Z1349,Z4987,Z1349,Z1349⟩,⟨Z2260,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2260,Z2260⟩,⟨(R u106 Z3008 106),Z7131,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4052 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5189 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2503 u108 108),(R (R Z6575 u40 40) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3217,(R (R Z7267 u82 82) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3434,Z7594,(R u1 Z90 1)⟩,⟨(R Z888 u20 20),Z4432,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5523,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u124 (R u84 Z2691 84) 124),Z6885,(R u124 (R u84 Z2691 84) 124),(R u124 (R u84 Z2691 84) 124)⟩⟩,⟨⟨(R Z295 u78 78),Z3637,(R (R Z7698 u40 40) u104 104),(R Z295 u78 78)⟩,⟨Z1260,(R (R Z4795 u22 22) u86 86),Z1260,Z1260⟩,⟨(R Z2028 u104 104),Z5990,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7019 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z489 106),Z3814,Z7807,(R u106 Z489 106)⟩,⟨Z1400,Z5026,Z1400,Z1400⟩,⟨Z2328,Z6346,Z2328,Z2328⟩,⟨(R u127 Z3062 127),(R Z7177 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4120,Z689,Z689⟩,⟨Z1659,(R (R Z5332 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),(R Z7292 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z148,Z3495,(R Z7625 u108 108),Z148⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4568,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1906,Z5576,Z1906,Z1906⟩,⟨(R u113 Z2739 113),(R Z6911 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3680,(R Z7726 u108 108),(R u79 Z335 79)⟩,⟨Z1291,(R Z4910 u78 78),Z1291,Z1291⟩,⟨(R u106 Z2169 106),Z6062,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2929 49),(R Z7051 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3855,(R (R Z7830 u40 40) u104 104),(R u79 Z545 79)⟩,⟨Z1481,(R (R (R Z5080 u22 22) u78 78) u86 86),Z1481,Z1481⟩,⟨Z2363,(R Z6460 u92 92),Z2363,Z2363⟩,⟨(R u127 Z3151 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4188 u78 78),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1750,(R (R Z5353 u22 22) u86 86),Z1750,Z1750⟩,⟨(R u49 Z2547 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R Z7357 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3268 63),(R (R (R Z7378 u40 40) u104 104) u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z4258 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,(R (R Z5363 u22 22) u86 86),Z1761,Z1761⟩,⟨(R u113 Z2568 113),Z6737,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3503,(R (R (R Z7636 u40 40) u92 92) u104 104),(R Z165 u20 20)⟩,⟨Z1038,Z4592,Z1038,Z1038⟩,⟨Z1919,Z5599,Z1919,Z1919⟩,⟨Z2753,(R (R Z6925 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z346 79),Z3688,(R (R Z7734 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1296,(R (R Z4938 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u106 Z2180 106),Z6090,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2946 113),Z7073,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3874,(R Z7846 u108 108),(R u79 Z557 79)⟩,⟨Z1496,(R (R (R Z5087 u22 22) u78 78) u86 86),Z1496,Z1496⟩,⟨(R Z2373 u42 42),(R Z6472 u92 92),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3320,Z7460,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z4284 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R (R Z5387 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2622 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3560,(R Z7657 u92 92),Z194⟩,⟨Z1141,Z4694,Z1141,Z1141⟩,⟨Z1955,Z5755,Z1955,Z1955⟩,⟨(R Z2802 u86 86),Z6982,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z406,Z3739,(R Z7754 u108 108),Z406⟩,⟨Z1324,Z4962,Z1324,Z1324⟩,⟨Z2212,Z6166,Z2212,Z2212⟩,⟨(R u124 (R u106 Z2994 106) 124),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨Z602,Z3992,Z602,Z602⟩,⟨Z1527,(R Z5153 u78 78),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6545,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,(R Z7254 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3380,Z7579,(R u1 Z43 1)⟩,⟨Z811,Z4348,Z811,Z811⟩,⟨Z1834,Z5498,Z1834,Z1834⟩,⟨Z2679,Z6854,Z2679,Z2679⟩⟩,⟨⟨Z247,Z3613,(R Z7687 u92 92),Z247⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4763 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1977,Z5829,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z7002 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z460,Z3767,(R (R Z7779 u40 40) u104 104),Z460⟩,⟨Z1361,Z5006,Z1361,Z1361⟩,⟨Z2300,Z6244,Z2300,Z2300⟩,⟨(R u63 Z3031 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4064,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5317 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6626,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3223,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,Z7599,(R u65 Z115 65)⟩,⟨Z937,Z4468,Z937,Z937⟩,⟨Z1885,Z5533,Z1885,Z1885⟩,⟨(R u49 Z2707 49),(R (R Z6894 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,Z3645,Z7706,Z300⟩,⟨Z1273,Z4816,Z1273,Z1273⟩,⟨(R Z2105 u42 42),(R (R Z6003 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2896,(R Z7027 u108 108),Z2896,Z2896⟩⟩,⟨⟨(R Z506 u78 78),Z3827,(R (R Z7819 u40 40) u104 104),(R Z506 u78 78)⟩,⟨(R (R Z1419 u20 20) u60 60),Z5050,(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨Z2344,Z6412,Z2344,Z2344⟩,⟨(R u124 (R Z3119 u92 92) 124),(R (R Z7215 u82 82) u92 92),(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨Z694,(R Z4136 u78 78),Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5339 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R (R Z7325 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R u124 Z3291 124) 127),(R Z7411 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z4266 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,(R (R Z5369 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2573 113),(R Z6753 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3521,(R Z7641 u92 92),(R u84 Z173 84)⟩,⟨(R Z1048 u22 22),Z4608,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1924,Z5679,Z1924,Z1924⟩,⟨(R Z2775 u22 22),Z6962,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z374 u24 24),Z3703,Z7740,(R Z374 u24 24)⟩,⟨Z1300,(R (R Z4942 u22 22) u86 86),Z1300,Z1300⟩,⟨(R (R u106 Z2184 106) u108 108),Z6118,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u113 Z2955 113),Z7096,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z569,Z3879,Z569,Z569⟩,⟨Z1501,(R Z5106 u78 78),Z1501,Z1501⟩,⟨(R u106 Z2379 106),(R Z6490 u92 92),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3175,(R Z7238 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,(R Z7567 u92 92),(R u65 Z30 65)⟩,⟨(R u15 Z764 15),(R (R Z4296 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1814,(R (R Z5405 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u113 Z2633 113),(R Z6820 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3581,(R Z7661 u92 92),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),Z4710,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1959,Z5775,Z1959,Z1959⟩,⟨Z2806,Z6986,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3746,(R Z7760 u108 108),(R u1 Z424 1)⟩,⟨(R Z1337 u92 92),Z4971,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2237 u108 108),(R (R Z6185 u82 82) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z3001 106),Z7119,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4014,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5164 u78 78),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2454,(R Z6551 u108 108),Z2454,Z2454⟩,⟨Z3208,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,Z7586,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4388,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1848,Z5511,Z1848,Z1848⟩,⟨(R u84 Z2683 84),(R (R Z6865 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z265,Z3617,Z7691,Z265⟩,⟨Z1235,(R (R Z4785 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2001 u40 40),Z5951,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2855,Z7010,Z2855,Z2855⟩⟩,⟨⟨Z480,Z3793,Z7794,Z480⟩,⟨(R Z1388 u92 92),Z5012,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2313,(R (R Z6267 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7154 u40 40) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4092,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1627 u24 24),(R (R Z5324 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2520 49),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3227,(R Z7282 u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3464,(R (R Z7612 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R Z941 u20 20),Z4492,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,Z5546,Z1894,Z1894⟩,⟨(R u49 Z2718 49),(R Z6904 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3661,(R (R (R Z7713 u40 40) u104 104) u108 108),(R u15 Z314 15)⟩,⟨Z1283,Z4890,Z1283,Z1283⟩,⟨(R u106 Z2112 106),(R Z6011 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2906 u104 104),(R Z7042 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3832,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u15 Z518 15)⟩,⟨Z1465,(R (R (R Z5073 u22 22) u78 78) u86 86),Z1465,Z1465⟩,⟨Z2350,(R Z6430 u108 108),Z2350,Z2350⟩,⟨(R u124 (R (R Z3123 u92 92) u108 108) 124),(R Z7219 u82 82),(R u124 (R (R Z3123 u92 92) u108 108) 124),(R u124 (R (R Z3123 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4156 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R (R Z5343 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R Z6681 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3251 127),Z7343,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u124 Z3295 124) 127),(R Z7425 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z4274 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,(R (R Z5374 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u49 Z2596 49),(R (R Z6759 u82 82) u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3539,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u84 Z179 84)⟩,⟨Z1065,Z4620,Z1065,Z1065⟩,⟨Z1932,Z5713,Z1932,Z1932⟩,⟨Z2782,(R Z6972 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3719,Z7744,(R (R Z378 u24 24) u40 40)⟩,⟨Z1304,(R (R Z4947 u22 22) u86 86),Z1304,Z1304⟩,⟨(R (R u106 Z2188 106) u108 108),Z6132,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z2965,(R (R Z7100 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z581,Z3884,Z581,Z581⟩,⟨Z1507,(R Z5128 u78 78),Z1507,Z1507⟩,⟨(R u106 Z2386 106),(R (R Z6506 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3185,(R Z7244 u82 82),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R (R (R Z7571 u40 40) u92 92) u104 104),Z35⟩,⟨(R u15 Z768 15),(R (R Z4301 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1820,(R (R Z5411 u22 22) u86 86),Z1820,Z1820⟩,⟨Z2647,Z6829,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R Z4733 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1969,Z5782,Z1969,Z1969⟩,⟨(R u63 Z2815 63),Z6992,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3758,Z7766,(R u65 Z437 65)⟩,⟨Z1341,Z4978,Z1341,Z1341⟩,⟨Z2247,(R Z6200 u82 82),Z2247,Z2247⟩,⟨(R u124 (R u106 Z3005 106) 124),Z7127,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u15 Z619 15),Z4032,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5179 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2479 u40 40),Z6562,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3212,(R Z7264 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3417,(R (R Z7590 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4408,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5520,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u124 (R u84 Z2688 84) 124),(R Z6876 u108 108),(R u124 (R u84 Z2688 84) 124),(R u124 (R u84 Z2688 84) 124)⟩⟩,⟨⟨Z277,Z3632,Z7695,Z277⟩,⟨Z1256,(R (R Z4789 u22 22) u86 86),Z1256,Z1256⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2881 u24 24),(R (R Z7016 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z484 u42 42),Z3810,(R (R Z7801 u40 40) u104 104),(R Z484 u42 42)⟩,⟨Z1393,Z5021,Z1393,Z1393⟩,⟨Z2319,Z6310,Z2319,Z2319⟩,⟨(R u127 Z3056 127),(R Z7165 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z683,Z4108,Z683,Z683⟩,⟨(R u88 Z1646 88),(R (R Z5329 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2526 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R Z7289 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R (R Z7617 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u84 Z952 84),Z4554,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1900,Z5556,Z1900,Z1900⟩,⟨(R u113 Z2732 113),(R Z6908 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3668,(R (R Z7717 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1288,(R (R (R Z4905 u22 22) u78 78) u86 86),Z1288,Z1288⟩,⟨Z2135,Z6030,Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z7047 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3848,(R (R Z7827 u40 40) u104 104),(R u79 Z539 79)⟩,⟨Z1478,(R (R (R Z5077 u22 22) u78 78) u86 86),Z1478,Z1478⟩,⟨Z2357,(R Z6450 u92 92),Z2357,Z2357⟩,⟨(R u63 Z3136 63),(R Z7223 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4174 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1736 u42 42),(R (R Z5349 u22 22) u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2544 49),(R Z6714 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),Z7351,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3300 127),(R (R Z7437 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z4278 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1797,(R (R Z5381 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u49 Z2608 49),(R (R Z6786 u40 40) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z185,Z3553,(R Z7650 u92 92),Z185⟩,⟨(R Z1072 u86 86),Z4680,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1942,Z5720,Z1942,Z1942⟩,⟨Z2793,(R Z6976 u92 92),Z2793,Z2793⟩⟩,⟨⟨(R u88 Z391 88),Z3729,(R (R Z7750 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1308,Z4952,Z1308,Z1308⟩,⟨Z2193,(R (R Z6143 u40 40) u104 104),Z2193,Z2193⟩,⟨(R (R Z2989 u42 42) u60 60),Z7106,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z588,Z3958,Z588,Z588⟩,⟨Z1516,(R Z5144 u78 78),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6541 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R Z7575 u92 92),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R (R Z4312 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1827,Z5419,Z1827,Z1827⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R Z6841 u40 40) u104 104),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R (R Z7680 u92 92) u108 108),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4740,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z1973 u104 104),Z5807,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6996 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3762,Z7775,(R u65 Z449 65)⟩,⟨Z1350,Z4991,Z1350,Z1350⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z6212 u82 82),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3009,(R Z7132 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4057 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5313 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),(R (R Z6576 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3218,(R Z7270 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,Z7595,(R u1 Z91 1)⟩,⟨(R Z889 u22 22),Z4436,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5526,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u84 Z2692 84),Z6888,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R Z296 u86 86),Z3639,Z7699,(R Z296 u86 86)⟩,⟨Z1262,(R (R Z4796 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2029,Z5991,Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7020 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z495 106),Z3816,(R Z7808 u108 108),(R u106 Z495 106)⟩,⟨Z1406,Z5031,Z1406,Z1406⟩,⟨Z2329,(R Z6402 u92 92),Z2329,Z2329⟩,⟨(R u127 Z3063 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,(R (R (R Z4125 u22 22) u78 78) u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5334 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3240 63),(R (R Z7300 u40 40) u104 104),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨Z152,Z3496,Z7629,Z152⟩,⟨(R u84 Z1006 84),Z4572,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1911,Z5577,Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R Z6913 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3682,Z7727,(R u79 Z340 79)⟩,⟨Z1292,(R Z4916 u78 78),Z1292,Z1292⟩,⟨(R u106 Z2170 106),(R (R Z6074 u40 40) u104 104),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2930 49),Z7055,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3861,(R (R Z7831 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1482,(R (R (R Z5082 u22 22) u78 78) u86 86),Z1482,Z1482⟩,⟨Z2364,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3152 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4253 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1752 106),(R (R Z5358 u22 22) u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2548 49),(R Z6726 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),Z7360,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3272 63),(R (R Z7381 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R Z4259 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R (R Z5364 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2569 113),Z6738,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3505,(R (R Z7638 u92 92) u108 108),(R Z166 u20 20)⟩,⟨(R Z1044 u22 22),Z4600,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1920,Z5639,Z1920,Z1920⟩,⟨Z2755,(R Z6959 u92 92),Z2755,Z2755⟩⟩,⟨⟨Z349,Z3697,Z7735,Z349⟩,⟨Z1297,(R (R Z4939 u22 22) u86 86),Z1297,Z1297⟩,⟨(R u106 Z2181 106),Z6098,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2947 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z562,Z3875,(R Z7848 u108 108),Z562⟩,⟨Z1497,(R Z5102 u78 78),Z1497,Z1497⟩,⟨(R u106 Z2375 106),(R (R Z6474 u92 92) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3164 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3323,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R (R Z4290 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,(R (R Z5389 u22 22) u86 86),Z1810,Z1810⟩,⟨(R u113 Z2623 113),Z6815,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3566,(R Z7658 u92 92),(R u1 Z200 1)⟩,⟨Z1142,Z4696,Z1142,Z1142⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,⟨(R Z2803 u86 86),Z6983,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u1 Z408 1),Z3741,Z7757,(R u1 Z408 1)⟩,⟨Z1333,Z4965,Z1333,Z1333⟩,⟨Z2214,Z6168,Z2214,Z2214⟩,⟨(R u124 Z2995 124),(R Z7112 u92 92),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R Z612 u92 92),Z3996,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1530,(R Z5156 u78 78),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6546,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,(R Z7255 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R (R Z7581 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4356,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨(R u84 Z2680 84),(R (R Z6856 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z249,Z3614,Z7688,Z249⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4764 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1989,Z5853,Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z7007,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z465,Z3769,(R (R Z7781 u40 40) u104 104),Z465⟩,⟨Z1364,Z5008,Z1364,Z1364⟩,⟨Z2303,(R Z6248 u92 92),Z2303,Z2303⟩,⟨(R u63 Z3036 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4084,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5318 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z6630 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3458,Z7602,(R u65 Z116 65)⟩,⟨(R Z938 u20 20),Z4470,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1886,Z5541,Z1886,Z1886⟩,⟨(R u49 Z2712 49),Z6895,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3647,(R Z7707 u108 108),(R u15 Z305 15)⟩,⟨Z1274,Z4817,Z1274,Z1274⟩,⟨(R Z2107 u42 42),(R (R Z6004 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2898 88),(R Z7029 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z512,Z3829,(R (R Z7820 u40 40) u104 104),Z512⟩,⟨(R (R Z1420 u20 20) u60 60),Z5051,(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨(R u124 (R (R Z3120 u92 92) u108 108) 124),(R Z7216 u82 82),(R u124 (R (R Z3120 u92 92) u108 108) 124),(R u124 (R (R Z3120 u92 92) u108 108) 124)⟩⟩,⟨⟨Z695,(R Z4146 u78 78),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5340 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6669,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3248 127),(R Z7332 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3292 127),Z7412,(R u1 Z11 1)⟩,⟨(R u79 Z748 79),(R (R Z4270 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,(R (R Z5370 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u113 Z2575 113),(R Z6754 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3522,(R Z7642 u92 92),(R u84 Z175 84)⟩,⟨Z1049,Z4610,Z1049,Z1049⟩,⟨Z1929,Z5704,Z1929,Z1929⟩,⟨(R Z2776 u22 22),(R (R Z6964 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z375 u40 40),Z3704,(R (R Z7741 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1301,(R (R Z4943 u22 22) u86 86),Z1301,Z1301⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6124 u92 92),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2956 113),Z7097,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z573,Z3880,Z573,Z573⟩,⟨Z1503,(R Z5110 u78 78),Z1503,Z1503⟩,⟨(R u106 Z2380 106),(R Z6492 u92 92),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,(R Z7239 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,(R Z7568 u92 92),(R u65 Z31 65)⟩,⟨(R u15 Z765 15),(R (R Z4298 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1815,(R (R Z5407 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u113 Z2634 113),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3582,(R Z7665 u92 92),(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),Z4712,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1960,Z5776,Z1960,Z1960⟩,⟨(R u63 Z2808 63),(R Z6987 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3747,(R Z7761 u108 108),(R u1 Z426 1)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4973,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z6188 u82 82) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3002 124),(R (R Z7121 u40 40) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4016,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1548 u86 86),(R Z5167 u78 78),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2475 u40 40),(R Z6552 u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3209,(R Z7259 u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3399,Z7587,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4392,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,Z5512,Z1854,Z1854⟩,⟨(R u124 Z2684 124),(R (R Z6866 u40 40) u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R Z268 u22 22),Z3618,(R Z7692 u108 108),(R Z268 u22 22)⟩,⟨Z1236,(R (R Z4786 u22 22) u86 86),Z1236,Z1236⟩,⟨(R Z2002 u40 40),Z5954,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2859,(R Z7011 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z481 u42 42),Z3794,(R (R (R Z7798 u40 40) u104 104) u108 108),(R Z481 u42 42)⟩,⟨(R Z1389 u92 92),Z5015,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2316,(R (R Z6268 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7155 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z677,Z4098,Z677,Z677⟩,⟨Z1629,(R (R Z5326 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u49 Z2522 49),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3228,(R (R Z7283 u82 82) u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z948 84),Z4500,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1896,Z5547,Z1896,Z1896⟩,⟨(R u49 Z2719 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3663,(R (R Z7714 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1285,Z4894,Z1285,Z1285⟩,⟨(R u106 Z2113 106),(R Z6012 u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2912,(R Z7043 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z519 15),Z3842,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z519 15)⟩,⟨Z1467,(R (R (R Z5074 u22 22) u78 78) u86 86),Z1467,Z1467⟩,⟨Z2351,(R Z6432 u108 108),Z2351,Z2351⟩,⟨Z3124,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),(R Z4168 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1733 u42 42),(R (R Z5346 u22 22) u86 86),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2540 113),Z6698,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),Z7344,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R u124 Z3296 124) 127),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),(R (R Z4275 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,(R (R Z5376 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2597 49),(R Z6761 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3540,(R Z7646 u92 92),(R u84 Z181 84)⟩,⟨Z1069,Z4628,Z1069,Z1069⟩,⟨Z1933,Z5714,Z1933,Z1933⟩,⟨Z2787,(R Z6973 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3721,Z7746,(R (R Z379 u24 24) u40 40)⟩,⟨Z1305,(R (R Z4948 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2189,Z6136,Z2189,Z2189⟩,⟨(R (R Z2986 u42 42) u60 60),Z7101,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z582,Z3885,Z582,Z582⟩,⟨Z1510,(R Z5129 u78 78),Z1510,Z1510⟩,⟨Z2388,(R (R Z6507 u40 40) u104 104),Z2388,Z2388⟩,⟨Z3188,(R Z7247 u82 82),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R Z7572 u92 92),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),(R (R Z4302 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1821,(R (R Z5412 u22 22) u86 86),Z1821,Z1821⟩,⟨Z2659,(R (R Z6832 u40 40) u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z227 65),Z3591,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),(R (R Z4735 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1970,Z5783,Z1970,Z1970⟩,⟨(R u63 Z2820 63),Z6993,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,Z7767,(R u65 Z440 65)⟩,⟨Z1343,Z4981,Z1343,Z1343⟩,⟨Z2249,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2249,Z2249⟩,⟨(R u124 Z3006 124),Z7128,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u15 Z620 15),Z4036,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5183 u78 78),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6566,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3214,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z7591,Z88⟩,⟨(R (R Z886 u20 20) u22 22),Z4412,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1867 u104 104),Z5521,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2689 84),(R Z6877 u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z286,Z3633,Z7696,Z286⟩,⟨Z1257,(R (R Z4790 u22 22) u86 86),Z1257,Z1257⟩,⟨(R Z2025 u104 104),Z5980,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7017 u40 40) u104 104) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z485 u42 42),Z3811,(R (R Z7802 u40 40) u104 104),(R Z485 u42 42)⟩,⟨Z1395,Z5023,Z1395,Z1395⟩,⟨Z2326,(R (R Z6322 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3057 127),Z7170,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z684,Z4110,Z684,Z684⟩,⟨(R u88 Z1647 88),(R (R Z5330 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2527 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),(R Z7290 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7622,Z141⟩,⟨Z969,Z4556,Z969,Z969⟩,⟨Z1901,Z5558,Z1901,Z1901⟩,⟨(R u113 Z2733 113),(R Z6909 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3670,(R Z7723 u108 108),(R u79 Z331 79)⟩,⟨Z1289,(R Z4907 u78 78),Z1289,Z1289⟩,⟨(R u106 Z2167 106),(R Z6054 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2926 49),(R (R Z7048 u82 82) u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3849,(R (R Z7828 u40 40) u104 104),(R u79 Z543 79)⟩,⟨Z1479,(R (R (R Z5078 u22 22) u78 78) u86 86),Z1479,Z1479⟩,⟨Z2358,(R Z6454 u92 92),Z2358,Z2358⟩,⟨(R u63 Z3137 63),(R Z7226 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4176 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u42 42),(R (R Z5351 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2545 49),(R Z6719 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),Z7352,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R Z7446 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R Z4279 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1798,(R (R Z5384 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u49 Z2609 49),(R Z6806 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3555,(R Z7651 u92 92),(R u84 Z186 84)⟩,⟨(R Z1074 u86 86),Z4682,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1943,Z5721,Z1943,Z1943⟩,⟨Z2796,(R (R Z6977 u92 92) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u88 Z393 88),Z3733,(R (R Z7751 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1311,Z4955,Z1311,Z1311⟩,⟨Z2197,(R (R Z6144 u40 40) u104 104),Z2197,Z2197⟩,⟨(R Z2990 u42 42),(R Z7107 u92 92),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z590,Z3976,Z590,Z590⟩,⟨Z1519,(R Z5148 u78 78),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6542 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,(R Z7251 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R Z7576 u92 92),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4316,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1828,Z5420,Z1828,Z1828⟩,⟨(R (R Z2672 u20 20) u60 60),(R Z6843 u108 108),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z238 65),Z3596,(R (R Z7681 u92 92) u108 108),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4741,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z1974 u104 104),Z5810,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2840 127),Z6997,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3763,(R (R Z7776 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1355,Z5001,Z1355,Z1355⟩,⟨(R Z2264 u42 42),(R (R Z6216 u82 82) u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u106 Z3010 106),Z7134,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4058 u22 22) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5314 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6584 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3220,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z7596,(R u1 Z92 1)⟩,⟨Z917,Z4446,Z917,Z917⟩,⟨Z1871,Z5528,Z1871,Z1871⟩,⟨(R u124 (R u84 Z2693 84) 124),(R Z6889 u92 92),(R u124 (R u84 Z2693 84) 124),(R u124 (R u84 Z2693 84) 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3641,Z7702,(R (R Z297 u78 78) u86 86)⟩,⟨Z1264,(R (R Z4798 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2083,Z5992,Z2083,Z2083⟩,⟨Z2886,(R (R Z7021 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u106 Z500 106),Z3817,(R Z7810 u108 108),(R u106 Z500 106)⟩,⟨(R (R Z1416 u20 20) u60 60),Z5044,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2339,(R Z6404 u92 92),Z2339,Z2339⟩,⟨(R u124 Z3099 124),(R (R Z7190 u82 82) u92 92),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z691,(R (R (R Z4126 u22 22) u78 78) u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5335 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z7320 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z159,Z3498,Z7630,Z159⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4576,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1913,Z5580,Z1913,Z1913⟩,⟨(R u113 Z2744 113),(R Z6915 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3683,Z7728,(R u79 Z341 79)⟩,⟨Z1293,(R Z4917 u78 78),Z1293,Z1293⟩,⟨(R u106 Z2171 106),(R (R Z6075 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2932 49),Z7058,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3866,(R (R Z7832 u40 40) u104 104),(R u79 Z551 79)⟩,⟨Z1490,(R (R (R Z5083 u22 22) u78 78) u86 86),Z1490,Z1490⟩,⟨Z2368,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2368,Z2368⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4254 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u106 Z1753 106),(R (R Z5359 u22 22) u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2549 49),(R Z6731 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R (R Z7363 u40 40) u104 104),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3273 63),(R (R Z7382 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R (R Z4260 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,(R (R Z5365 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u113 Z2570 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3506,(R Z7639 u92 92),(R Z167 u20 20)⟩,⟨(R Z1045 u22 22),Z4602,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1922,Z5659,Z1922,Z1922⟩,⟨Z2764,Z6960,Z2764,Z2764⟩⟩,⟨⟨Z353,Z3699,(R Z7736 u108 108),Z353⟩,⟨Z1298,(R (R Z4940 u22 22) u86 86),Z1298,Z1298⟩,⟨(R u106 Z2182 106),(R Z6104 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2952 113),Z7076,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z565,Z3876,Z565,Z565⟩,⟨Z1499,(R Z5104 u78 78),Z1499,Z1499⟩,⟨Z2376,(R (R Z6476 u92 92) u108 108),Z2376,Z2376⟩,⟨(R u127 Z3165 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,Z7478,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R (R Z4292 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1812,(R (R Z5394 u22 22) u86 86),Z1812,Z1812⟩,⟨(R u113 Z2624 113),(R Z6818 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3572,(R Z7659 u92 92),(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),Z4700,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1957,Z5760,Z1957,Z1957⟩,⟨(R Z2804 u86 86),Z6984,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3742,Z7758,(R u1 Z414 1)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4969,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2229,(R Z6172 u82 82),Z2229,Z2229⟩,⟨(R u106 Z2997 106),(R Z7115 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z613 u108 108),Z4000,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1533,(R Z5160 u78 78),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3202,(R Z7256 u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3394,(R Z7583 u108 108),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4376,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1844 u40 40),Z5509,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u124 Z2681 124),(R (R Z6863 u40 40) u104 104),(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨Z258,Z3615,Z7689,Z258⟩,⟨(R u88 Z1228 88),(R Z4767 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1990,Z5859,Z1990,Z1990⟩,⟨(R u127 Z2850 127),Z7008,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z470,Z3773,Z7786,Z470⟩,⟨Z1366,Z5009,Z1366,Z1366⟩,⟨Z2304,Z6256,Z2304,Z2304⟩,⟨(R u63 Z3037 63),Z7146,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4086,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5321 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3460,Z7604,(R u65 Z117 65)⟩,⟨(R Z939 u20 20),Z4476,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1892,Z5542,Z1892,Z1892⟩,⟨(R u49 Z2713 49),(R Z6896 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3649,Z7710,(R u15 Z308 15)⟩,⟨Z1280,Z4855,Z1280,Z1280⟩,⟨(R Z2108 u42 42),Z6006,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2900 88),Z7032,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z513 15),Z3830,(R (R Z7821 u40 40) u104 104),(R u15 Z513 15)⟩,⟨Z1447,Z5053,Z1447,Z1447⟩,⟨Z2347,(R (R Z6423 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u124 (R (R Z3121 u92 92) u108 108) 124),(R Z7217 u82 82),(R u124 (R (R Z3121 u92 92) u108 108) 124),(R u124 (R (R Z3121 u92 92) u108 108) 124)⟩⟩,⟨⟨Z696,(R Z4152 u78 78),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5341 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z6670,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),(R (R (R Z7336 u40 40) u92 92) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3293 127),(R Z7423 u92 92),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R (R Z4272 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,(R (R Z5372 u22 22) u86 86),Z1786,Z1786⟩,⟨Z2594,(R Z6755 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z176,Z3524,(R Z7643 u92 92),Z176⟩,⟨Z1063,Z4612,Z1063,Z1063⟩,⟨Z1930,Z5708,Z1930,Z1930⟩,⟨(R Z2778 u22 22),Z6970,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3706,Z7742,(R (R Z376 u24 24) u40 40)⟩,⟨Z1302,(R (R Z4944 u22 22) u86 86),Z1302,Z1302⟩,⟨(R (R u106 Z2186 106) u108 108),Z6126,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u113 Z2958 113),Z7098,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,⟨Z1504,(R Z5111 u78 78),Z1504,Z1504⟩,⟨Z2382,Z6494,Z2382,Z2382⟩,⟨Z3182,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z7569 u92 92),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R (R Z4299 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R (R Z5408 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R Z6826 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3585,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),Z4720,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1967,Z5778,Z1967,Z1967⟩,⟨(R u63 Z2811 63),Z6990,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z429,Z3749,(R Z7762 u108 108),Z429⟩,⟨(R Z1339 u82 82),Z4974,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2240 u108 108),(R Z6194 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R u106 Z3003 106) 124),Z7122,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4020,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R Z1549 u78 78),(R Z5168 u78 78),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2477,Z6554,Z2477,Z2477⟩,⟨Z3210,(R Z7262 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,Z7588,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4400,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨(R u84 Z2686 84),(R (R Z6867 u40 40) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R Z270 u22 22),Z3619,Z7693,(R Z270 u22 22)⟩,⟨Z1248,(R (R Z4787 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2015,Z5960,Z2015,Z2015⟩,⟨Z2870,Z7012,Z2870,Z2870⟩⟩,⟨⟨(R Z482 u42 42),Z3797,(R (R Z7799 u40 40) u104 104),(R Z482 u42 42)⟩,⟨(R Z1390 u92 92),Z5017,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2317,Z6292,Z2317,Z2317⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7156 u40 40) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z679,Z4100,Z679,Z679⟩,⟨(R Z1630 u24 24),(R (R Z5327 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2524 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,(R (R Z7285 u82 82) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R (R Z7614 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u84 Z950 84),Z4512,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,Z5550,Z1897,Z1897⟩,⟨(R u113 Z2727 113),(R Z6906 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3665,(R (R Z7715 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1286,Z4897,Z1286,Z1286⟩,⟨(R u106 Z2115 106),Z6026,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2914 49),(R Z7044 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3843,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u15 Z524 15)⟩,⟨Z1470,(R (R (R Z5075 u22 22) u78 78) u86 86),Z1470,Z1470⟩,⟨Z2352,Z6434,Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z7221 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4170 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1734 u42 42),(R (R Z5347 u22 22) u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2542 49),Z6710,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3253 127),(R (R Z7346 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u124 Z3297 124) 127),(R Z7428 u92 92),(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R (R Z4276 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,(R (R Z5378 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6763 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3542,(R (R Z7647 u92 92) u108 108),(R u84 Z183 84)⟩,⟨(R Z1070 u86 86),Z4636,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1934,Z5716,Z1934,Z1934⟩,⟨Z2790,(R Z6974 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u88 Z382 88),Z3725,(R (R Z7748 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1306,(R (R Z4949 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2191,(R (R Z6141 u40 40) u104 104),Z2191,Z2191⟩,⟨(R Z2987 u60 60),(R Z7102 u108 108),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z585,Z3886,Z585,Z585⟩,⟨Z1512,(R Z5134 u78 78),Z1512,Z1512⟩,⟨(R u106 Z2391 106),Z6530,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3194,(R Z7248 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R (R Z7573 u92 92) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z790 79),(R (R Z4303 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1822,(R (R Z5414 u22 22) u86 86),Z1822,Z1822⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z6834 u108 108),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z232 65)⟩,⟨Z1181,Z4737,Z1181,Z1181⟩,⟨(R Z1971 u104 104),Z5785,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6994 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3760,(R (R Z7769 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1345,Z4985,Z1345,Z1345⟩,⟨Z2251,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2251,Z2251⟩,⟨(R u124 (R u106 Z3007 106) 124),(R (R Z7130 u40 40) u104 104),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u15 Z621 15),Z4048,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R Z5186 u78 78),Z1553,Z1553⟩,⟨(R (R Z2502 u104 104) u108 108),Z6568,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3215,(R Z7266 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,(R Z7592 u108 108),(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4420,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1868 u108 108),Z5522,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2690 124),(R Z6884 u82 82),(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3635,Z7697,(R (R Z294 u78 78) u86 86)⟩,⟨Z1259,(R (R Z4793 u22 22) u86 86),Z1259,Z1259⟩,⟨(R Z2027 u104 104),(R Z5984 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7018 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z488,Z3813,Z7806,Z488⟩,⟨Z1397,Z5025,Z1397,Z1397⟩,⟨Z2327,(R (R Z6323 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4112,Z688,Z688⟩,⟨(R Z1655 u92 92),(R (R Z5331 u22 22) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2528 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),(R Z7291 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z146,Z3493,(R Z7623 u108 108),Z146⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4560,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1905,Z5565,Z1905,Z1905⟩,⟨(R u113 Z2738 113),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3677,(R Z7725 u108 108),(R u79 Z334 79)⟩,⟨Z1290,(R Z4909 u78 78),Z1290,Z1290⟩,⟨(R u106 Z2168 106),Z6059,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2927 49),(R Z7050 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3854,(R (R Z7829 u40 40) u104 104),(R u79 Z544 79)⟩,⟨Z1480,(R (R (R Z5079 u22 22) u78 78) u86 86),Z1480,Z1480⟩,⟨Z2362,(R Z6456 u92 92),Z2362,Z2362⟩,⟨(R u63 Z3140 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4180 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1749 106),(R (R Z5352 u22 22) u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2546 49),Z6721,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R (R Z7355 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,Z7451,(R u65 Z24 65)⟩,⟨Z758,(R (R Z4280 u22 22) u86 86),Z758,Z758⟩,⟨Z1799,(R (R Z5385 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z6808,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3557,(R Z7652 u92 92),(R u84 Z187 84)⟩,⟨Z1075,Z4684,Z1075,Z1075⟩,⟨Z1944,Z5739,Z1944,Z1944⟩,⟨Z2800,(R Z6980 u92 92),Z2800,Z2800⟩⟩,⟨⟨(R u88 Z396 88),Z3735,(R (R Z7752 u40 40) u104 104),(R u88 Z396 88)⟩,⟨Z1320,Z4958,Z1320,Z1320⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨(R (R Z2991 u42 42) u60 60),(R Z7108 u92 92),(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨Z591,(R Z3980 u78 78),Z591,Z591⟩,⟨(R Z1522 u22 22),(R Z5151 u78 78),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,(R (R Z7252 u82 82) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3375,(R Z7577 u92 92),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),Z4332,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1832,Z5442,Z1832,Z1832⟩,⟨(R (R Z2673 u20 20) u60 60),Z6846,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3601,(R Z7684 u92 92),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),Z4745,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1975,Z5813,Z1975,Z1975⟩,⟨(R u127 Z2841 127),Z6999,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3764,(R (R (R Z7777 u40 40) u104 104) u108 108),Z455⟩,⟨Z1356,Z5002,Z1356,Z1356⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z6222 u82 82),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3018,Z7136,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4059 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5315 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3452,Z7597,(R u1 Z103 1)⟩,⟨Z934,Z4448,Z934,Z934⟩,⟨Z1873,Z5531,Z1873,Z1873⟩,⟨Z2700,Z6891,Z2700,Z2700⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3642,Z7704,(R (R Z298 u78 78) u86 86)⟩,⟨Z1265,Z4813,Z1265,Z1265⟩,⟨Z2099,Z5996,Z2099,Z2099⟩,⟨(R u88 Z2889 88),Z7025,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u106 Z501 106),Z3823,Z7813,(R u106 Z501 106)⟩,⟨(R Z1417 u60 60),Z5046,(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨Z2342,Z6406,Z2342,Z2342⟩,⟨(R u124 Z3108 124),(R Z7193 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z692,(R (R (R Z4127 u22 22) u78 78) u86 86),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5336 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3242 63),Z7321,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3500,(R Z7633 u92 92),(R Z162 u20 20)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4580,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1917,Z5583,Z1917,Z1917⟩,⟨(R u113 Z2745 113),(R Z6916 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3684,Z7729,(R u79 Z343 79)⟩,⟨Z1294,(R Z4920 u78 78),Z1294,Z1294⟩,⟨(R u106 Z2172 106),(R (R Z6076 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2940 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3868,(R Z7833 u108 108),(R u79 Z555 79)⟩,⟨Z1494,(R (R (R Z5084 u22 22) u78 78) u86 86),Z1494,Z1494⟩,⟨(R Z2369 u42 42),(R (R (R Z6468 u40 40) u92 92) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4255 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z1755 106),(R (R Z5360 u22 22) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2550 49),Z6735,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3266 63),Z7368,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32347 ok32347)
