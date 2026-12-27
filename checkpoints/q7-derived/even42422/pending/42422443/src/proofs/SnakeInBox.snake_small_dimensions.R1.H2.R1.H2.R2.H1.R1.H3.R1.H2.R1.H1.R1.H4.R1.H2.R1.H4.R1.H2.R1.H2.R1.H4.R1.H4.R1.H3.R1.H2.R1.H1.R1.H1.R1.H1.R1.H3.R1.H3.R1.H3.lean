import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457287) (lf 12617121852) (lf 57349)) (node (lf 270351) (lf 1008885487810838544) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 131956428636256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6778560549) (lf 909804095509233676) (lf 6778560549) (lf 6778560549))) (node (node (lf 13745036271621) (lf 3326259) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 9298239956233342550032) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717199) (lf 666607518017028104) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590604) (lf 107762072190996) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688721) (lf 981870486714155036) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330785989) (lf 630578717843881992) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 120957285662756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5838921751) (lf 11678277678) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 8265042160611307880494) (lf 68723570860061) (lf 68723570860061)) (node (lf 51132995575837) (lf 801715505831755784) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658288700) (lf 11945787440) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597575) (lf 3522833) (lf 9002920942854914785348) (lf 1597575)) (node (lf 2214830097) (lf 95667175669776) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 7822347338732888768584) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 8117450174931155845132) (lf 16040911047) (lf 16040911047))) (node (node (lf 756683911430455428) (lf 3260741) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12416524453) (lf 12214255640) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434513) (lf 882786897200971796) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 129752305074196) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429028706310520840) (lf 3375481) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 837769598262853778) (lf 102265856147496) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 7305577260705321746440) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 801731998506172454) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 17181409464) (lf 123157516910646) (lf 17181409464) (lf 17181409464)) (node (lf 1135028616763703452) (lf 882780299124572168) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345131196) (lf 1062957271447273520) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 13288210502) (lf 4630683653)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 1080977167783411788) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712081609) (lf 129751768203276) (lf 16712081609) (lf 16712081609))) (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 15906201765) (lf 963880277192015896) (lf 15906201765) (lf 15906201765)) (node (lf 47834460741651) (lf 990885382885965866) (lf 47834460741651) (lf 47834460741651)) (node (lf 13577380161132323012656) (lf 11006246948) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5570453523) (lf 3408255) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277862) (lf 7822320299542938452008) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733439179) (lf 8117306057544056471560) (lf 121510733439179) (lf 121510733439179)) (node (lf 1693419988264583224) (lf 909818389563260966) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 116561655005256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12987084341976450596896) (lf 1098953083654373384) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 16375513136) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764852231) (lf 3195179) (lf 1062964968028782672) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 1116971880478769168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 8265105228598277226574) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 91269397528596) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 3391835) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060971) (lf 783712102170083356) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605361377491) (lf 14966931530) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 882795692287361060) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981044251920580612) (lf 123156241842200) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 67624059232307) (lf 8265105207707556298792) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555817037) (lf 765686708812726280) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599027) (lf 1062942977795948586) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 1008922875703066708) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359175) (lf 131955220676686) (lf 56629748359175) (lf 56629748359175)) (node (lf 1876131) (lf 7231862344203410636812) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 108863999754296) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 90119) (lf 3260681) (lf 115461338054716) (lf 90119)) (node (lf 86441664369572614215221262) (lf 85771570872336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646665) (lf 138554572243056) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 1062926485121531916) (lf 1876133) (lf 1876133))) (node (node (lf 40134926016521) (lf 3506487) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 1008892084880637976) (lf 31339370061861) (lf 31339370061861)) (node (lf 1071978770998050958) (lf 909801897895477256) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980484331) (lf 108861583835156) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 11216124826914795094032) (lf 1134992876326453276) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117112149942421) (lf 630578719991365640) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 9003074047650059616292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642887) (lf 12214255651) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 1008901980485681198) (lf 12685107357) (lf 12685107357)) (node (lf 123709890978005) (lf 6936804508817045258248) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245789) (lf 891813885987192880) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1335443) (lf 3326229) (lf 1098986069003206724) (lf 1335443)) (node (lf 6509830161) (lf 9150368766067990708240) (lf 6509830161) (lf 6509830161)) (node (lf 50032947060747) (lf 8265096218100487585864) (lf 50032947060747) (lf 50032947060747)) (node (lf 16712081639) (lf 108861046964236) (lf 16712081639) (lf 16712081639))) (node (node (lf 900812294115631238) (lf 3211591) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1400875) (lf 13825064984) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 90166329212964) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943823) (lf 747687701318516772) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 3506553) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 8707529810309797806088) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130791) (lf 101166210285606) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 14362894422) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 109963645616186) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 7453376393276635529224) (lf 778331) (lf 778331)) (node (lf 9445872510601273245884) (lf 13556596784) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074084997) (lf 3227941) (lf 115462009143366) (lf 11074084997)) (node (lf 1315073083908046852) (lf 7600959357463881646096) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 44535388921925) (lf 1080980466318344268) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664420122824) (lf 6125057704176870785044) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 12684927117) (lf 1008926169741606936) (lf 12684927117) (lf 12684927117)) (node (lf 63228026216531) (lf 129749620613168) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 6936777502612443775012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161191059) (lf 756683906732064784) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 9150485872852442087464) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 6936723444023752441864) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554745) (lf 11140726822) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143888187405) (lf 927843788759089210) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 131954818023496) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564941984) (lf 129751499767816) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 107764085456946) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 1062970465587003472) (lf 10134560903)) (node (lf 100616656707719) (lf 8855364976076177129488) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625468997) (lf 8265123246295321624660) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250187) (lf 81369229557780) (lf 16846250187) (lf 16846250187))) (node (node (lf 702640716170477700) (lf 3375457) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 10469605404) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206034056095482002) (lf 1826896) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 9002893903664964468772) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771907383428) (lf 10469531676) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124557991190806554) (lf 9150666016837537234984) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725718605909) (lf 828737101985349640) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 7453367404769078444074) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 1008923977362178134) (lf 121506840682645) (lf 121506840682645)) (node (lf 98530627489893313900199942) (lf 123159530176596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990891) (lf 6272640659568023879692) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 12348686392) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 7453376426261984362564) (lf 1106053)) (node (lf 1826977) (lf 7379454313390888255504) (lf 1826977) (lf 1826977)) (node (lf 44535120437257) (lf 8855401025763917086774) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 7453313345080875483148) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869319544422404) (lf 3440955) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 89462576903014139050622984) (lf 92364077334552) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 53331750412365) (lf 990866691188293640) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 945837291111841812) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 63225878470707) (lf 8265105201110486532124) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206549) (lf 9002641686692668473352) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 882796790993518630) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 31337759301653) (lf 13423108168) (lf 31337759301653) (lf 31337759301653)) (node (lf 2072765) (lf 9150666020136072118318) (lf 2072765) (lf 2072765)) (node (lf 139103053766813) (lf 101164197019656) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 1062950674377408560) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3522841) (lf 120959433146436) (lf 872488965)) (node (lf 1319057) (lf 9664299024) (lf 1319057) (lf 1319057)) (node (lf 99740291179273090748661770) (lf 8265105225299742343240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999657) (lf 8707773006888699510796) (lf 16711999657) (lf 16711999657))) (node (node (lf 5033271307) (lf 3424585) (lf 5033271307) (lf 5033271307)) (node (lf 12550791339) (lf 15033171992) (lf 12550791339) (lf 12550791339)) (node (lf 53331750363153) (lf 14966620196) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040714415) (lf 8117315080136474017828) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170764) (lf 3375485) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730988573316399126) (lf 131952670539816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553951382) (lf 6567779555349635563528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 7453367402570055188518) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 15033983072) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 117660227125306) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 909801896888844296) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 655408) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 990902974870585418) (lf 13221601413)) (node (lf 11342749829) (lf 8265042144118633463824) (lf 11342749829) (lf 11342749829)) (node (lf 51132458688581) (lf 1080983764853276748) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117024664419893416) (lf 738671708118220820) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 42333143965709) (lf 3227987) (lf 42333143965709) (lf 42333143965709)) (node (lf 103365502861452) (lf 1117024657037197336) (lf 103365502861452) (lf 103365502861452)) (node (lf 102158438020455122562727954) (lf 990899676537126980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 828752496758816804) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 13087408144) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 1008898681950797864) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407790235) (lf 91268592222216) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114361) (lf 9002956955159259398182) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569869) (lf 1008916278633300040) (lf 51131384569869) (lf 51131384569869)) (node (lf 8412670170696942895236) (lf 14227767372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 6051198665889813790732) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 120958225186866) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 129756465823826) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 8265105194513416765456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 8855446079352376918102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 801722102901522452) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3490145) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 119857237147676) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995624981) (lf 14967079004) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867109) (lf 8117477209723059650596) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 954848892909928580) (lf 11274616867) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393259) (lf 11677564974) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 74772159791112) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 909820588586516522) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 1135030262339436640) (lf 121508719730837) (lf 121508719730837)) (node (lf 118211393167559) (lf 123159664394326) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990819) (lf 7453232280287582666764) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 129754720993336) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 909834882237677636) (lf 1597573)) (node (lf 1826959) (lf 8264898028930557345808) (lf 1826959) (lf 1826959)) (node (lf 13490512009) (lf 981894675969966152) (lf 13490512009) (lf 13490512009)) (node (lf 1958119) (lf 846753701128798220) (lf 1958119) (lf 1958119))) (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168335497) (lf 900815587817930776) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434569) (lf 14966423564) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 115458653700116) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 95668786282536) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269653364884) (lf 666607514862911496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147507) (lf 1062940778772693030) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330428900450345598996) (lf 1597516) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 113261912113206) (lf 516143) (lf 516143)) (node (lf 139103053717661) (lf 846751502105542664) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 107757508788272) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 9003002007648207601732) (lf 1409392645)) (node (lf 319523) (lf 119856431841296) (lf 319523) (lf 319523)) (node (lf 120410416439435) (lf 9150593976835685220424) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175112361) (lf 1062926485121794060) (lf 16175112361) (lf 16175112361))) (node (node (lf 11476770955) (lf 3260747) (lf 11476770955) (lf 11476770955)) (node (lf 15772115115) (lf 900819985864507416) (lf 15772115115) (lf 15772115115)) (node (lf 101553310987325458780586000) (lf 882796792805621798) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129722499121) (lf 801730896981262372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 819747496258879528) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 7305649318299359805448) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 8707745999584586399782) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 16643981347) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 136351925076026) (lf 1728707) (lf 1728707)) (node (lf 12987084341976450695248) (lf 945830694042075144) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105591) (lf 14093533232) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7231862348606289805445) (lf 3375401) (lf 129755928952906) (lf 7231862348606289805445)) (node (lf 30239724216359) (lf 954842291477512208) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 1135030259721961548) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742763) (lf 6789149498030877360148) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474236461060) (lf 3359063) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129754989887628) (lf 7895963154052764991516) (lf 129754989887628) (lf 129754989887628)) (node (lf 118211795902611) (lf 13288333382) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 846766895268331556) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496403) (lf 1080953530431176720) (lf 15944596496403) (lf 15944596496403)) (node (lf 136351858475176) (lf 7822347321140702724136) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029609626) (lf 765686706665242632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 909820588183650346) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 131952334995532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 16107044940) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 666609716033650700) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 882806687403638840) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 134155183489116) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 8855446040869469945872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 9150666047623862812768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792429645) (lf 103364025614356) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 130853629116558) (lf 138548935098396) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327672045637) (lf 1062970465587028060) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272316500) (lf 990882084149657636) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1677910023) (lf 900812295390167080) (lf 1677910023) (lf 1677910023)) (node (lf 1126003273486450842) (lf 131953073193006) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725987057741) (lf 1098953083654111240) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366077) (lf 120957688315946) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939724) (lf 819734300642705424) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118210990497927) (lf 123159932829786) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 9002758782482003574796) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 107764756545596) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3178761) (lf 990895278289190972) (lf 90117)) (node (lf 221207) (lf 1080943082922508304) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 136354475212896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941733) (lf 76971183046668) (lf 1941733) (lf 1941733))) (node (node (lf 22541666164741) (lf 3359031) (lf 22541666164741) (lf 22541666164741)) (node (lf 31339370061863) (lf 10469212184) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532684431) (lf 738665112055087112) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358860) (lf 8117450179329202356244) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892722831) (lf 3260781) (lf 13892722831) (lf 13892722831)) (node (lf 62125695639569) (lf 1008892084881031196) (lf 62125695639569) (lf 62125695639569)) (node (lf 134705007206611) (lf 6567671468958578475016) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 129753378816036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 11677491246) (lf 12282159251) (lf 12282159251)) (node (lf 1548475) (lf 8855337970971087274030) (lf 1548475) (lf 1548475)) (node (lf 68725718556701) (lf 97865662087176) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 1062947375842476080) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1204363) (lf 3178773) (lf 13153992772) (lf 1204363)) (node (lf 6509830173) (lf 7379481334988652527632) (lf 6509830173) (lf 6509830173)) (node (lf 58829174317131) (lf 8265069196502723313736) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3293509) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11342749833) (lf 12482723864) (lf 11342749833) (lf 11342749833)) (node (lf 53331750395977) (lf 945837291984273428) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 134150351650836) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072140) (lf 3408249) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620322978) (lf 109962437656616) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248672278) (lf 7453151213295266594824) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798647) (lf 7231952430489609371686) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378251) (lf 14228676692) (lf 1946378251) (lf 1946378251)) (node (lf 140750106329248) (lf 131953610063926) (lf 140750106329248) (lf 140750106329248)) (node (lf 1135030266232471708) (lf 107761266884616) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513900345000124) (lf 1098986069003108400) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 990900775847329862) (lf 4630814725)) (node (lf 1400995) (lf 819734302119346192) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 1135020364117164108) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712081577) (lf 134149814779916) (lf 16712081577) (lf 16712081577))) (node (node (lf 13624369291) (lf 3408207) (lf 13624369291) (lf 13624369291)) (node (lf 12684976269) (lf 1080973869248479256) (lf 12684976269) (lf 12684976269)) (node (lf 63228026200147) (lf 1062942977796333610) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132188794928) (lf 990882084149395492) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 7896107275837910876200) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139091) (lf 8707601867903835865096) (lf 138003542139091) (lf 138003542139091)) (node (lf 1693423836756623416) (lf 111061815083046) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 15944730714125) (lf 16913031292) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 117661166649416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668572) (lf 115457848393736) (lf 140752589668572) (lf 140752589668572)) (node (lf 2023663) (lf 1062970465587003440) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 14764703824) (lf 4765048839)) (node (lf 100617059377319) (lf 1134986279256686608) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625501773) (lf 8265123242996786741326) (lf 59929625501773) (lf 59929625501773)) (node (lf 15906726059) (lf 9002758786880050085908) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731940485) (lf 3490139) (lf 9731940485) (lf 9731940485)) (node (lf 26941189316623) (lf 100066027552796) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605361344659) (lf 1062960569982378058) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 107763145932836) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 756694358065217564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 67623924949019) (lf 8265123222106065813544) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057755) (lf 93467615510536) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 1098971775351783466) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 1008922877850550356) (lf 121508719730843) (lf 121508719730843)) (node (lf 56630687948871) (lf 136353267253326) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925351) (lf 7453223273088327909388) (lf 1925351) (lf 1925351)) (node (lf 2105593) (lf 909828285167910968) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 120958896275516) (lf 155655)) (node (lf 1319067) (lf 6420223621556246741008) (lf 1319067) (lf 1319067)) (node (lf 44535120453701) (lf 138555109113976) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 6936804511016068513804) (lf 16443613413) (lf 16443613413))) (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 1134992876326060056) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998018190) (lf 945830694914506760) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104396091621) (lf 909808493958610964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 3408241) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862660448272) (lf 8043735265026314502172) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 134704470319253) (lf 76974940848136) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618513108) (lf 765703201487142950) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 1080959575597350958) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218715) (lf 7231952413996934955016) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245757) (lf 909828284765110320) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1597587) (lf 3408153) (lf 115461874925636) (lf 1597587)) (node (lf 10805813393) (lf 100065222246416) (lf 10805813393) (lf 10805813393)) (node (lf 58829979607051) (lf 8855392028460266979400) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175128777) (lf 909804095912099852) (lf 16175128777) (lf 16175128777))) (node (node (lf 900812294115631236) (lf 3227975) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 58827831894059) (lf 14227767320) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750395921) (lf 909817291058266148) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943791) (lf 6789149506826970382372) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 3539321) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772796967) (lf 117659019165736) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 9002677715489687502856) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 8707691956389057855526) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127819) (lf 14631329882) (lf 6107127819) (lf 6107127819)) (node (lf 565315) (lf 12482871354) (lf 565315) (lf 565315)) (node (lf 778327) (lf 108860778528776) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 990902974870536240) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 120959567364166) (lf 13221568645)) (node (lf 1315106069458231330) (lf 7822320286348798918672) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 51132727140427) (lf 1135023662652096588) (lf 51132727140427) (lf 51132727140427)) (node (lf 1117024664420122792) (lf 738671705970737172) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 15944059559947) (lf 3211601) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349221) (lf 1135026961187029016) (lf 15906349221) (lf 15906349221)) (node (lf 50033618214931) (lf 11946156082) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 801730898994544676) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 9663963152) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 9298059825442386935848) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139035) (lf 7231871349203642138632) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130745) (lf 990883183661285414) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537050976269) (lf 1008908582051905594) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026937276696404162) (lf 136352864600136) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140752589668512) (lf 134149546344456) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 945853783786258482) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 1098999263142838352) (lf 11208302727)) (node (lf 100617059360903) (lf 8265096187314162008080) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 8855446078252865290324) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250155) (lf 9932505108) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 113260167282716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 14093639762) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 108862657576996) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 954870333855924252) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 100067235512366) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 846751500763267080) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 882798990822244394) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 1008926174237950042) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 131955623329876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 6789149493632830849036) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 1062950674377605176) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 891820483728162884) (lf 1138821)) (node (lf 1269911) (lf 756683907336044560) (lf 1269911) (lf 1269911)) (node (lf 1477224663142137864) (lf 900822185156345914) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16443547813) (lf 828739302619283468) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209030) (lf 3506491) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10920724715757726105608) (lf 954855485616750616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 62127843434573) (lf 1062924286098661384) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399416036) (lf 9932767252) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175854093) (lf 3506545) (lf 26939175854093) (lf 26939175854093)) (node (lf 11289920815357227327522) (lf 8265123215508996046876) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 134704470204565) (lf 6051198663690790535176) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 91264834207782) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759285257) (lf 13423370312) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091037) (lf 102266795671606) (lf 16980091037) (lf 16980091037)) (node (lf 139103322218709) (lf 8707691939896383438856) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719037) (lf 103359462211632) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 129755526299716) (lf 1409359877)) (node (lf 15100813457) (lf 113259361976336) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 8265123239698251857992) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15503794345) (lf 9002920912068589207564) (lf 15503794345) (lf 15503794345))) (node (node (lf 5033517067) (lf 3162443) (lf 5033517067) (lf 5033517067)) (node (lf 11745452171) (lf 16107044888) (lf 11745452171) (lf 11745452171)) (node (lf 62127843385361) (lf 1062939679261450276) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 8707610890496253411364) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170760) (lf 3391869) (lf 87970662170760) (lf 87970662170760)) (node (lf 101717107957927) (lf 136350717116456) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 6789140484234552836104) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 882796791798988838) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 16107044899) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 119859250413626) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 111059801817096) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 120952453726256) (lf 974959) (lf 974959)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 1062960569982255178) (lf 11074183301)) (node (lf 15369314469) (lf 8855337954478412857360) (lf 15369314469) (lf 15369314469)) (node (lf 59928551710789) (lf 1135026961187029068) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664285675688) (lf 90169885884436) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 9887797105876965343236) (lf 3277139) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129754989936804) (lf 92369446043676) (lf 129754989936804) (lf 129754989936804)) (node (lf 102158438020456222074355730) (lf 1062957271447494724) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896947) (lf 101166076067876) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161436819) (lf 89619861962768) (lf 14161436819) (lf 14161436819)) (node (lf 12416639145) (lf 1080956277062467624) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 8117315064743311228936) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018041) (lf 120957419880486) (lf 17249018041) (lf 17249018041))) (node (node (lf 85835946946058649289785356) (lf 116561319460940) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026937276495052932) (lf 14362001484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876647) (lf 6124985642184786214924) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 129754318340146) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3309873) (lf 134154512400466) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 8265123208911926280208) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114897932) (lf 9298167937122211463254) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930667) (lf 97866467393556) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3514795) (lf 5301739535) (lf 5301739535)) (node (lf 96218677297294) (lf 123155772080156) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135158341) (lf 15838576735) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 8707773020082839044132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558702747780) (lf 11275624488) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393243) (lf 116559910174766) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767885) (lf 9127198728) (lf 53332555767885) (lf 53332555767885)) (node (lf 9298289549712696230074) (lf 11409162282) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 702640708586242064) (lf 121508719730829) (lf 121508719730829)) (node (lf 127007486189767) (lf 131955757547606) (lf 127007486189767) (lf 127007486189767)) (node (lf 8929278100447367282850) (lf 747674509326467084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 134152767569976) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 111063828348996) (lf 1138823)) (node (lf 999887088542466190) (lf 8855193839290336739344) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13490495625) (lf 1008916274136842312) (lf 13490495625) (lf 13490495625)) (node (lf 2023655) (lf 7453367388276404027404) (lf 2023655) (lf 2023655))) (node (node (lf 110512261111943) (lf 3178821) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524455) (lf 1008901980485435416) (lf 12416524455) (lf 12416524455)) (node (lf 44535523123217) (lf 1062926485121916940) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210991) (lf 8117513229723985657876) (lf 7584210991) (lf 7584210991))) (node (node (lf 44533509398541) (lf 3309941) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 8264925063722461151272) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 6567707497755597504520) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147495) (lf 1098969576328527910) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428896601853558792) (lf 13825064995) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685090977) (lf 116560447045686) (lf 12685090977) (lf 12685090977)) (node (lf 1135030266232520916) (lf 103363220307976) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 945863679390810160) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 9003074065242245660740) (lf 2483134469)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 129206509461643) (lf 9298167929425630068808) (lf 129206509461643) (lf 129206509461643)) (node (lf 16711983305) (lf 1098955282677628940) (lf 16711983305) (lf 16711983305))) (node (node (lf 13624254603) (lf 3293515) (lf 13624254603) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 1080963973643681816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901283135817486237712) (lf 990883183862710310) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577380161132323242064) (lf 828752495148138532) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570207763) (lf 3539325) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 8264961092519480180776) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626206978131) (lf 7453223270889304653832) (lf 67626206978131) (lf 67626206978131)) (node (lf 2039929) (lf 9002893904764476096550) (lf 2039929) (lf 2039929))) (node (node (lf 14698111115) (lf 16644333688) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 138550948364346) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 9127460872) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105583) (lf 990907372917112880) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1105927) (lf 3408169) (lf 8707854105766852788298) (lf 1105927)) (node (lf 56628003266567) (lf 981863889644388368) (lf 56628003266567) (lf 56628003266567)) (node (lf 59928551710733) (lf 1117024657037197388) (lf 59928551710733) (lf 59928551710733)) (node (lf 7181262891) (lf 7231871355800711905300) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720907) (lf 3424599) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 8264898035527627112476) (lf 1433647) (lf 1433647)) (node (lf 133605361361107) (lf 990900776048754758) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 103365099356196) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074131) (lf 286744) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 8265069178910537269288) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 6567806576947399835656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 93463857463338) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 1008919577168183374) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 43435608825863) (lf 16643981388) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925349) (lf 81373255860236) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 107764488110136) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122313) (lf 3227955) (lf 134156257230956) (lf 1122313)) (node (lf 1384489) (lf 9150593946049359642640) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 9298240000213807661152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824881924623630630988) (lf 7453367392674450538516) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81605370723237347941498886) (lf 3309923) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071952929991475342) (lf 7822320292945868685340) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51132995510293) (lf 5460866824533992112136) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 1062939679261327396) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691192343) (lf 1008898686447255592) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486385306) (lf 136351119769646) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 53332555702301) (lf 6936777487219280986120) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329235005) (lf 129753781469226) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 900799095143333904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023109831) (lf 131956025983066) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 765688907835981836) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 8117450201319434911804) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3211529) (lf 1062952873400860732) (lf 155653)) (node (lf 221199) (lf 1116971880478343184) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 138553498501216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007269) (lf 9395634188) (lf 2007269) (lf 2007269))) (node (node (lf 22541666230281) (lf 3408183) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 85767007469592) (lf 26940786663433) (lf 26940786663433)) (node (lf 1071978770998051014) (lf 1004392885984198664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091627) (lf 8707745989688981749780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3309933) (lf 11745222795) (lf 11745222795)) (node (lf 1369121227842846736) (lf 1080949679992700956) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510330785941) (lf 6789032397843495747592) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 134151425392676) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642899) (lf 13087653934) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 9150485876150976970798) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 8707664918298619166728) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 846777889042399280) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335435) (lf 3277077) (lf 990899676335702084) (lf 1335435)) (node (lf 2214797329) (lf 7600842263873569800208) (lf 2214797329) (lf 2214797329)) (node (lf 43435877294091) (lf 9298086864632337252424) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577781927) (lf 9002893890470824935436) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416524425) (lf 13422362648) (lf 12416524425) (lf 12416524425)) (node (lf 62127843418185) (lf 9932890132) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194319) (lf 8707854076080038838292) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072136) (lf 3424633) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089971177395601554) (lf 11274911784) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248573974) (lf 666607517010395144) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 7453313359374526644262) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 14362632278) (lf 3959660571) (lf 3959660571)) (node (lf 17181409440) (lf 136351656640566) (lf 17181409440) (lf 17181409440)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 13288128560) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9463472261) (lf 3178789) (lf 1062958370958999622) (lf 9463472261)) (node (lf 1466531) (lf 8264961079325340647440) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 981901273039798348) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16174882985) (lf 8707854071681992327180) (lf 16174882985) (lf 16174882985))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 15906349227) (lf 113254932774936) (lf 15906349227) (lf 15906349227)) (node (lf 50033483997203) (lf 107758515421232) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194349) (lf 1062939679261065252) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 8265042157312772997160) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439131) (lf 747672308155727880) (lf 121510733439131) (lf 121510733439131)) (node (lf 1693423836756607032) (lf 8707773021182350671910) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 33537051025429) (lf 1008906383028650038) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681115941660810297348) (lf 119860189937736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095008) (lf 8707809033486695284744) (lf 123709958095008) (lf 123709958095008)) (node (lf 1958111) (lf 1098999263142838320) (lf 1958111) (lf 1958111)))) (node (node (node (lf 79187223900077411688054791) (lf 3260715) (lf 15838576720) (lf 79187223900077411688054791)) (node (lf 96218610196615) (lf 7822347307946563190800) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140365) (lf 9150666037728258162766) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943819) (lf 765693305882492948) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537279629) (lf 3277149) (lf 10537279629) (lf 10537279629)) (node (lf 61026049810471) (lf 102265050841116) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 655423) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 8117450188125295378468) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 10469269532) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665754) (lf 8855446054063609479208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 8707628889501600137224) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 101166478721066) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 1135023667417153620) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 138552290541646) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 738667310071709708) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 111063023042616) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155659) (lf 3326217) (lf 129754989428796) (lf 155659)) (node (lf 1319063) (lf 92368640737296) (lf 1319063) (lf 1319063)) (node (lf 40136939708425) (lf 7896107283534492270646) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 7231952416195958210572) (lf 15906676933) (lf 15906676933))) (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 11274616856) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 9127321608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 111060607123476) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892968591) (lf 3441009) (lf 13892968591) (lf 13892968591)) (node (lf 1466419) (lf 8265096193911231774748) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 8117197971152999383048) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863588) (lf 828753594659766310) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870385950048390) (lf 12214362166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139100906021021) (lf 8265069182209072152622) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766869) (lf 7453313342881852227592) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067180253) (lf 101160438923312) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 8117513256112264724548) (lf 7158066364012550996100)) (node (lf 1319069) (lf 102264245534736) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 9150539933640156676168) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175128745) (lf 111060070252556) (lf 16175128745) (lf 16175128745))) (node (node (lf 1138699) (lf 3260743) (lf 1138699) (lf 1138699)) (node (lf 10994736874783047434250) (lf 14362001432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843418129) (lf 945846088077295652) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 747687703466000420) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3187075) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 119858042454056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 6272631650169745866760) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 9002839861568947552294) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 15033720928) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 113262180548666) (lf 581699) (lf 581699)) (node (lf 778319) (lf 8707754990291166740488) (lf 778319) (lf 778319)) (node (lf 1056879) (lf 1062960569982206000) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 129755660517446) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 7896107262643771342864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162635) (lf 1008923970718318668) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080990369708572840) (lf 6936714443421567451156) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 42333143932939) (lf 3244369) (lf 42333143932939) (lf 42333143932939)) (node (lf 15906152589) (lf 1080987063388209176) (lf 15906152589) (lf 15906152589)) (node (lf 102158438020456222141603906) (lf 945863680263340100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986913395) (lf 97867541135396) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 927833887450169384) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003407855819) (lf 7453232278088559411208) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018101) (lf 1062940778772955174) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237020685) (lf 109962102145096) (lf 51129237020685) (lf 51129237020685)) (node (lf 954873085387358340) (lf 138551887888456) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 843877) (lf 8707854069482969071624) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 11946033202) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 1099008059235991632) (lf 13355786375)) (node (lf 127005875364007) (lf 8855391997673941401616) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 9298167936022699835476) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 990873288056373268) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3440993) (lf 1140973579) (lf 1140973579)) (node (lf 91277957943849737030778894) (lf 116558702215196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 1062964968028889170) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 909817290051633188) (lf 2007157) (lf 2007157))) (node (node (lf 116558702747794) (lf 1008895937198424092) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399648923) (lf 102266258800686) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605901) (lf 882780298319101960) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 107763548586026) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 1008926176385433690) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 136353669906516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 6936723446222775697420) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 115461069619256) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 108864805060676) (lf 1204357)) (node (lf 1269903) (lf 7600815242275805528080) (lf 1269903) (lf 1269903)) (node (lf 13490512069) (lf 927851479636213832) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 101164465455116) (lf 15369543845) (lf 15369543845))) (node (node (lf 79791760605869320014209028) (lf 3522875) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 11677319192) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535523155985) (lf 738667311078342668) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 990873288056635412) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854089) (lf 3539313) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920813158002606098) (lf 9298140883638609985564) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269653364932) (lf 6124985639985762959368) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1135043461982748884) (lf 11140464678) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 84626873552489231146975240) (lf 1335372) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516155) (lf 109963377180726) (lf 516155) (lf 516155)) (node (lf 123709890928797) (lf 7231970428395444469768) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224653533) (lf 12616958000) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 134153572876356) (lf 2483101701)) (node (lf 1843361) (lf 116557896908816) (lf 1843361) (lf 1843361)) (node (lf 99740291233317385788735498) (lf 8855419050058031251528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081637) (lf 9395896332) (lf 16712081637) (lf 16712081637))) (node (node (lf 9597722763) (lf 3195211) (lf 9597722763) (lf 9597722763)) (node (lf 15772016811) (lf 16643981336) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 91265840840742) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 765702101975515172) (lf 1974385) (lf 1974385))) (node (node (lf 87970662154376) (lf 3416479) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107957911) (lf 138549740404776) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 6936714436824497684488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7748515307749944885286) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 16107462768) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 123157785346106) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 8707773004689676255240) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 129749620490288) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 1098989367538090058) (lf 13221666949)) (node (lf 1026913085091496068) (lf 9150485859658302554128) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336231399437) (lf 1080987063388209228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6272640663966070390804) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474236461066) (lf 3293523) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 129753781928076) (lf 7379454319987958022172) (lf 129753781928076) (lf 129753781928076)) (node (lf 120410953392339) (lf 909835982755938374) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332435) (lf 8707691955289546227748) (lf 8255332435) (lf 8255332435))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1116985074618302504) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 8707610875103090622472) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315284664) (lf 129753513033766) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127537679366701088780) (lf 119859854393420) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 14630469708) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 7231790286609372577804) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 103366441533496) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3326257) (lf 9003002015344788996178) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 8855419019271705673744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 101165002326036) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239495) (lf 3539297) (lf 3154239495) (lf 3154239495)) (node (lf 130853629149350) (lf 131951865233436) (lf 130853629149350) (lf 130853629149350)) (node (lf 46734814781461) (lf 15839518828) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 945846087204864036) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 117659421818926) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057749) (lf 990866690986606600) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 990885382684540970) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 783705503086870544) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113812943986823) (lf 136353804124246) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 7453367414664683094076) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8117477227315245695044) (lf 1204359)) (node (lf 1318945) (lf 9150341744470226436112) (lf 1318945) (lf 1318945)) (node (lf 110514207752328) (lf 1080973869248512072) (lf 110514207752328) (lf 110514207752328)) (node (lf 1892551) (lf 882782498147827724) (lf 1892551) (lf 1892551))) (node (node (lf 92918464454789) (lf 3195205) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766217) (lf 1080959575597105176) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192783) (lf 738671709124853780) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 9002956945263654748180) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398537) (lf 3342709) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 9150368779262130241576) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 6936642379230459625480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 6789203551122010554406) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598984) (lf 13825065027) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17248526521) (lf 117659958689846) (lf 17248526521) (lf 17248526521)) (node (lf 1008927827197329564) (lf 7305793433487435923464) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104127525053) (lf 13153894448) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 909835981749305414) (lf 4630618117)) (node (lf 417827) (lf 131951059927056) (lf 417827) (lf 417827)) (node (lf 129207314768011) (lf 954876376337989708) (lf 129207314768011) (lf 129207314768011)) (node (lf 16711983273) (lf 115458116829196) (lf 16711983273) (lf 16711983273))) (node (node (lf 11476787339) (lf 3342667) (lf 11476787339) (lf 11476787339)) (node (lf 12684976293) (lf 109956263641112) (lf 12684976293) (lf 12684976293)) (node (lf 1728595) (lf 882798991828877354) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 882795691481890852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (node (lf 135801968418983) (lf 900812289551695912) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 738665111048454152) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1693423836756623476) (lf 891803991053746214) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14698373275) (lf 16643981379) (lf 14698373275) (lf 14698373275)) (node (lf 46734412161093) (lf 13422395464) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450695200) (lf 990866690986868744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 14764703792) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 9003074068540780544074) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 1008885487811264528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140421) (lf 1135039055815114828) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040960235) (lf 7453232284685629177876) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940491) (lf 3490135) (lf 9731940491) (lf 9731940491)) (node (lf 26941189349415) (lf 9297915703657241051164) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410819158163) (lf 1062958370959122502) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 9002857874867945439268) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496389) (lf 1335320) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487979) (lf 8855364989270316662824) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 6789167505832317108232) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 11408900138) (lf 8389615675) (lf 8389615675))) (node (node (lf 86322065875085) (lf 1080977171206242382) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 16912449612) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990885) (lf 8707529812508821061644) (lf 1990885) (lf 1990885)) (node (lf 2105597) (lf 8707746009480191049784) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 9003074078436385194076) (lf 13745036271623)) (node (lf 26940786663461) (lf 9298167898639304491024) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717255) (lf 9298276037806919712880) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429734148749317144652) (lf 882786896194338836) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956875) (lf 3342691) (lf 9731956875) (lf 9731956875)) (node (lf 26941189333009) (lf 8265042150715703230492) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045589) (lf 6051162634893771505672) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 1098968476817162276) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838675991) (lf 1134999476013858856) (lf 5838675991) (lf 5838675991)) (node (lf 1126002723126591642) (lf 138550143057966) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057693) (lf 7231925392399170682888) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 882803388063301680) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615890572) (lf 79169937670160) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 118211393151111) (lf 136354072559706) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852564549) (lf 828739301008605196) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 909830484191166524) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 1098981670956695612) (lf 286725)) (node (lf 188431) (lf 6198808649475800924176) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 990868890009862156) (lf 1876165) (lf 1876165))) (node (node (lf 40133852274697) (lf 3424567) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 981870486713761816) (lf 31338833174537) (lf 31338833174537)) (node (lf 999912930287337614) (lf 882780300131205128) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175177963) (lf 9002893894868871446548) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3342701) (lf 13892706443) (lf 13892706443)) (node (lf 1369155862660497448) (lf 1116978477548535836) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 134704470319301) (lf 7231754255613330292744) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641205973) (lf 8707854084876131860516) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 1008901984982138926) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 927837185985052718) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983244) (lf 9002812823478508863496) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067245805) (lf 882806686598234160) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597579) (lf 3293461) (lf 1062957271447371844) (lf 1597579)) (node (lf 6509830169) (lf 8264925050528321617936) (lf 6509830169) (lf 6509830169)) (node (lf 58829979623499) (lf 8043735289215570313288) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 891789697402585100) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812293645844612) (lf 3162439) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 828755251310133384) (lf 622616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388905489) (lf 1062930883168428052) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194287) (lf 9003001981259928535060) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376418857106) (lf 113260972589096) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 81372987424776) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 828753596270444582) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 14362001475) (lf 6107144219) (lf 6107144219)) (node (lf 17181376672) (lf 138550679928886) (lf 17181376672) (lf 17181376672)) (node (lf 794719) (lf 9002893888271801679880) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 111056043720752) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 1098987168514834502) (lf 10000343173)) (node (lf 1351717) (lf 900799095412162576) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1008922871206674508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711753897) (lf 9003074034455920082956) (lf 16711753897) (lf 16711753897))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906201741) (lf 1008923970718318616) (lf 15906201741) (lf 15906201741)) (node (lf 63227623530515) (lf 120952655151152) (lf 63227623530515) (lf 63227623530515)) (node (lf 17248952557) (lf 1098968476816900132) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 8855337967672552390696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139083) (lf 6567788562548890320904) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130805) (lf 9002920926362240368678) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537051025421) (lf 102265520750650) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943859833552900) (lf 123158724870216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564941984) (lf 120955406614536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153058960071049438) (lf 1099008059235991600) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 16375513168) (lf 9597689991)) (node (lf 127005338443943) (lf 8265069165716397735952) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162573) (lf 8265105231896812109908) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 882786895388868628) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246853) (lf 3318163) (lf 10537246853) (lf 10537246853)) (node (lf 91276186993368266130636814) (lf 109961632350236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8929206032956583854226) (lf 778320) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 8707745998485074772004) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 10940022812) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550600218) (lf 9150593959243499175976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 801715503818473480) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980598971) (lf 846770193803214890) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 1008923975214694486) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630687883271) (lf 119860995244116) (lf 56630687883271) (lf 56630687883271)) (node (lf 1892515) (lf 90169349013516) (lf 1892515) (lf 1892515)) (node (lf 2105585) (lf 8707773031077955321912) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 134153036005436) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 6862945479326081286160) (lf 1319055) (lf 1319055)) (node (lf 44535120453641) (lf 8855337975369133785142) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 7305739392490930634764) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 900812289282998296) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523156041) (lf 9127583752) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980517101) (lf 8707773011286746021908) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 9298113862040845713436) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510330671253) (lf 8707493781512778776584) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982863572) (lf 846767993437683750) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13745439023113) (lf 12483584058) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548445) (lf 8265105211006091182126) (lf 1548445) (lf 1548445)) (node (lf 121510733455517) (lf 828737103596027912) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719085) (lf 12348489776) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3490073) (lf 9002956971651933814852) (lf 1089541)) (node (lf 15100813469) (lf 109960827043856) (lf 15100813469) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 9298113886230101524552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16711999689) (lf 8117477196528920117260) (lf 16711999689) (lf 16711999689))) (node (node (lf 2885787659) (lf 3293511) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 14630469656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192777) (lf 11006631972) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 91270471270436) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3219847) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 123156577386536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 738665108900970504) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880279) (lf 846767994779959334) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 15033172035) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 116560715481146) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 9002902895471056437256) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 1098989367538040880) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 13556645962) (lf 11074117765)) (node (lf 1315106069256880132) (lf 8043681215233716191248) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921869) (lf 1008926169741606988) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117019166727536808) (lf 7231862348601457147924) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 15944059559941) (lf 3162451) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906349197) (lf 1135030259721961496) (lf 15906349197) (lf 15906349197)) (node (lf 102158438002440724053245970) (lf 13154115652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 6936804524210208047140) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 9664225296) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 954855485617045544) (lf 66524279136281) (lf 66524279136281)) (node (lf 120410684874907) (lf 747672310303211528) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283577) (lf 1098969576328790054) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 981894680869027912) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026930679425286276) (lf 13825065036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 876645) (lf 9003074032256896827400) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 990889780731052082) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 120960372670546) (lf 11208351879)) (node (lf 127005875298439) (lf 9298113855443775946768) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468941) (lf 8265123247394833252438) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023324234301610) (lf 1062930883168043028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3473761) (lf 1140973575) (lf 1140973575)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 14764728412) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867123) (lf 111061680865316) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 116558232961156) (lf 1008913529384468508) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001394393267) (lf 109962840309806) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398229021) (lf 909801896485978120) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 891806190077001770) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 1080987066810892384) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 138552693194836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990851) (lf 7231871351402665394188) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 120958627840056) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 9002902928456405270596) (lf 1335429)) (node (lf 1237135) (lf 7822176171160722800656) (lf 1237135) (lf 1237135)) (node (lf 110514274869385) (lf 954873077803089992) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663))) (node (node (lf 92918464454791) (lf 3350935) (lf 92918464454791) (lf 92918464454791)) (node (lf 11342766245) (lf 819750793317302296) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412361) (lf 9396019212) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211047) (lf 1062930883168305172) (lf 7584211047) (lf 7584211047))) (node (node (lf 26939175837705) (lf 3178869) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920815357025861650) (lf 9298167905236374257692) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 990909030104334484) (lf 6272559592575707807752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 990883183661023270) (lf 2023543) (lf 2023543))) (node (node (lf 10330320810210796666888) (lf 622659) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 12214435894) (lf 516151) (lf 516151)) (node (lf 139103322218653) (lf 7453331357280361742344) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 909834881834975280) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 8707854102468317904964) (lf 4630585349)) (node (lf 303139) (lf 117657408552976) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 8855446071655795523656) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175112393) (lf 990868890010124300) (lf 16175112393) (lf 16175112393))) (node (node (lf 10403029131) (lf 3244363) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 16912449560) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298487368) (lf 828753597277077542) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946225) (lf 93469494558756) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 7379517376979811090472) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 7231862342004387381256) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 107763280150566) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 16107044931) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 131953878499386) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 9002920909869565952008) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 134148203872304) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 120959835799626) (lf 13221798021)) (node (lf 1368103) (lf 927820693310636048) (lf 1368103) (lf 1368103)) (node (lf 59929625469003) (lf 1117015860944044108) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742795) (lf 747678905225494548) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474035109892) (lf 3342675) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 129754989936780) (lf 756690504405811228) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605092925651) (lf 945864779774967878) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 7231970443788607258660) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 1008895936393117712) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 1134999473396219944) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 9002758780282980319240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 882798990016774186) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 123156241842252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 15033172044) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 7453151215494289850380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 7453367412465659838520) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3162419) (lf 129757136912476) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 9298140877041540218896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 9150593986731289870426) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930637) (lf 846758099175309332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301723143) (lf 3162467) (lf 5301723143) (lf 5301723143)) (node (lf 130853629149326) (lf 136349911810076) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327135158293) (lf 16375513183) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681444) (lf 11006509092) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1677910035) (lf 837761900606865448) (lf 1677910035) (lf 1677910035)) (node (lf 1126003273486450858) (lf 123156980039726) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555767837) (lf 1062924286098276360) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 1062942977796210730) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 9663873040) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023060679) (lf 138552827412566) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 8707610877302113878028) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 882808886426894396) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 8707773037675025088580) (lf 1335431)) (node (lf 2214830105) (lf 9297915697060171284496) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 1135017065582264392) (lf 1663051) (lf 1663051)) (node (lf 1892519) (lf 107761535320076) (lf 1892519) (lf 1892519))) (node (node (lf 110512261177481) (lf 3227973) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168319113) (lf 1116988373152940056) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 81370236190740) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 120956211920916) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907356971112272592904) (lf 3252619) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 100066832859176) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098999269653250196) (lf 7231790284410349322248) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121147447) (lf 7453286337776762372134) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345582600) (lf 13826023502) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12617973920) (lf 119858981978166) (lf 12617973920) (lf 12617973920)) (node (lf 1135030266232520860) (lf 7453367386077380771848) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 990899676335603760) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 111063962566726) (lf 2483200005)) (node (lf 1351843) (lf 136349106503696) (lf 1351843) (lf 1351843)) (node (lf 1053962173398212802) (lf 1008919572671742028) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15369576617) (lf 120955675049996) (lf 15369576617) (lf 15369576617))) (node (node (lf 13624270987) (lf 3391821) (lf 13624270987) (lf 13624270987)) (node (lf 11476967565) (lf 954873077803057176) (lf 11476967565) (lf 11476967565)) (node (lf 63227757764691) (lf 11409285162) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991998988336) (lf 90165322580004) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 828762948696850582) (lf 7600959370658021179432) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357895706) (lf 90169080578056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515448) (lf 108862791794726) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 16644595832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115943860034904130) (lf 113263120072776) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106390194929471084095471648) (lf 1062924286098538504) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 15838576688) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3162411) (lf 14093533264) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 1080943082922934288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 8265096221399022469198) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 7748380189865518874644) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537246859) (lf 3359067) (lf 10537246859) (lf 10537246859)) (node (lf 26941189349391) (lf 95667980976156) (lf 26941189349391) (lf 26941189349391)) (node (lf 133604958691475) (lf 13556768842) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662515) (lf 7453367401470543560740) (lf 16443662515) (lf 16443662515))) (node (node (lf 46731190542357) (lf 548888) (lf 46731190542357) (lf 46731190542357)) (node (lf 33539064487963) (lf 8043735271623384268840) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555817045) (lf 7453250292487068925960) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255135803) (lf 990885382684278826) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 981901280086278228) (lf 103914386186389) (lf 103914386186389)) (node (lf 47833655336967) (lf 123159127523406) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876163) (lf 6789140486433576091660) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 891813886658396216) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 22541129293831) (lf 3309875) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174565) (lf 9150666003643397701648) (lf 31338833174565) (lf 31338833174565)) (node (lf 113813078204559) (lf 666607515869544456) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408012) (lf 7748515297854340235284) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9731956871) (lf 3178861) (lf 9731956871) (lf 9731956871)) (node (lf 62125695688745) (lf 954848888547278876) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 6124949611188743929864) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 115459727441956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5838659591) (lf 11677319203) (lf 5838659591) (lf 5838659591)) (node (lf 1548349) (lf 7379517380278345973806) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 7453286321284087955464) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419804) (lf 97861903990832) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270359) (lf 954842291477086224) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 138553095848026) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564517) (lf 882782497342357516) (lf 7852564517) (lf 7852564517)) (node (lf 3408135) (lf 8117477222917199183932) (lf 3408135) (lf 3408135)))))))
set_option maxRecDepth 524288 in
private def p34798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e643864829914a225c41450b18c4e42c28d6c6030c3e459a8d5c7e9046a0e8a8d4c7dd0f49469e3f4823507490ba634d8399060203c417451a5820204c28d1c39323431f741d2519f8b4e1f5425a85bea33b08c41d247a981ca037c3d4806f0059466e1d5845f0bf20f0a88cc5f7223146662fd8659047602bc87e82ad232f22d44225195a316208a8c9d1670fae1f1a8c3c7e9230d46463a587530f8d463e05982aca31b0acc15a8444a31724b443b5189847e014c12a51878b5e08d42e54ee99dd217fc2fd903a9dd33b9c2fb8ee8a30b461481385fd20d946162fb85f92051460e2f986fd0d250cb61cb832ca3031fdc44e517f806e0f0a8bec3b500e20434203517ba04611a48315179805a060c18e8342a2ef408c2368e34a2eb02ec2205173836a06c422051718b6642dc01681af043545be25a849d14ad21ae49f886aa2db169c2df81d522d723ac8b4c9351069459e3b187610be5459611881010265458e75f8f13050235c28b0c6650d65457e1208274a2bb02ec22150b1848242c28adcfb508a63e9a8a6c7e306aa0e9a715ce2b204e453480c4e2b9c5611542298e389c57414c2368e2aa2b319a4221843f004a1da42f9515785023bea8aacda11b7e114c6d851538c0a1d443255151840a048a8a7c3b5046204cc0388103080d04d61188134a29b116c2298e1ca2971a6c17f86c0891316d40868488a29302ec22251478ed2136c2ab51459b4236fc2368d08a287450c813846b1c71450e234846f1c39450671b906908da4092478c8f311e144fe1188132a27b1f8c3b086fd22770e443d051398ebe06b41b251378ede44d635087c6a26701541e7513184aa015c029851ea25f1ba40a98324a2270404884c231025907f636c85f30e521c420fdc1fb041607f2880c4ff0272058a1f6c61700c60fb2480c2811167426c402c08f0ff7211c3fbc92f10091fb635386c8849f17d430486071da63f6c11b80430fda093a3f9c04d02d11fb642687fb11461fcc3f68fd48fe721343fd88a310961fdc48c88490fe624043038fdb0756182476980430c0a3fcc3018ff10bea1de445983c70d02440432b8fe4916718147f986071fb6180c7f885f50bbe176c229910908d23f947f79101088a43fc2a086cf1fd91fb63038fdb0c063fc445986071fb6182430286031fe21fb470a83ab1da6010c7f985f521f20f1c73a84eb009a07b48898170a25b051c893512b84661fa48655129838214dc3ba85a0a24f0134892c1ed02d1448e3ec879ea243442c424510189fe13e42798e751fde3fb40a49100a23f1ddc2378680a23b00c4233811901a5446e2248fe8a203177c2ee84eb09e6440288cc7790d01092e11b824aa1fb08dc87e51178cae19f288ac4551fc9444e1d590f9078e39d427981491fd9444632c867c904b22843fb882502c5443e1e18681221b227c885c91f120143fe3bc86fa90bf43fc42f510988a611b47f280bb1c2922ce22f8fe88fdb3b4c01d8ff3046e17d4127846d075617d42ef85dd108a21343f687fb1166228c1e390f909d613e42798e751fde3fb40a484e70a6e15047f280b10cae10ca883c73703160d0a882c237049d440e7f0840b1fd144067f6854109cd43fe496889aa1fb00ec12750fb8036004c051424d807a08ec300824ca1f317f402084ff078d43de36386c50f8d43d63738771064d43ce27b813b02c543c62ff824ea1df1cdc0c58530a1db088c10485bd107624fc47450eb87621b3c09d84d0a1d3058c873c84b21cb242441250e3916624b440750e18e8e1d343e350df80a20f3a86ec1cd08de036286dc17d0e3a067486cc74321af20bc4798928a1ab1a9436450d3841e083417c87c30689434635382f882e70e5c0bd871f065e05b63a18883127e2482055c173002a05b2054c0ab002202a2865c5af0b951a0e1db90ca8cff1a0c2e7867ea19f42340b450cd8cae115c34050cb8cda031422150c98ede0dda863c5f30d661b6c3e34007800e0014863508d828a050c10d44898d6212223d4c1dd03ca037c10d814321191e9e3d387b70f51423612080e9005a07740f2908ca14b091485250c78da20c52862c5b5091122be47388aea18724b445948a78fda229a85ec23f04a93da61d990bc916b24b442f47ef8fde22d2469c6590cae3da2454c7f711a521f63fb887c8fdf1fbc454485390a624bc43c50c1806a00c46f250bf925e214a85ec6110a260f4a45dc7fb11752186429892f10c12146496885090f721ec431c91f10c542ee09390b991de2076488881ca16f06140c4802c8307061c0c1802ca16b16c408180ff005a13742ab85550cd2110a859c6030d9142c603b8276a15f08b41d250ad911a24fc49850ab828e0c92854c097013a00b2853c7bb0e2b0acc17b470f8e2a177438750a5828e1b7c19250a3841a084c0fc50a1836206d4222509fa13e3f9c2368fd6a13f116c22a8fdca13b083c10a81f8a13708dc12650978482179418d8278a12b1edc0d98378a123425484890972133306c25a8a46a12f12bc24c8c3ea12b425462a8a5f0962307284aca67212730dc2558a5294cf128c253848f14cd424625284a90926308a847c06f211b01cc10d508b852a0b62844c7bd0f6e06f42ab508780a20f4a842c04d02e1420e8409083006200d46e85083a102344c01d8cfaa10300cc01c803f19f941fe720846b20ed) (ReplayFast.packedGroup 6 0xed41ff4401876a1002221c3b7088511161db844489cf0ee4273452d8b6614b2297c5b30a5d156e2d8855a8aaf16c42ab45558b6215522acc5b10ab13da61db90a08b8b16bc2e245c38b5e170a2e4c5af0b913cee1da92149e37184c8c44f0d847e46da76ec22d23453b5e2d990ee9d9309148974eab80aa3da22e5c38f0b962ad2754c3831771398e0688bda99631b443c045cb9d5e0d641cd833319622bdc10f837f18161d642e58c030b4e1f3c2be85bd1d9a23ac368893512661e0210cc6050e19001e10c80071da5393609c8315232a058a43bc15f17d9020e099806f22bd001e0038c0b0432020c1c78ab515ee21dc6cacbed02be394a43bcc0b156a0d641cd8af71d5e0ccc43b48a3947e021469f48779962393427583291ca63b340ac9075062a3b8c43b850d125a3c1448b86f88107020c75588a3190b08c41d348a3956a228c5994835833220b6476882b924e20b2041c39b06b22ccc04185c7956a32c403d839b06b20dfc1c1838f17722bdc05581a510563932041cab506fe0e0c1c78bb915ee02ac0d28083190a20ac2e38d409057087c0ab855d0a0a075c877883517ea24d40be882b0329020e0418cb11b2a39362e38f009b2b13ac28785111dc6488478245c78b8e4892699c27104ee188c17b49bf8b0a2f6a4ddc14902e108660038219156a2ccc15e83a7041e08c451f808504ea3c348f98d6884eb0bf41818b7b180e095635382f68433488c699835907362ad44dd8b33057a0b24165838f137e46d430985e50db21b7c36d82550022012410c8347042e473451f8085243e351210cc9bb04ea47fc35382f704321f1a4dfcaf709d60d6455a89bb236e26fc599851b1b2a39340ae8e630c1209540248ea916f60bf409a8a3e9d530bcc17a91d3042e1f0c37483469cc73c6c9108f109cc30bcc0848101014139367318dd31cb61be401e8f3a9b2b26ec3048255002247fc30f87ed04e920f641e82089a67302c5f68ab506fe0b241c1838f17722bdc0d2821f02be160c0eb8835126a20ac73089bb1a66182412a80111b0f187c8af4d33956a2ccc699807b033d34ce8898a3f010a349a003c3a1000e2ad45998c0b06b23b6c76b8d870666467451f83a51d52083c90f4d2b80820f1268ec6050c9633fe2f2870c800f001c38784eb13762ccc60591b5236e184c36f86db04aa46240248ab5233a28fc1d083a5010a0d64105822d06520de457b8bb9070234746ca90751af5001e6058cff1a56001c1d08ab516660d6419483331a663b5c6c3c3811772467451f83a5010a082c6c3837516f60aa41cc82fd01e20b9c90e82909a673b747268ec902720c5443b892d122e1be40af8ed690bb249c42e4007956a2ccc00383a30462228e8fe8a3f010a34ca003c3590666001c4518ed7a15e2bda451cab516660e045dc919d23fa28fc1d28085041634bc6c382fd16f5001e1ac833306523b7476490af015613ac37c8917123624b4473887711460c5400383c5026e3b5c02a816891bb23cc46e4887924e221a912c57d180534ae67f8c0b1a56488e4dd80530c1209526c3c2b106e934ae1d089bb06b20ccc1948ab5236e2ccc8ce8a3f23e60e94042820b045a2bdc9118d2b1b0e369c0af9074a447488c6ca8d1d1af613fc83a522387021de45dc837505820afc69481cb1a1d33fe6058eaf19fe014c599919d147e2ad404283a5041e08b40b4921f003a02846a252218df23cee1e28f0fa372246a72fce5f1e7533fe55a90af15ee26ec599919d147e0e94042820f19fe487c7878f190ef23c6a90fc30305fa301c8688b7a99ff183c1668255009233fa90ec86b10b1486e413891aa43318341e952178d0a1a2c2f9521580ee189c20352138212041401643c587560f12908c5930b8d45be254916e9d333a6427b84f31d013a6674c84ff205513961dc84e49e6b3cdc27f8e609cbf484472f84ff1e69484627b84f31cb5483e08090d0a41b06940eb502d89ee40b2905c6030c9d482611188f503ae20e644c88388b83169c2e052078c3e193a902c6a30d4217ca901c8ed124b249c492520181ca07ea8ffc61f0c9547f60358047014138ce229846d1c6541d61d5804102b20f1418a918b113540e6753903909ea41d2272c6e909c947ee0d880df03e947e63ec868f0f413d462d9873307ee14ca79dce631ea213d479d44e582a613928fbc7d9226a47942f951f5876e19b42f951f3809201ac0504d498cb202bc2eb82ad11fa21a644b886899ff352468a81cb19fd47c602b83d2a3df052427351ed8032008405051eb803a02828f4ceff09da3b8a8f3c06b04ed479631286230f8d0c5611e8314a3c71d9c1bc51358fb244d28f0c7dd0745477e1dc84e49017239c40551dd8482187c13942eb81e20baa8edc76706f547660d981f8a3af08ac0728130a3ab08b41cf51d385ea1aae35786ab0be50f061d583c0a3a308ec05782aea39f1f942e551cd859204b28e5ce150326376a722c7e9074d38be71791cb1c42114c72251cb9c5e472c2288e22a397115c717ce311c5e11a470d51c9a39235a408c8dfca393046c08e8d04a38f014c0b451c58f9a1e028e1c45908aa40da8e0c03d237546fe11d80b3055d46f638786dd0a2d46ee2fc83c6a373239c45151b78c2a015c12a51b58c261c328d9c13b007e13dc87890e702c1209e4738826a3630d4437c51af8c16)) (q (ReplayFast.packedGroup 6 0x21663ac885910b622344848cb106c9450e76085cb8b962ccc16482cb2306450c51f5183a36604d22e5caf7245a300c60580070b960e6c1c18bb9034a088c2be87cf0eb20dfc8c191e711d218144468f050da20d92916d1bf0736432a434c869107d48ae02991aca42b463c51f4007800e489c90a5229836a2ff2913cb3304ea0e9c1188b33156a28fc04291b31ae548963ff88e8a44708b41d3522180ce01a410d483b8ff220ea90fc6030c9542ee25a90bb2329487610488f6a433048c35f8821122948565998007242309d476051f78d4a122a8fac01b014147062fe9220a2b308c451f80851a5d09d61d3820f046228fc17e830304ea2dec6039075858a1fb2451c3f10a65171e0798124800f0e3c00382570736302c599837f15ee171c2fa91c11e1a42f4165838300922ee483a91590bea42f40248b33114645fc51f51c1a3822bda8f9cebd0bfa3b1a8e0cec107362ad42fa8c0b2307095c1c18bb90eba069410f837f23062dec16e8367219647028f8c7cf238715f48f351839666460c51f810105f24344357864aa383300c44987cf0afa23c48f351bb8b7e463e2558bdaa30708841bf8303243e301c08683830d4e47345f18bb905ea300c24f81a50eba460a2e3c00704ae2ad42e3918f236701248d6c6092179463e599907516660b248c6c135147e02146b9516d921e1afa83ac2c9057a04d451f830305fa301c5bd8d958d4e0bd22e3caf7000e2ccc8b68ab50692302c2e38d95156a0d641cd834906fe0e0c2e390751771460e15487cf0afa16fc1b38895912a23d283ac75d034a13ac194821f1796432c6018e530f9e15f420d91e71dc623a483a888d06c945b676082851a7d0a4e0a986e9064d001e1cd834918160dfc00385f505263c3485e82cb071e0e0c0248af717722ccc4518a3f22da45fe0428ab4a2db450c8accd770bf235b28a1c30305fa301c5bd91418d4e2442149c38f052544d6008801d02e1228e86591350446300a149cb3318162bdc55a88a307360d24149485d90560672149c07b15ee087c6058b332196300c3e7857d23ce23b442e829291470e6c10f837f07062ee445191358eba06948658c030f9e15f48988939106e07640648134a2631e042fb8782a23f09048fb47a9809a1ea285ac0fd2169352611d8d48a21f182c8c150ed8b4e43b2880c3ab221d34ce1208d32a1e3088c8b64901806a240286ec23f226116f63e985bc928f00e486e49458bfe43fa4a1c5f7223d05ce1a781729283450c8a0493f8b5e484249ec45b238524d623691c092671d8c89a42eb87320baa497c241235924b611b91b2924f0eac8dd491f875645fa48cc65b231d24463f386c891e70edc8c648e7807e43c2471c3b722b122660209100849308dc12442af84760aba156c23b055910d61d784348b7f169c2df432f872e0cba130c23904c1097e11c825e84bb08e412e42e787320b9a218c3af08610cc61cb833085db0e641764317847a0c5a189c23d06250f0e1d583c2877f0eac1df43c787560f1a267c3b1099d0fa61d683e887d70eb41f543ef875a0fba266c3b10999134e1d884d28a7f16a429f44798b5a11e240bc899102d225644c8894911722644454831913220c2410c899104108264798208906f23cc41b48c991e6232244bc8f311c5207e479881e905f23cc417400f912e003a43ac89710e9213e44b884e902b225c40a480d912e2032440c89711011fe647387f89027239c40948d591ce23523fec9110ff9243e488890e918f244446348db924e236a458c9271161242649a893291c324d447048bf926a22fa447c935111d210e49f88428fff24fc3ff48df927e237a46cc93f11b1230649f88c0911b24fc4464883927e220a47ec9091231239648488e4919b247c46648b7923e22da438c91f10e1204648f8810919724bc465486f925e21ba420c92d108103ee49680fa8fd724b43f548cf925a233a3dac9430f6923ee4a387b491f325043da48f7928a1ed2421c93d0f69175e47c85d6908323dc2eb483f91fa175a41dc8fb0bad08264208208902f210c1044801907e08223ffc83b041103ee40b80fa80cb1ffc03247fd90020192007c7fd001d1fe63fc800e8feb1fd400747f18fe2003a3f5c7eb001d47be02a850f07a50da61ca836886cb0e541b24367872a0d9a29ec5a90a79148e2d585228a4b16ac292447b8b5a11ea217c3af085d10ce1d78432885b0ebc21644d1876213428f3c5a70b7916e62d385b88b77169c2dd51cf876648628e6c5af239d46fe11a8e44a36f09048f350878766421a8d2c3b323e1468e12191f4a33f0ee48f751958452467a8bac65b237d45ce11891a4a2bb0edc8b95149876e45d28a3c3b7229143e61d590f8a1fb17ec87e50f5848a43d289cc395227144ce1db915c87db0eb41f6512f876644ca86fc3b321bd43be2d89146891b16d424650ab876e421a1e8c3b307a10f3e1d983ce8aa716c42a943cd87660f321e9c3b307a50f2e1d983ca888f0edc2234441876e110221fc3b7087d429e12290aa890f16d424344858b6a1212245c5b5091509de120827684e709041394279848209e2190c24506410c96122832489d30ee42744271848209c2202c3b5080914d62d985348a6716cc29945318b6614c2850c105214d0c8e1228322864f091419342bb84860aea203c3b5080d100e1da840287ff) (q (ReplayFast.packedGroup 6 0xbdc4798ab50b1a21da963caf71cc7398c7015297800e469c60187d5253a03c418092970192048c90c881d0ce223bc8ca928918161f74942529786023e4c3ea8e03252e07448ca52c591b223a42e052c3863200b2960c7e7233948de3ed923690fb05e40bb83150feb21f43fa52bf85524a060d29280a57b01ec0ce41c7974a23ac48488bf11da221c00381a1034e06945fe8bb906f20c34764832d0ab61ebc20f8783038e11c20d8c1af036200b292ac7d50af616fc47588ef1212243c118800725720e9460587bb0cee1afc3d886990d361e0c5f18b7b0702040c92a429985320be2940c38125014aee0bd819ca57308c48d041f9836a07e2461c8e111854ade0d7816503ed4ad6416819ea5671a04958c815120d4abe39787c6a55b108434f8478a5571dac1bc92a98dc61f1a953c22d254b1f9c1d252a38af219dc8ca88ef121e1af2950c7bb05f14a7e01e80d6a53b001c114929ba34e300a94cc76f06f548a6003855d0ac648a40fc52978d3623a4477886b121e0ba435f82a90ce20b5a94ac7eb25272114882521981e21a6c90c52918db21c42947c22125124a361c08722a517207447785baa4ab49545dc51518b96302c00387dd074a0e8455a820f06920d4c5d2915106022dec358829b05f145460bd857b232a23bc487881d11da221c3ea80d10442048c0788b7b0d620be412b832f0f661b022e5c57b232a23bc487881d11d645a4474888d10d61f54068867722a20c045bd810d0d6249545dc83810b954546110915102461afc1c080eb01e21a545dc925516f54a262be87cf0b7d4a1e15887b70f760dec10a9254a50b001c2ae85650f4a1d945fe5283a4aa1f041bd45cb8afa06943ae92330b960324338800705ae0aa41748b7b05622ee40d292818eba0d9a93fc55b24fb3b241bc527b91b6149242ec07b10b949e60438124800f0e3c0035159a2b21afa93bc229010e49d62e0882d0339172e3ea85cb232949ce2568bdaa4e306940ec916911d616ea937c84f114949b685c85c0903321ac40c526b8ebe108429f409d813a038c09a526983060d12933c4a917b5499604f8134a37703e423d40078722001a5fac7710ab5001e57b8c0b230e300c5fa8c07000e46ea931c2cf0269498634685f2a4bf038c06e802c9d53156c2ac84d50b45001e2be87cf0446001c3f38231074e497c75491e6a4bf0b2414f8134a3772fd457b8c0b230e300c8dd8a3ea4bb1c940c08524a37715f43e7822306fe26f44dc8383177246ec391c75d034a0e542be87cf0446169c47488eb111a45a4484836706ca075c0ec87830f0244c405786590da204e4068867d11fe22d48c58841055a0c54391869d10852fd657b8c0b230e300c5fa8bdaa4b71c8c18a4bf58afa1f3c111837f095219dc5fa85bea4b30134074525781fe04ca92ac2b105ed490633b87cd0b0a069c3ad84210f06490429f493b8f0620e641c893aa4a708cc928c1030265493e0d6875f06cd001e1c88006a49b06b429f524b85760b5240dc2a905a9001e1c791871806302c40d8af70446001a90ac3f30be5450e035915e9037461c60192151036461c6018bdb04621f9c248914317c61a94924c1030916106409946c38b9616fa003c81b0fce001c12387cf0d8545468a881d88d8715f436152478c1a0f2a8a1cbcb094e123c51f8be30d4a040c8599143091549160da8558a487189c202481f834e15c43ad853e9037206c5ed92430fba301c60184a90f92207c6054bf591d624245fa52438fd2206a920c897127148fe2fd90fd247744843405233844648ca916c3f1090d45fe1f8848b0f5b1f0c29946c39d5216fa35ec6c30f5a1af25facbf50f0524fe11185be90372f6c603881b180624fc1c88c0a927f12a43ea881f86fe19dc2bc881f0b7e089c55a481f91d623bc484890f0f061ec435d481b97b6301c599923b103e206c91b8af690370dfc8c18a3f04420344256917f103645a41c38235177224fc916517fa2fe049a40fc81f247b08bc865481f980e2f6c60586770f9a48ec599837f15ee161455a821f230628fc06884ad010a049c40d881f1212244c3c187b10d7d48ee5998303230628fa91cc10105ed48de2cb89bea46b012485e5233a32a48c68b581d8a45f040412a522d834a0762913cf9f08c2381a908c45f1bfd2fb60ec916b0b7d24fe49f8bed0b022f6a003c391000d460e11990caa2b309d42e049bf845e1722003c38f000d21662df827591e2244a003caf7181626fc0038b33156a022c57b821f10b2102460582752306300c3e791e711de20741d3820f046228fc05484b122b2049407980f1057a2f8c5bd918d8d620bda8c1c859237d450e30e864e9d5323ac484916911d222341bf8383177206943ae836703b21e0c15480c90ce20b52658c607079521661cd834910b20d625fac75d1d5121660038b33156a022c57b821f1816432c60187cf0afa479c47688e91056237c0ce819f040605f40af8bf517da216476b485b9152228242cc4bd09aa2ff43ad853c8eb3115477046cd81e61ffa003c38f000e489c59980072421172e3c182e5921223aa148d0b90249001e55a83490b96450c0038af7245a300c605857d0f9e2ccc1bf838305920af45dc8395034a21648c686cb236a088c605857d0f9e169c3ac8b3300f6012414882571cc2479c7e08f5d16f623c436682e511ed) (ReplayFast.packedGroup 6 0x133a9a0c14902dd4cfe88286f9267b23f4425533b8096106c1e7533980960f4a99bc6d10df14cd602493338c2642f2966c69b25994cc61ca875d10854cbe5738bcd07022ea2996d26f21354aa6121824105e91b9e37392a8a6571d743c14715805a484c38a5329807e0922993c0d104420762992c7010e121aaa133c2f705f20ad413385f2a647198c34953218426156a90ad0c5091610dc90a531f8e3a05f429252c3845203cc96185c08123024498ec7fb21354c6e0de87710aad4a763e7929ca6331f843aa531781fa03fc0165315819a068c0ec5313834a1d741b253118716476a987c2350b894c3639a8346a6171584210849120a14c263f090caa60f088447488ef0ffe20740e1811ea60b0e3c1d25303845212c42e053018e4a060419752ff84624bf61ab92f0a5f715f40ec52f982fa1c7429152f7843e4bd62c2893aa5e7213c41f52f18fc60e9a49dc38112754b2e1c092caa5df23b44778925121e1d0c3d986baa5db1704973888b911623d2975d0b70a654ba60458d72a463088c0d385652462479a80ec34f20394b9e1a7817b0e3e0cba972c3950eba1a6442152e3831614d2545c56315150676113819ca0b71c7439f501d82f64b6a0a8ce2f127a4074236905a829b05440a6821aa5c313742cf4b158af215ec2b08b14a5bf135429652dd89aa146a587c5790af615cc58752db8fa649d61139274a57706cc1bd4c79810e4aea53dca7b18f14a0e358810d0915493678786f498cb06049414c5b813e04ca62bc75f2499292624884ab0946292253dcc5b09223192530cc5714f629fc2548a6098af315c25584b518b5315e63c84ad18ad4b6636f87108f63161433b87cd044612a494487b10d85194e11087cd01a226e2328c6510bb2194a96bd0b9024509ae084826b05f142263db9088a4db08a49368124a5ab135429852258b4e05f491285c0a5a7182c38652878d624a1a968c2f3042e0d1a967c08703394b3618086bea59719dc49d50f5864e43d4374855685cb15d417252c7808e028a961c479118f231c47752bd8aea089c94e52b5828e0c82951c18b0a650b968e282e523294a768f382e50f0123ee44588fa8d871f3c361529ba4260be294bc3b9076e1552943c10d05f11b360bd86cca50b081c09252838e4a0cb293dc01d02d1231693d88c4a4fb06e410d52738f6e1eec2ac9233842a43128b6c353074e1ee43dd9232927706943ae893b03b11ec647787b122d9499e1ca888d0ffe0d940ba830d0685495610a8558a467098c17c8217068942260de927d211121de1c18876a4530ac48c6c10d2319463e069915b902a2292605c7f910cd301e04c802c980701448e74bdb808e48840164bb9808e2e9691080a0956b0b948f34a3f842a04ca0cac68f0d91001e003929b032a28fc00392c124ce301a51fcab5147d2dee8b481d8956b065455a8235231e300a55acab5180e1f9c00383a4956b49cc0ca41c7828e05ba0cac007038e0654072822b23ae08540fa8135156a055c84e855d00f6469c8ce839f18061f241a48227256a16fa0e3c195000e4ae40e34b33837a0de257bd15b1f3126f62ed85e90e21071e57b8c0b17b648cc9148585032a001c4de83811772469c118919d25820e7c43b8c030f921edc603834916f6169c2df867707320bfc47688e9166620ac1a98ba5156a05ec95e81c7227e03ac3ff49bd95ee302c4de8bdaa2a30adc96149bda46648a42c28195000e469c8ce92c122a2300c3e487b7180e03242df867711d640148b482c703b206840d289bca46748a40ca8007234e4b046019255180d48a600382232535454600391a718064a244168195026a001c118917325820e7c5bd8c0706920bfc5998353156a2e940bd92bc9cc7057c0ea4bfd91c223aa5f1c08502492f2e93783c4937b0dec5dc49b98cee48622e5c20f21950a663ec868f0fd9065651f8299000e08b41d287c9254e301c76e8c0b23aa0d248d38c03253a172c181830116662dec1a98ba5156a0e5c0bd819501922f6c2bc8677232a23ac47788bf121e26e20cac30116f6302c2d380072452465447688e911d623bc41588bf121e06545ed8677137311c420f848917c61a6435d41958226045c3ff81950342055c0fa45cb800e4a9c6038edd234e300c60592a317b50a6651f8af70532001c60387e7074a2ad4108820b0742469c60185a7253a26f44dc85cb11da23a44438bcb17fa2dec3f688770d1e2ee49478c0a97fb23041a487e7000e0e6407882fd16660d4c5d2817b0ffe069c0d28bfd17721dc41bc830d1d920cb42ad87170f66107c3e384790d4a2f8a5e5d29d000e469c60187e7156a172c477881d1cc603240938085010e2ccc3228bca8b974a24605868f250a16ea14cca3f000e469c6018af7253a4a5c5bd85cb06062ccc14c80c910ee2ee40d28bdb0af6465491988e9258e03cc8a88be290ef4a1c15883a50416083c941429986062ccc94b8b7b000e469c601929d10ee2ee40d28bdb01a215ec9199195070223a460592c70fba03ac079811507422f8c68486b1053121de94388772593083c1d252c7800e469c60185a7072a06941c087ff18161f7455a83a102f60d4c5d24877a50e0ac41d082d1052a0bca2e5caf7252e2dec00391a718061f5494e92c701922f6c2bd91951f6623bc40e812301d6081407990f117c612242e586b11816)))) (q (q (ReplayFast.packedGroup 6 0x10c99683c68e43486c37d406580ca1c84564857d15951c862b28571159d1a763ea84b5232a09d613a86c08c1f20443f845d7a63a02522dec147238d14fe30792348a4316c42da84338cc210fa1f1c771037a0dea0e4c657038717e49d740f780ee490a066c5a70aea1bcc2de92030e7d01965438a8b1511018602580571a7e01949ee9129019a4fbc03086cf09d6012c017801321fa211446784d10a6e111411b80f71b65018601780cd27ba17fc89484eb27de4fac11b86cf00960ec4473892d108a213442588cf104e23f426884cf21e61bec37c85a902fa07240e181cd0f961d6c38e8783126e24e446d88970a4a14fc05887f900c23234104425b80c6097a0bfc64d0c9e1a948c8413f8c3e4f42066c05500960332032c04b00aa0194066c13b1a4d019689493dd027e1b3c1e484eb0096015c02a802f002201946898d23046e17fc05892930bc619541d888cf10821fac267852107ce4fca032d3e727ba17fc8948065047a1b3c275802f11ce24b4422884d1096462c467882711fa0c5426790f30df61be41a781c90f96436a032c04b00ae019406693e727964f9c2ff805700960194066813f0bc6195436783c909d600bc00883b111ae20fc2678521080a05fc1f383e307ba239c9ba8c150d5212120bfc3c90022178c2908405009636aa07ac0b108b210ca066c2370476350c3318d2c80cb012c02b8065046e34fa032c5f70caa1b3c1d88065019a2102032c065005e17dc48d85e90096015c00a884511ce34b469893d31a690336032802f0bee246c09f85e30d9e0f24275804b00ae00441d888cf09a2133c290840501ea03343f583e71a7236a407bc45b0bee239c9b38dba819b02c469d8d7f1b2e357c6d493f506d60f740668c1281eb16a4861839522721d7c0d68893112e03d43f580b11a7614fc0e693f481eb05fc1f38d391b524fd49e681c901ee0822032c02f0bee246c32a86cf09d60ec411d80f500ca210207ac0af047600bc2fb85e90caa1b3c1e484eb0096015c00a8011108a239c07a8d3080cb02bc11d88b523a20194156413f8bd2195436783c909d6012c02b8055005e005400886610cda1ed409f8d131a8634b409d85f7047602bc07ac5d727f501961d888cf0fd61344267817f01ea096c1f39139111e019209fc7b5061a00bc02a804b09d619b433086550d9e0ec411b85ff0e42441409d813f108a212c6408c7f1a52345c45a884111fa25148cc91d10df61be434e875d0f961c6c47c888f06c91ed6025805527ce1c840a0813b1a351c8627585ff002200bc02583c90d9e19843369105109623f437c86fb0f9608dc32a83b1108a210446785e309a2133c2d485210eb610144318d630e4208dc05791990fd60e6434e817f01ea096c1f387fd0f69218e6b28dad015e0f9c3f545d78bc619541d8886710c623543fc85d7099e14841f384051a714fee8e8835b064d4fe62ea84d0a6cf02c432b9366a7ef187420153f5a1d243f29f9c4051a414fc646a887ea25344a49f7c04b00aa349a894d3dd22524f9a9f6c7650aa54f8629c8c44a25300bc11b93e12252012c0e68dc6a25308dc01788e70bfe13dc367813b22514fae0e590e922094fa63308442a7cf012c02b8d3ea2532114426884b119e209c47e84d121e644a437d53e5846e239a9f1c5e322bd4f8687990e51096239a9efc66d08894f760258dcaa7b71dd433f53d98162116c06953d78b3606d42d153d5836a156a9e9c36b064d4f360588657279943fe32b8430923743fc0e5891b104e43ca9e8c33304ed4f3e3b387a0a79b116c21853cb909e239a971c73725c54f260219104a78f00ec01a8d068ba31744882485584be0c244388854a78b09f484d53c3a17e211a9e0c541233d4efe2ff86d121360c549ded18b10894eee0a086d709a14dde9bb88f6a7731e5c3058712a76f114c32b8680a76b003418b490391fa240a440c881107d208e3f5882290a3214412f53b3a7620c829b5c04526d54ec600a802301d14ebe1e3910d0cf94eb6140909aa75710449cc50ff89ee1b3c87f53a98bd20c8a4a1c659128510ce29c8432a74f092c9d2d1210cf94e869d08844a747203c9d0d0c308611fbe3f78430a73f1ddc866539d8a2605ba9cdd09b24de0f0a9ccc037078a4604047539785b20b4433182ba90bf217c1e14801910e20029cac5e30d254e4e0f8816aa72317a4349538fa1ae06629c6c66122654e2e30587970e154e2645086d111fa1be29c3c5e90e194e16008801d02dd4e0e5e5909aa70302e415d537f83e60b4a9bec0af01a54dee33680c505754de632d8430915b22a445653778b5a03e41045375908a21343f58827019a058a9b9c7f9109929265248a671846125452853718c4e01dc13c536f803609e29b6c661228d43362fd9105224243329b5c0a326d3006c0745367908a213442490c31026442c21880d3094219f29b2c60723dd4d8e2a09146a6c301b4202535f8166196c219535b8c224d6a37bc84b11fa1bda9aec6dd0e154d6e2869086a6b31984349535780960f3a9aac607210d206e064881aa6a709249a580d2a3631b4409c9353062a21fc8c58827122e46c40b0535386960d349a8c16124361be29a7c0af01ad4d36011816ea697204442453498dba4d1e3028710a10b07bc84253398c1a4ce2873c03f02c2439c84d53458c3a10129a1c6d70282) (ReplayFast.packedGroup 6 0x89ca5e88ed124a1f4c1a483531dca28aa5c3cb87171212545c64b87893e12ac5c354bd8fa61702a5dc023003a043aa5cc235239952de1a483a0a5174a2c08f4835906a16eaa5ac18b068d50662db84ab2831148e0c08522a9672bd40af8beaa41348242df54b1844e089450c54afa2d6479aa56c7d316d152ae600901d1745096e42b825aa953207408f48c5918a11eaa53c18509cd43c610190f0a94b05ec19654a3861a0cb2a50c7d3293d248e4848922a93f089c976549d8faa1702a4dc17b033149063ea85b8a08b41146df4bc5977a49045e254998e3e0d3c3a154978faa50d42e054958afe1e122ebc0350bad524e1f886b2a13f127480e4e17a13e385c70684531c215246424948f90e20c2aa46c7bb1909522ea458db508aa343aa45c4531b655226820840d2045521e0de81b709cd52164808f54a743010c22993a121350c1e183909aa907062c1a253c3a786092a183c84910e20c1aa40c043213521464288844a8ff0074051438d8f821eec1c687a4a737010c9cd5045a04e1034822547d8452170485cd0b9023d096e30b825aa8f73dac7b7840d1ac10db60a7836ca8f300ec826937ca8ef00ec001904da696426a0ffcdc920661034826419f8aba4c3a0cdc19f03fe066aa3ac20303ad076e2be928922d6076aa39c4ff10c551c679d917d05e551be201810905e551b65f08a3d093e3002a35c5311e7551a600389f7069e28aaa33c00717460d3c559546594362854a31c49d143151765ae945d16c951860398276a8971814a25545f85260d1a783cd3f1dee10447714ef3820644fa773c1bd06f91fc63f88ef31dce1144783545d89222d4aa2dc07722bd51260399448915f22bc69f50d98e3e436463c4a6994d229e42488a5ea6071c7c066436d86da0c9a391c7232605516608d8de6a8af004c00d80a6a8ab1c7c0bd921ca8a701ac0348346a8a3379408b8d3ca89f1f4ca26c2270b81512e3aa8650915f0a14757425f90c2097a42bc857115e0fb2a24c33904ed511e69f8ee3081a3baa9d5c11d275551160f880aaa88712f49625441906a1702a1fc217025950f649c85c09de303642e04ee58e3e1d0a3f8c7f11dca115c76f47f188a611a477840d991da035638f87f08007036400180d4a30300dc8c0543b883201b49fb5181811e460448f5439a406170235dc7d10e3e1aec3a18925121950de08082f2a86b23bc48786baa8670bc4359543188be119c6f0505d9dc211b46f248239046058a81dc20b042a04b2723d03b20ba1154723542f845607d2a16c06d080550ae0b1800d01ad50a6115812ca65b04e499647a984821ea285ac21521694c7601a931ca74f17ec9d34715a5521c52133c6ab04cd48961139224a4330c0490c51798bde45e2880c5f92201504e39794128deb17dc37a53eb80764faa066c7cb0199072622981c8a587127c96152fb84464bea95ec7cf257931e61128c788ca712b43295277896249da9fec61927f94fd625893f4a5af08a496b48638c02218a9c1c5652705509e01d909aa84b00fc84d53b78bf24eda956c0f9255949ae0d6926aa8471f4c0b9541d8c025072a10c7e7074d4fe60c393f8a78f010c9e3531387024c4a944c223251124d61d58934923308ec48c541f820647daa0ec0430785506e105821502612a2e27b8a8aa8332d3424f8b50a82f02bc32c82aca82b150422254138be217bc85b802d07f214caa08c107090d4a8e39b92a2a81f186430d87c6a677181c99d540d8c0e437a982c22d26090cb638f832ca81718241535409817202d417b54078b7e231c23d5405836a155a117c22f0b89500e045834b033950063e187c10dd648129ffc075080136ae6d58411081e40526d5cdab0816368a9fec65d0c0617ca9fdc2a5015130fe310840294cf01c410d4a5794ce295c52e849b187d295e258849714ad315662a84b1095e128c52f4c5598aa29e42528a5c98ab12cc2538c54a7f309a41a253f5895612d460e53efa7de4fce9f98119023a38129f9cd0b023635ca9f7cfb127cf36ec08b8e34a7c30a8c8d9531d85024c7404653dd8dce0c9a9e9c5b50206086a9e8c39125714f3635485f2a7971f0486252d7860203c425a92d723294f2607984a10d3211ea9d7c0c30a921112431c04310c549f62d8927c874708b41d15383834e4d9a9bac22303ad4d9e11181d8a67b113423b8c40951700fc545532d8da20c52962c7d3044e4b1497c52938dba13a2921c303024948c636f870ca1d300fc874909aa437236449051d18fa648c28e7c53927f203d28cbc29f014d239e11b88e7232e24628d2c49316b5466600883d0a2b713dc37c5139852a3c32894d33d213543f60219382a17708ec16e89189b5b13b422893e0812301740484da98c1a437a6cbc2c90f411ef611490ba84231ef410883a49aff09ec78646f58eee1bd242ac2dd10a9357e0118168920301744804d43828e05a269dc615234934e60a083169a6b11dc5644d31878e456c06b4d2d8dbe14449dc4d29a2b60f0a68dc06b014d323602a91ce98ff051c1934c13853e48d2567c60127912b2e0e081689593018c30b83ea95171b3c39090f29513089c543c7d3128b479c49cd2030e851fe60e087f8925b0d4486d491b97ae2ba42b28bd4912f18348f74863878e49bc9e44811818a19b422347fd8dbe0c9a3fcc7750b3d1fc649287428f6b)) (q (ReplayFast.packedGroup 6 0x446613d8d39a9123c1c23e8c552231303e3688d38970b0d4c6074b7fa8d2519c1808b7f069e2e12607cb6f181e0c045174c0f800e303ca918c36a98b1f043e194c4ab2b4f443494ab58afa2ad2ac9c60b0d25563e5798b77180a2f7c5d0958f176956460609572ab1f087c1cc81a50eba1c7c2d69376813b02743dd958d854a3212ac5c67716e15626021803f1d01561e2028486813b02743dd92632339561631084069d0b115474255818f821eec3d095590e2154a6a94855aaafb19dc36155618dbe0c9297cc103090d236638e88d925f155763008900aa53156426e85a2a9e303fc03c546b834a52ba53dc035277d21d63e082c306f255ca04ec875076a55f43e1863f026a541c04e8241053601dca9e925f068656140a9946a813b1eecaae957d10ea04d40728a3f2a0e027420a8621076a1eec8c184092ac204443e182a706925604a4286b9046253c49e8913f229e4f4c29886b314f617b498b84d92a51561631083b50d520fd418e54859e0640cc3009484aaeb023c01a80331ca521d63dd955d0f7655d4abe8409022209ec43a829b1da63fc47f08d91267b17ec483c05f116700d44594875822255f420495812a0e28fc31f87bb0f8a1f04a07956104f6044411893d127a6543c35991610e1a1954ac186b9061621d44378907108e4cf42fd909b0cfa00d42268db2a67b3bbc99e8eeaab073c0c83d85ff2909201601a8805049156066dd90651dee3fa42fd890105363d22aaec2a119093a367408e8d1d425574729557f9a7e36cc6e48da32abb17ecaae4f3f80be017479f51199b76408c832904f20ce00d432b84532742426c05988491ee6442c1619119200155f6ab08ef32aa152166e494851e05304638e871f182155ee12794f2aaf33d5416e8f7aaaef0b248d3557586923212ab9c667057555c60d381a5176552266d594891b7555be0c98e92aad355a41e7556d8c0a53caab5c60729e555a60098251249508ae11580e50259559e3ea88f8aacb18841ff543f841a50faa94d5291565558e3e087bb0e021e82ab0c27b0f761a9435186a10c8a04d48999187233a0b2489f940d2a86557c6d58bc7177e12445de555f9dee4194820904f1b76408c2fd840d2abb114c9cd4c0d82fa05ec60652eba9ba4baa18ec2450be60c7492f5507841a541aa9cc6df2a71556e121823f05a955663e087bb0b1a1e926d6d04f2046417c6d69062aaaf0b5c1bc82baaaab19dca4b41db8446076aaa9c60329e555463e087c50f76503ca7985db0d65553e2c28571189d553638e8b9ca30317e48c051bb96fa46ec5f2553d8f821f143dd953caa97199422151b58dbe46d2aa4c7c52a8f02dc05a821aa833506450a84911425551650c84971429550e0388402aa830054190553f964e1244592553da3ca09e251fc20b147d54ee28b851f0dba1c32a9cd16d0a3554de5758ae7091e2ba29c7c34f271d54161069504aa6b1f043dd83870f424a9436f820b23c542b6856932aaa67441c1498534aa6315dc41a4c5b8206316a5eac5790ac62f52a97c34f16d52fb62bd8becaa5b020c1a354af8afa52bc97d41d3a2d6074a0eac8eb040645a40ea552b80d20632a94cba315ea30245f5938f8f964e3aa93c15f15d14e3e10f815f0de64e3aa92c15f1651528e0bd94a2aa47407451e8087179153962c794e4aa4313444678802aa3f0d3ca814939a97a1c7449c551d86b20e9a968c24304820914968551b8f864fe4883818b187e45b429a55199dee09f47a448c7892e0f5c46385c0a9db186432648c58aee057c1128087096216eca7688eb04062312463c8c72375545e00f8402aa2b090411f82a6aa271384375551185163542a87c5e50bd21aca470c5ad24d61d7c470538f82f61c7c9c7550d841a14c2877c58d21dd542e17194f9834a1ffa88fc7c10f8a1f0c902911f04860914a7c550986860d040c3915eaa0f085c0995505842e04c2a7cd4f9068d540e11394bd24061f4c772550189ae14c2a7fc20b074953f613c82a6a9f702ac73c54f984260df2a7bc22701992516113871f0fa215f44a25475848209141a048f9843e479c47688eb105645a4a3a819891c3238447c54f58c32192aa79c6190c9153c61a98c84a79b1ab49e654ef8f961bcc39f54ed8aee057c2dd882d905a065aa75ce8129d33a242068d26a9cf08d497e54e589b65012a71cff129c33f6c2368e14a9bf14c42968189080553761dc83b50a59536e0c583471dae45b612283b90dd217ca869c35322da098c86954d9808a029aa6bc40700ea0d1a82dc17d258a416c27b9440835b1d7c0d6853c91b323644908742a9ab090c12094368f57089ca5e88ed11b620ac38e817d0a4a4b6c0cc83e50066023a3a2cedd01551d063a287ab0e81534e3cd870ea9a31bcc33b907aa99f1c743a154cd89ae14b2a65c5f32993135c76b54c78f9e15e42dc54a78a66529c29652ad9e920b747b94c25984a128c24b8c42984b307c2488c24918749ac46192aca98b156c1098534a80705eca0154c382be2b7a462d16926e920e607c81811189075e41c81d68f0b1f2c3c28744a9831bcc5944ab5956a4caa462c3d70e4a2312a5fc7cf24e9450e1118ef08107450c041549590de211a95ec7cb0de65252491c227019a1bcc3d792bc8b231644922460f8c1e035a3c2c9230f094e3e9c7873ea4cf06943ae92669713) (q (ReplayFast.packedGroup 6 0x1c7c0bd901d294a03c439f9441022e0c343ff86ed06f2071441789fa928b027451d809d1406027435d9469000e27dc3dd83a5041608743e08a21147a2514160837b297a23a41cc87d30b4e28ac5048a2d02f6542c97649458f760e9410e94bd11da24943e98a2b14121c7c4a2873e8d77066416c8671013a1eec1d083a50692087400386bb148a2aec36a4a458daa1f4c54f8ef117451aee34a86bb140628ea35dd0b914f21aec52250b9a92e28f25c6c0f301e22e32823c04501d13a363e5893a9b2f19743494d398956127c5e74b85933a266c9468bac96ff08a4a5e4ad195be260c4bf928f16d92b363e087bb059a365a561c7d30b824b6c477820729512aee25a84ab17b12a7e11494bd11da24943e983011dca2daa501ca3d095228c24a2c9450dda20bc52049f58d2217ca41ac9090efd075611385bb03aa20d2391d0b90b7d06660cc91bf0e4627d45584723800e1f4c55d86450d6a2a7c3dd819907420e441c1837f260a27d4552895b12be2a0c5518723156d27d655d86450f7606641d082c9260a186404e8a03157619140cc91bf0f764c1404e87c327f227d44fc8b7e95772a7c0cc91bf0daa2a7c3dd8199074e08741d0839107060dfc98280c9000e27ee3e989fb18122edca358af493f70c0425a8adf16da27ec5be4a9f833202748df8a3b01921eec98283a107060e441d3821d000e0dfc3e98a09145a51ac5204a9d828e1fca49cc7d312712a6e9d887f29533054c2734a97a052411c2068dc0940b292452b8a46940744649b594fc9403161499349fb8afa49c24fcc045014527d630c86390d421a94a8d49298f9e501a46ec391235123663e98087096249dc103947c905f1f043dd913a83331eec98281988d670b744734199a30e066233ccab30a770c0454a452595be2dc45b692cb16f9066615083490c32027413d87bb0d2a1f0c33c86710d8a0b3c32e95530d6610241d2821d041a228c0cc8525140214ec5594525800e149436acb7706023002292c53b0a4a2fca0ccc9f7000e28ec5108a370732066229dc4b5292d14963e9822721b61c7408e943c83331f4c11385a721b61c740be88d90e8624a449088f111ba20bc42191e70a4a066429d86d509e2017c0ab813b2a4255d233cc67905420a6c1528349013a09ec4fd84090c8a0d4c5008a0513f22a5c74689f5023a12d46a88d6305ba2a724fac9f514061ae4abc4a97aa7a5214501811d0956561a4fcc7d313f208a42e088ed124a3b9455d8301152d27e63e989f3228627e2502cad1153e0c0450249fb8cf20a841528619013a09ec5c286192aa255acab686490bea34e44fd4a0195362b341808a0093f727ec5618301153119e615082a50c32027413d86790c8a2e1631c86a10d4a2e1298dcd3f081e3baa5c2d11921be44cc201955f29122924acd8a468cf31f0c33c94dd05420a6c152809d2762548c5c284090c7e4c6c20a805107a63a3429680e902d2533428380bb2af64f349d0811d26d22e1a98dcb85081219e4150829b054a186404e827b083a0fc48b0957f2a9228f408e902320ca4c6cacc5549aa9256725c2c09d05420a941a4861904f65544ab5956d0c9217d469c8b84aa9354f49f9d02320ca4c6e229904e9a7311d469c4679854a0a8404e83530cf2014474682d307364c6a9d0ca3d0d72560a98dd3b1223203a40c695489d1b014405c80e88cf30d4c150829b16fe3a341698391073619e2956c1490a2919e65bf863f0c8a1eec3e287c1281e102404e827b276244640c6954901d200649f9950f08ea107423e957f0cf2521408e86b9147919e67b992ad20ca408c77b9599209e02cc32c8b7d0cf24e82746c7bb0cce0b0c05c9573074a082c43a8ec90c7e19143dd87c50f82503c204809d04f64ec40748325009a54e436f87a10b464c6c2228e8d296654f46d6559dab3254f635c9484a7e74464a9180e9279a01449f95523802e009407453f3880e10728bcc3f500f12dfe3e087c50f862dfc87b9178a6d3358c16e8d50a2f30274a91917927ce28ba8bcd52327e62dfc31c86a50d6a027413d82c905864da415391792ade2924517811d1b9234fc6b18659274d45e612087c3009a05a4011802b003a48148bc953ca6d34fcc161952316fe1a9404e829b177e4da4517811d093e358c6a882dd170155a61d3820d0689548e5bf86a52aca52249f986390d420e0ca919568aadf36ecab78fe8aa472dfc35295652a454fce3dd959f16fe567431c86a52aca1a8404e827b0f821eec16c82d3048602e4ab992a50742082c106820f05360de403c8a2f2b360ecc02893f3240956763dd959d2b3f0a841d0559d8d4a5594a44940d05b14fce18f802ca7cf4fcc9f3559ba266566aac3cda32b0e34faacdd57f023a557aaccd02320ca3bdcac3c5f9273555ee77b92ad1ee6413c74988e720cd548ea069488a6d34ab45b74b7f96fe1f043e287bb281e53ccaa8955304a60b6416a838326f655cc00d80bd2b0d2dfeaa98b7ea23300449b44b7faad6548c164809d0f761f0ca7985dd070644645c2834916fe0e9c106834327620c9a5c2c09d2af60a6c5c294850d722f22a42cdc9023a521288cd523013a554423a94f30bea55b41649118aa4702743e087c50f76503ca79825305a6548ca44959796de28bc1808bc8aa4702e42ee87bb080a03dc00e940b074a0d4c105832510e9) (ReplayFast.packedGroup 6 0x38b27fac4f9078d3d1605993788ff71fec1244bcb959e18040218bca9e7b0a2c4024ef1959e49bca0e4e9b8bfe3f1a741c4491e89398e311915e9c5f3bec2298eec9a7347cc2ff86011f4531967e084ff1cd5311602685051375310e36786fa953f0a0454f4bed9ae63c541408ec0973f3e947ce840d1ae52aee55d8fb0971b18645c4c6030c992e1602e931c9667364476982811e512bae57584a3095e2762575c9d7094a27ba568cdbb1dee0a047a44ac395a22bac5618d3c95d70a1c1468eac95a33c9c76882811b1d2b16354914725f12b0e13f8d4e953f017454f4abb9ae610447ce4a9f8bf622ca54cce5303263b4a53cc47d22c1280e02084ff238128063748a98933b02bc9a9499b807e347a4adc659015e4acc069493d8bf23ba2494c05f00ba3cf2490c44d08be3e5a464c22324e1231e2b28c44912b3a6c2798e829113069c2b2937490e738147ce8fa91d821154405c60127351fd63ea91588f57087c731479f8f3e11742258ff48f3f3ffc2248ffa8f070ed41d9841c82a7054c28d471d8eb6069c2b8853c83af075c3c1452582921baa23dd289112a4a0223cd2d50b3d10860dc952887db136c2d143658c42524a176c7c50cce0aecac880bd043507562c6879e833308a41f6409d8f764c1404e41519c5e054449e846f08d6407a04ec525013a0664347839105ae07548d387c111ba556c35286a30d421a0c176957306ca009c2ce95630be50bb63dd8391074a082c1d08353234e1a3ca9a82ed23c600ac19243ed81a22fb2176c68f2ab61a8c35087c1071607548fc82ed0be50d960cc868f0f8207548fc82d72b02564436e855a85db1eec3e087a52ac61b7c599859c83ab094c34682d8813b461c04e418f9c26045c6c7413d848608fc168409d827a2ac409e85250d4a02740c78bdf092a2f5a0c7c13d15e6149409e809d0d4a2e346028007044a1eec34a87c3031e0d241a783a1074e2f7c5bb8ba106fe0e0c10685ad073207520c7c525027a027460286a5171a001c1128bdf0b5a1f2c3dd86950f862ddc1cc818f06a60e841d3837f070608340eacbb5068606943ae830d05260d9444988c9041211ec0be83d525c62fc20c7cb77073216b43e087bb0d2a2e840bd958f07060e941058379061a3b24a5288891192082423c81a7083e156c5fc409d827a027451d413d8a4a1a9409e818f156e0754255849f1589075635286b515064a2447688870afa1f3c11487bb0f821a543e18aa912b6257c94680f3280e2a8c1ea838307420e941a48353041608345508379061a3b2463285351559063e04e89f6827b149435282ed000e063c69c85250d4a04f411394bd11d223043e985a70d2a2b7c57580f108f60f541f68ae3069e07521f6c7bb0d2a1f0c1a983a1074e0e0c1068ae506864cc4149871d25c62bba0eac227297a23b449287d31dca2b8a09ec227297a23a4460888d0fa61eec29286a50d6a1f0434a87c3027a0d241a783a1074e0e0c105820d15a20e640788b85258611ec20f83af07aa0754210834283ab26249468b92827b089ca5e88e9118222343e987bb0a4a1ad43e086950f86075407992c308f6107c1d783d5027a0fb41a983a1074e0e0c105820d15a20d0c1cc8421861a0a4c98992e30ab62ec4ab8922487db1a543e992c3075e107c35a87c113122e5c946842117262e7c1c181bd24fd04f611394bd11da249444388e90fa6169c1cb871f02f64074a4f94a526621cfc3ff807d010208e4368813d062e068c3fa41d591da221c3dd86a50d6a1f044cd899d251a2eb41c183a1074a0d4c1058b9929460de20c7c2ed0a4a1a940ea818f15f10756255849f1885063e00382ed0a4a089ca5e88e911821f4c3dd86a50d2a1f0c8dd8be516fa0f540798399031e0d241a783a1074e2e9c1c1820d17760d0c0d28293244a4b8c5fb418f8d2a1f4c3528be52586107c0798227297a23a42d387c117ba03442bd8421158607545ff818f0ffe0684754855b28862fda176c09d000e290450485250d6a09ec1858873101621b445388b5044e169c3dd86a5013a1f0c35d88e905da0d24a3483a1144228cc1bf838301f2499c51642ed8d4a288451982ed092228c2176c0f9044e1f4c35d88e9118221ac2be85a704f61a543e1892908f2231c3d583ed25da0bb4515917506a60e0493348c787aa1f4c11387bb0d2a1f0c5c488c707420e9ca818a3707060834a998a2a9107018c13045258f764c1404e87bb0f8614941a983a1074e46fc1c18391043a08341a1830d1242220c56f830115e9220e0038883181230045db89b3136e4a3435d488386022df436a888316d924865048007145a290451d8883a626225435dc7cb238519e644692be8a4b027435d837f07060e4449080070cf214945d1830116d514962928af516f22edc60481a5110620cc5008bd88a4b0c0456f834f06021f441128a030daa4c3c2ae8b7101a21492501c4b5140524864fb8a2b124228f2522c67726552486003946914121f445208a21145a220c4908ee49107220c44692e705ba4a024fdd0ad25011aee8d386ba928b164c3d146bb8f7652dc4a286d5128a19e44a280070d762aec3dd83a504161f044fd82c106f6280e11494bd11d2169c54f8ba315ea2de45db839702f603c4a7c49fb845252f44768925110e23a43dd83a504161f4c2d387c1153e2e8c57a8b79072e))))) (q (q (q (ReplayFast.packedGroup 6 0xa40b54acf95d62742472c61b0e5e17ca466c7d90d91232e02880bb01d122ae02790bc913b042c01647e18fc2170a0ebc15f03ad161e27e8ca4897319842f944b7919a22aa216c5ad0b5202cc32d8434882f01248cb43bf80da105c05341e98c0e07a4667424d8b5a16a4ad741e999ee07a42ee824d0c0618242c3889b114a12dc861884f077e324c641845f085a010cadc8c891916150465393e519010efe44e88cb1136430c2ed85f50b5a169c01b95bb077e117c21684b90232239464a8cad26c632aa472c8a5109e2b3a2c3c5f50b0e00dc48f95bb233656f22c3cc931906010c8cd44b79142239425b8c931922117c27c8586896f12dc27c8cee896f228447285f5096e117c2c39553023a331a25bc5f5006e56ec1dfccb32b7a569c08e8cc8849b33dc0f4824d08be17742fa85ad0b56326c02d806d193e0efc44d88a1114e430c46788e507d210b4266858719ae335466d8c9d096d329e282919e993f1824126845f0bba13cc653889b218612dc2168c9e994f117ca0e8cae9937569425b80471935327e27584f919de33ac9e08cde993b14149e04c9b814218fc05144b7849a117c30485ad0b4e326c64e90f9113a232c25b86b91951161e2d485a70b0d326e126845f2ae21ae4a0e88a5109e4f9464f424dab4a17d465980432b7656f4a0e889b114a430c42788a70c0633b466e824d27ca329a126c5e10bbe16b42d48047029200b4056842f19c602ec0628c9b1986093413d80a099bb16b42d5805b00da0fa466e55bd88ba56f2addc4f32b7d569608895c109f213ccad2845f2b4e182465755a5822217d42d685a72b7656f4ad283c2ab7b118422495bcab8304442fa955308c2117422f84492b7656f4adfc3c510b61332adec5db0c0633e464d8ce326c633b2266c5a90b561b3c26655bb808632ce30186091965554e2d685a70972554c1df49bb817600b20f4cccf0c12180c20485e10bbe17742fa85d90b4a104420595b72b76323c66c8caf287601b402195b919d6138cade83c721f213ac27c8ca5233e33bc02381490a8a00b4083821b03d226eaadec5d909c601b42f085df0b5216942d3889b114a430c427842d19be11fc9f28ca5008e052401680c30872086c6278233014556e62d485ab09e61b3cadc89268b0f1ddc2c355bb8c0633caadcc85b099956de22f8cf2ab6b18541e755b3816a02ec862442d8b5a16a432b842cab6309ec05355af816210baad6c149005956ae3f285c2ab5301b405355a78b5a169ca0e95a5aaa612e2ab8c5ad0b4e55c2ad1c6d7062956863ee83a0a78b18049e253918faa16fa8d7c4b509422f7a42cc23b10b130563059391235d28165028a491836127c60a4c5b8462316aacfc72d0f8d49863439260925b0894042892ca7bf03149ef559180ee5642acec6350c5217ca847d08f04f1566e5068087151956665528085145d56463138402ab1f022c04489f6ab0f1ccc29955838bc6176c32755818dce0c8a99fc5ff267d55fe37980068dc31b9437087c6aaf31cbc3e386e50a6904169f48683020a0bdaabac501248d55c6a0e9553096d55ae9fb861d2a8601dc868555f8c3e09da55eca47167a021455e5553919a227aaa4c6db0db21f1aa9ec29b240d54d60b2816724252b1e0428ac6aa671f7c3f655318f661d0aa94c6030c91548639487270be527d634489f4a8871cdca214e4584663912a8dc72b2a2f0fc445182170915542e3f18c84a59f089496755038c5e540aa80c7d52a01540e31d9166aa0308a425a85c0a9fb009422244e38a5201d420240958e5614ca049c4e30ab5000604a800101251c862fe88990da21c82a7cc40929120f3602883cca9cb503c3245493a9261942a66c61f054d52f63f49304a96f03dc17c86b12ac952a63f085c8a9474aa4016921300d60be2a4fc24105f5029600b801f01494a4e28f92930a2d525e3e886c0a9270a9c30f8648a90b522430e864898cb31947ce54838bce545aa3ec5e52a8551ae0448a4080e3101403890c49f773e7c7dd84f51cd9517e02a83cca8bb19a421f4d6f9aea115c6b7545b8c5618dc8b3544383164a8c76b92c328bd50f69c082d2a86b1f043db86c8a1cf18d431491668ff7180427a813b21cd023608b87fb011950ce30185e30cbe46443255407846e0a0402e9373a6e609229ebd3d7285e168a9d0c60d0d2538ae1da8e2aa73713fc5e54a8b8bfe2a2a329c3010ca5455e3339156988b07bc622493d8ce224f29bcc72f2a014da63629552a6a70d3ca5253278e5e533298ec5fb284d4bb63f09182a5ab1da4a7245918eca1642965c73729054b0e313945a82ff16d40bf49b9895a26e243ec17b10f92e363628b8c9c633cdc13f8ee29c5718842f94e1b9c5638c422f8467089a386a95fc44d1fad4ace8188e3f08aa415a416c2271059436e00a801d014d407e11390da9c6338c42278461203d38c671184491c6149fe5a38b4509522cf293bd02324e311ac71a526f802e007c05352679c6a413c22a9022a3e712945b251c38c1a4d5a8e0c06b1cc546ee3e087c30a6a084c2ab51a58ade15ec6344de39bca11246f14fff88ca11ac7cc4869a8ba3ffc25491a48c47188c13948598cb621a448c46bf8faa216435f51598faa50d42df51578c4650ca8a1c6190c12193285cc22302be54c2856cf4d22ae36fa7ffcb51093a2d327fdc467089a) (ReplayFast.packedGroup 6 0x122a126c0a50b5a16a42d585a705f612e43e186a50d620ff436586df0dba333429883f108fa084c10690cb186631d42528cdf19d6332c0a084d311a222dc216842f049a32fc0568875192d0ff63e194dd0d5213ac05294a707e20ff4295861107a2005c715452b814a14ac30293cc89730bec05285a5218a122caa483f107f612e433885a90b0e460c86a8a4e8b0f19c42d485a71866313c25290d518e914ae2d485a7002e273c4f58cdb2306028a25cc3b7014a33cc3058661183112ce1db860b09710bee27580a50b4a169c25990c509160edc21b83f107f613841e584dd0a5633ccaa485f32346090417d8587197a32e42e1898705ba33122e1c5c30a8230d49c545878b4e0ef48c389d08a5712cc27084dd08be14aa26ec48b07f643141db85a509ba169c8c389d68a930edc36e85410be6170c4eb452b89160fc42758cc689c3181405244b3814a181405284e10dba1f0ca6e86a90d5a12cc2f944e18f86152466644b38d4a1aa435687c309d6005c12094db09660f4c27085c3230648f4865858b2a4608346cb853308fa386a270c2410d621a9435680a50b4e27bc4c389c5159e12b41f88957083a258404f915312f60d2c12c8cb68967169c259820d2196275a259c6a50f86169c45189d713b227348c184b312a513763b687c7218a1cbc21b85f287d31eec3dc951683d317942f383fb19d902968c385ab0b4e14ac05284dd0a5633dc53a83e903d231840528485090e1f0c3528217114632b20f4c52b014a16ac2d381e909bb0fc45f843f58b4e16ac5f841e987ea14ac53a85ab0b4e333463381e9087250420f4ca7503d2029429583e9083a169c2d58ccd13d2279c28d84dd0ed214542c78b11189a1634639804725062e3c270848b23ee1f0c63886eb095a051c6038a7089c3011c2d585a70206042c53886530142191463844dd808e4f34242848b086e040c08585f30c6602821fac3e90a56029453a81e90b4a16ac2d383b907ea107427089e718ce137426d93cd090a122c21c854f0a82083c5ed851e87eb0ee41f4852b014a29d40f485ab0b4e0fc41f989e718ce1db426d93cd0be610dc24490c5171e0854081855921b216342c78c73189a2c443298c71083219145b08ac71912112464343e98a56029453a81e90b56169c1d9858707d222741f883f513ce319c26e84db079200b49e68439020e431244ec3b30b56169c27089e718ce137426d83c90a024f34654848b08722272270c4e109aa278467643e98b0e02942048cf70b5a16ac20d8415191e33ac1f48cd88b0f329467b81e914ea14ac2c383b3014a105424292f9090e1f0c86c8217114614ac35285ab0b4e32ac63850d98b56169c4ab8a7107e213846764ca599ee07a453a852b0b0e32948f78ca68b0f13ac1e980550b0e33bc2a08ca5994a13dc6754d5f80aa0f4a66ec1b90059318666784f309f233ac2a08cee9847004c6af452b8b4e16b45ef443d89aa4c9c96f852f0f7e1ccc10990b70be610f42ad40a583d216b42d380a5184614ac650935719b2103c6474c3989c230e2295c61d0a5530e639794de8a57169c2d680a5184607a4201942d19b9029653a81e919ee16942d3852b0772318426a84e1014a274461493cd19da149c1fd876d0be610dc86281030f8e294461c8c37095a306a61cc5a50b4e24cc3ef8c3b0de630e2676d3cd090a122c21b82172b0e17ca052c52b14ea318426a81e9014a0f2c650cccf08163362052c52b14ea318427084d5077207a42d383fb014a10dc1e585f31942275a052cc610a5629d426a81e9079631841fd852b0a4e29d41dc81e90b4a333c2088c8f19da4314107810321b202943279197854a5082052c7df0c861f1c052876ca1b3192497e864c99db1eec35294ed29e60a943aa4ce38c3a4d8466d4c618b56169c630452b8b56169c2958c619862318430e81e9080a4d8466ec011079e336e6678411191d335e10982172796156a295ca75199a14ac3e185498f8211f499085308a5733341fd83b514ea07a42d38549042e431429585470eda005c4e889d7079e1454650c9e1077a333a295cccd0a9214ac1fd85a50f8e1f8c0f487e70c912baeadb8cce8a9333341fd83b514ea07a42d385310f7e1cbc66a90c5086e17cc4e88ccd03d214c453a8439086e1efc66a83b519ee169c472801713ae0f3c253895719ae06d42a4851513c22bac6504cd78b4a08c410d4cd5842a11fc2ad4ccd8a5e14b410b87c30915318e2d485a70b5a318c35294f298a30d3c86c4c35a6121caca864c19a9fa17ca53ad1871985293e53a8c35149e306253acc5114ea129452d4c51894e12cc6284a4f895a293a664d3570269331e1e58cce998716a42d38bf89983431465dc10314e6328e2538c4e9943328466684ff194532862798ca09967121424387c3195f085c29a4cad8b56169c63885ab0b4e4be45388cab895a3132650c4f7194132a624284870f824952653c5530aaa1f049194bf5837a2fd264fc9d112ae129c4eb4c9ba98a12123b6c7690eda17ca64ac6a52189324e6608cbb05ba331a648ca71095a31c2456c1030915133602a83d087d3017c26688ad07d131862d685ab0b4e31346308c31094a129c638941f14e1322e62784a518e9030e061844499031f0c23e853495d72bac47290b702d614d40a3861d1901320e08191d699031bac2f94aeb802e)) (q (ReplayFast.packedGroup 6 0x49e02395ac82430484100812698e30e5c0bd881698df3c0427e8f048eff1bc433a877e98d30e0c8d34c678fce0e82631c76723510666255819898c30e44ad04a458f9a2912626d3e105a920663f38c8485d70c0c12c80f10d360bac40c81248f8b1f043e287bb281e454a625c3010d3609d63ea9501096a09d2618d4c11669301e003835116492fc65e8957f17b92f6e23284631c452e3e0a095a2962305049df475996221d647764b11889e118476f4aeb8cc21112567cacf1c1a384c2248e10959f44547ec844f1fad2b1e2f385e10c9129d622f907e94e32784aad4a4fa9ba14c410d8149262d27c630189e90d2527b68bb846708be387a4f5c9eb1ff6413c22d8e3493d74194720844f20b127a62f185db0c95279e2f385e10c9527862f685e10d2527662f585df0d25275e2f185db0c912746121949e939f3b5c85849cda5464b0c96549c58fca1a9c3e349bb8c0e187420a864e930f06c40fa496d8072072c06b49618bf64e9498e49538fbe1b2249bcea1206613d483848398d3e20e2468c9f50f4122de3f3865091471964340489d95fe312c2be8c4690a3015cada46af847602bc3f545c5a31e247a2e1c5ff2252310a2d5c24f1fe63fb427984f71fb647bc73a45a9827613dc36784d08b4b18349ac454f80a203a22a6c54d0b9e173412fc25f0559153684d8535108a174c2a4c8b5055914d6428909a8a5715f4111929c89c3021c0cb44dd841a0e9a259c72b0a59120638386ff0be510b635787c687fb18741ff40a5a30e02921fdc1bb19b902962d385ad014a2f7a17dc045137509361c792a483d317a438940a5814a181412687b907f653741f483fd085a0bec3dd85a703d2120456785f3086e43140818c550a9912063f3824c87f712042d583fd0b4e279c4f4842d05f609343dd80a5189a0fec2598c71095a12945388c3102064852259c7df0fb21c2a1fdc5ab0b4e0ff4626848113ce27a421682fb049a0fec93984370be622dc63887d9049a0ff42d585a7189a0fec24082fb13ce27a42169273086e17cc45b8c710fbe1c3405243fb890216ac1fe85a713ce27a421682fb049a1eec3db80a50a1a140c1fd84370be612cc2a48c3089670ff412687bb0b56169c1f9848b020618ac648448187fa16ac2d380a50c1618445758c4c88ff08c41cf442d849a16a42d585a707fa31bc21683e9186510b61fe824d0b52169c3f38c8a87fb1fa412643f58466171217dc24d0fd2169c1fa85a9049a1ee43dd80a50dba16ac63782fb07e230cc2f48c4f094e29cc08190c5228e1ee4a82853087eb029436e824d0f761edc1fd83f50aae082c10983fd0b8610b412687b7014a1b741fa855704261ee42d585a70a623132216c24d0f6e029436e83f50aae082c2e243fd8b8a16ac2d3937917e10fd612680a50bd2169c1fa85890a1a2f5c052879115d602943f3959287f7121466a90c487eb093405287910f761edc2d290e10e1d0bee657848a849b0294126918707ea0bec36e86d907f632cc1f883fd19ae14c21fec0a50bba16a42d285a718d21bfc631954887f7029417d86dd07ea1694aa4847d19990bee052860507ea0fec21682fb230e093405285a50b4e0ff400b89e109aa143466683f1193e274466d958d2b5110b61dc83b7076a326a1fed3cd03d233b43b685f3086e431429a87c687f70bec1fa9187049a02942d485a50b4e27b463489eb0a0633341f883fb186613849e685f307fa1efc39594e521aa12cc66043fd8a62085c86286690f8d0bee8c38cc307ea461c12680a50b4e0bec6538ca90dba135429389e107fa14ac86243fd814a1aa43028e2a85f70fd48c3824d014a16942d382fb042a120423f95490a561efc399855709aa278444e8c4685f710dc1fa9187014a169c17d83fd0f821b6c3b2848b07e210b4121824113ae2b3c64f89f1245e261c8eb896d0b0a324a216c3b7014a18142f943fd87ea0bec1db9187049a02942d285a711a20ff41f8848b237613542a789e1188e10b445143fd8b4a02941fa88d105f610dc1db9187049a169c4a989370be6184426e83fd188d24de8c3824d0b4e005c2f0893692a7169405283f511a20bec8c3824d0b4e182c2598017126f27841e784dc91a31b742ab82131902552226ec3f5014a169426a85570416084c64095490f8e1cac30283f509160fc417d8437076e461c2d385f309ba2b3c4e883fd19b6465c90548b78b4e16ac3568c4d094a12b46188a7107e622b2451c76d0be610dc2ac45cb841e50822c3c937124a53ba0dec1bd0ee20de2126c24d07eb461c1fa454999c6328225cc61d26c10936126820f042e040c25c8549219616a42d38a7318ee161c6518c328b0f1cac45145498972093410b84eb014a16a42d3873b0a92161c61986052522228a2c3c4b9049a15242d485a7197515262e5824c8973093410790cb049a12e429585870a6a12142a084370e661cac2d280a52a92169c45b86050a9122de27580a5113a1784388489d876e02942168cec8b870294677845d08ca333c64b86112155161e25c824d0a5614d4666454d983629442568c368a6b1efc2938cd48a57040c10b85a50f8e14ac1da83fb07e202942d38c9f0c0a1db2295c5350a9a121225cc24d042e1f0c2418532885b12cc30883fd87fa10b2217ca19095a2d92216ccd108be33e21fec45d08c6334a17dc6ad07f6) (q (ReplayFast.packedGroup 6 0x17ac4cc402780560ecc00c83b9004e0f940b845eb87660edc218ccc524ce406c2278e1e82e3009c015801902e250b44d14027933217bc1d983b70862009c45d93b91c35009e2ef85ef0e26009c00c93d101d110c64cc8027076600641dc84310a2e25b42f580e927a22b2a66accd51fb52b2e2f785df0e1a27663f1919c8bd71e0c2f785df0bd60ecc1db8e1b0f2e4b4c34989d918ce0d5c8f6496d87720ecc21885170bde177c3cd870d0f06008400c896d0146191c8f6496d8fc61d4464248bba56638b480d84591c3d10c6015801902d10f960b4851a81f303c407c89512822267a06bd50d086222ec76d83b51dd60edc77783b31dc600ac00c83e51bce02c406b880f102a430c45283c30b9e02c4a8840d792da035c5658e5287cb54341f28eb7086222ec76d83b71dde0ecc77185ef0bbe0b1c781865722021dd43bc8f050e1a27563a894dc91770ecc771802b003200f40208de71ca605a40ee81ef252e3c04a7789d488630ecc771802b003244941f28eb705863b041db8eef1bce02c41d98ee3086254341e088a5102a44a4069443180560ecc00c83b909d647a47f6817103e23c021f2d50d076a3bac1dc8eff076e3bbc1d98ee30bde00ac1d4823b0166196c45d886722ea0d6c1938ecd06ba3b6ca8b83e509d647a47808fed005600649c943e582820f0444d90c3119e1fac21883e52685545e1d98ee300560064892c03d0082379c8928e5291770edc777865b01660ed477588bb2a2310c423b8ef6aa1b0edc77783b31dc6112477b54ff83263a02a7ec0350bf64e9484d54f3849a03a2a77c3b707723bbc29c8efe9c5b11442358e2ca95f1f3ca5749939db60a2c6cd47838f06264c1d983b5291153761bf94db8fc60e82a65c5f90cae114c33e54c5852e09da457c8af04fa5442a60cda3296b36cc2298dc8a94f180484d53998bfa4e62a4fc02b210951767ce880b1d81516671180e8a86317e433e910d123d220e30b8882a85b0ecc1dc8e999d3240d475184f520e550763df87a0918715844615411876a0edc97c53e383e2146a41bc381106d42561c29094a79f388c98287e306b1490e112808524854f2e19d8276a78308b497e53bf819207629dac391234d478611487f4872708b41c991e0a72b41a4812938b88a641429c3c7b7074943661c090d8a6af0edc1dc93ec93c71d74361496f8fba0e1ca7f91e292d725ac2c1857d13c525ae4b5857512dd4d4606881d8a64f0aa423d532187024caa984c0d10f79123635883b5076e043424652e1842608340fb52df87660ee483752af8e565372837d06f206213cc83c529d8d4a1212948c1b5252d276696093d113b1425684a90aea4ef0d541d0527386aa1cb41a1820d22991afe25486770d7d222e11386bb11164d4a938d0b1250d49562c18b02a0bb50c482e485b90b61342925c0150026078c0df523d871e0b623cac7950f1a1f1a23cc4790b4527ee1c089faa46708c48a651978832465c0544a2385fe288a905c6c90c3a482a90ac49d167d475e811906709fe3a4a8deccd31c352c2e2b0857b0ae62c2a8ddc37105a91b0e2be82230d850dc6335837105751dce2a18772a33f125c6005197883201b411894d9283654149e9943a999f01b4a6c4b5f8cba197c3e34465999e49dc2328e1e833b05ec1a7819c96b3202c70f4b4f969e2d649858b5ea31f0b3c9604cd999b20e9239bc5d927290fde1fb873729b545de5f58b29060628d2894d4591ded4456a598ab298df31bc72950fd8cba198c91c50d98f9e15f44fd50ab8912273a117c1ef045d3b7e22f844d1dbd3fee943954b1ff5427e2ed9386a0ff2d7424f8b64a0e3083c3dd82f69fc7114c7f14ffb8d060bd27f6cee31dfe13d47294fd789b238ae0c28cb88877041c21d47038dfa1c0c2f94e23871e4752709cc01095628f258ed2870d05287658e830114392d365a88a9116aa2d3459c909f16a5384603680a09c1b1f749e74cf99d4213fc83d4cf7853e4cd2679c231026133be08d81cb000533b62d1859f19d7150428d4ce3a5c2168a66fc4210b3d337605880d2995717a46554cdb876a0fdca654cd9841e0be266bc49516b533567f4845f1fe1334e08180fd0885334679482dd1ec9331e224845320c933166638cc4999f11749384ccd8d4e0272665c2d901720b4a663c44908aa38d2662d04f08c238b2157c35d276a0aba21dc43b2189330e30090fc998300f405780d3101e205445a88a5055a173c1e14825808211ac27d8825078532fe3cb9592997b1a94ac24cbb82020be264ac103192932e639585308a7b069c29e4cb7844615942df4cb3a39a083c862866121a932be25692cc995b1cdca5a4cab856a474a4e7c9cf1e75329e2228ca727c5151e3348547088932a631a9520994f4f7c8c68440994b17942ee86489947151ca2e4ca184ee477403782f6993f011c035829d014d326e2a084e6900305ec400935297fb088406892188cf3161449d81d90ce220cc33c82d283b306941c081d88a7b088c2b2939117fa14f20f4c5db03d1325e00980450092492a649c2a51fd132468de870c991f0b74a0b4c8b83ee4d6c0fa4c8982e2070406b4c878bca17743274c8187220e922d9c5b3255d224e14d8c60906f4a040d28893106e04c406492fa98ef1774349424d845a093263ac51f282a146a639c6cf02764d42100c61107a5) (ReplayFast.packedGroup 6 0x4f44960887b93c20b4a43cc37504164e1c1bb483f84461aea41ac61f053a46da3dac0410bfa46c23c1c0052a051a7ea67921b263d17be0f785eb817649622efcc3b15fa15c461945d397d212d451a45d1800a1dac3b7959c8b2b386480181cd1ced04f6a91813c8b0f156c2aa87650b4514d6301869289a7001437f870704cd132e2fe83c4898f1f541f044c586ae3182261c7c10f4513063e791e6884f1c7c21344bf8f7e1e8a246d1d508fe03a221ac587257910ae7238e332042116c7124427869e53da1f7c3950fa20fba211c7d118a10fbe34c88e087cb124446143e1844e51021efc09d09090f763ee8c8487b70d4400343d9870248321ebc69f26ed0ee641a88ea876f1f74640400d8dae00321dac2d905aa0e0c15d43b384460ea624e869922b10bae3f183a484c31f8c8574171810a0baa07cc4ad17f9035e06892d680571cb43aa4027804e0a241418eae804f3b0413f8f1480431804a4040198e5a0d02007c32b171e21e485f8882801b05041ae831710f645d2005c5fd0bee40ca002c0050bbe006485e800505461e0a002c027000a002c0068783076a0a94881400d8f0600642048021014d002e00280d7004e10243c1802100320ed405180a7022209ec005800f1dd6180402194a7109a204c8dc802b001a38a2015c3b9076a4124015904108920f1c27584f5210a3a22007c7830032009c2048021014e0a7413d80a306920014205800f1f6238d47a48ef700c6185c30080430a6a0b747b980d3858611fa007c027000a102c00587830032102401080a7053a028c088803d08aa02c47d88f491dee034c9a593c4801b115466e400b800a009c1da83b7207e102c827400581ae009c01583a9076600641da83b70772405480d902b1dc603e42758261000a130c262800b1c3e00ec058800f220a0034426842710263222007c5ef076617ec2ff9033277240d2006c03b046e132488283e125e5002e07c826101ae13aca4f400584c2035c1d98ee301f213ac01583dd0766009c771800b2066098406b80f907520ed480a83b720360ee481580050cae13ac015800f01620f6a002c6570bf6003400284c7220a123442283d9218610d2005c26101ae0ecc77180f909d60ee481583b720360ed480a802b00320f5c0b8949f1c3e00ec1ef85cf0ba617548828845109a229c467881309a6002c1f7842319110f7e1d98ee301ae03e42758261293e387c01d83d7046e0ee481583b720360ed480a80270752003c0a084c71f9234b481a85ff220a2114861884107b210d20b8c0d704c20f5c1d98ee301f213ac1dc902b076e406c1da9015004e00ac1d483df098205c400783dd80760f6e8428e1e87af0ecc1db83e5203505c61d983b720360ea42e7865b099205c2007c23707ba0f6c1eb800f0fd6235c422842a87bb08dc21a83dd117a22e41ef884f115210ae2e884d287bb003c45e843484c3009c06b83b3076a40541db901b077240ac77180f92b1250b427585ef0bbe0ea41d983b90e224ee4957893713520f7425f848c81f30ecc215903504c23b8c06b802701f217ec81984cb0a22268a265c3b3046e10243c180210032562474084cb108a56c499444cb87720ecc81581410dae0edc80d83b5202a0ea446784cf07be1fac1f2c0b3016205c207cc3b9076640ac13081410dae3b8c11b83b720360ed480a8027075203e4ac49105108a233c9dd84cf07ba0f7c1f2884081f30ecc2159035076a405401384090f06132c7ed8c9f1dc63cdc71893c301f110ae1dc83b32056098477183b720360ed480a802708121e0c1d485ff08563a042658fdb0b2a092c64f8e308b2b0ee41d9902b0f0621148c58b8f0656327c79b44cb88121e0c0108019054a029a264c2370b2909861d983a9004e0ed480a83b720360ee48158ee31f92098481a842b0bfe08dc06b85ef00560c9419392e317ea26a44d583df0996132470f8595807602c494a44c9876600ac740801903de05a2215c6cf0bfe08dc01f93e50276211442788cf099e13441ee83df107e0f9621587ea84c30ecc06b82611dc656242f7802b0bbe0ed41db83b9064a0c9c9718bf507ca48c41d989d507063fe20b8c1711c3d123611b85fb0cae4bcc88243e587663b8c11b83b920560edc80d83b5202a035c01383a90f2e40cc2fd8657135626a488284c907ba4bca130c02b07660edc2888d2d210a386c4e940d7804e10243c180210032035c0514171858e3db207cc0630c2e0984194832b214a3f2207ac6010f69035e01383b3076a035c7718eeb08163bda06bc11101ae009c2048783005600841d98019076e0ee4053827b01f2406c815853902e20f9428b81690382039445d8e1f28ee000c2e7880f218603d21f2c3b70772277c9ab92972522154c4f2820b0f6e17244b5417187720ecc815802b003213ac278816f1d0103e63c1801908120084053827b076a0ee43008043213621348dc80f9078e13b4824840b20bd03e61db845108ba413a06bc02707660ed4818904b0816418a013c0d71332009c0b883e5252203244d580e512a203e42b68561138648dc4d840f981f21e0c03d85ef0bbe0ecc818848d179626c427592df246e1c4a1f2c1710192009c4cc878300f615740f780e512a203e424689b1246e16541f289a2891b12ac114928a81f303cc07c899f091a26121f2c5ef0bbe13ac389942c82e3)))) (q (q (ReplayFast.packedGroup 6 0x459e2f285dd0c99454630b8840862f1b5c18b4cf1883a1874325483f8bba192a048c035050202422d8c013088114862f287108423148410845afa51a20fa290c38f0a4233c42d785b122a1458e1508f0ca2a30e442cf51258a1e511288fc46d101504fe14d813e847702bc11d805d1816323a887c01124f5440e86188cf239d440630482972311439e1958b8ea18f187ca6250bf850a4eaa85bc61d080d42d614594fca093011c0b44cf58c3e1932412c1cd104933a601d933e99c304642e2412391de207409148c7a2de5272290c8c71dba1482531ca630ac6296a629c17d07c12c066298b090ac62c02629c5650afa314a290c5210b5e16c464cc92d17b9231e29085af0b62246a2dac5b50aee231a2dacb010abe2bfa290c52119323382290c5210b6921ee43d8c049933112c67445b58b6216d48a48cf508de3262781c63915961b243168d2c832b1f640ca45238e4a148a65ac01323e9324e0228ba498a3324c6dd4bd58fce1b824cac6190c0e1054ab2840326f246624c8c6091e050abe36885f70ef2196437d8917116a462c157498f827613d4267498b8a1232324abc6050ea248c24a6cec917e924b65ea8bd70ada2fe243dd54f15e5096682489c1129a255c122824104b2262c656887b134a001c4ae88338f9624b212cc94d027a0e3c4b38383131e41244e082591066412c4ca4259827a0e0c4c78957048203644a682fd04b232d41c78967034a088407883990ffe05ec4ae495792ae41244e0495792e6255c06c894d060226444da4957929a255c4b94991803e08fc12080170c8619140518991054e001c4ae83530f9631444c550a98fce43524abc99512ae42a42538990a153255c4c8801f002e028c4ae80871ae1255e3228995136a255c06c865312cd42962378fa0a10b1cac3aa41238452048a82dc7d50d81412e110858526a1035e2bd80d6a0930e4409e47138c0a1c4a533c07514cd40fe31d862f0be524fe3ea893ea043042c016501581ce037c4ef4ff9a5861224ac844a18942518a7f6c6610c1a187420a83cf0022004c2018405088a11f4472876d21ee1f1c32487d70b493c1622f880a9e070a848c4450b8a164d2277fc13b09a13bbe2f385e10c9d3bae6e4903308224192766cf491aa2104479b4eb78eca1e8211bc23726e51afe2bc86be9d5f01540a4850902dd215e42b88829d13187c12086050e9a4384aa48e538cd617ca381c6df0c261ff4191801504c642f2002c0050e0527d600289f49c8f001494d4ca9800a32a2655c0051955049e00281268903001424042fb800a0bea468c00511a130660028c188edb00143b6443d800a10f2472c00511c90fee00283fa930f00144c34e33800a528a718c0052a6906c600281b09c5b00148734e29800a5482712c00524d13866002945a9a8b0014ace4d2d800a4982673c00522a10c76002831c993f00149e64c89800a447a63cc005280130ee00293fc987300149924715800a1c52619c005262d099e00282668d5700143554bfd800a497a57ec005242d2b2e0029204958b00148e947a9800a1ea2497c005125d2ad6002919294e300148874a57800a45c20fec00503f92816002916693df00148634183800a060a4f2c0052169277e00290b693bb0014854402d800a00b22f9c0050be5276e372854309d1275600290e10cd612024e9c7770cfd250e17882d49207250c48186f493a300fc368933e9397116c2368f3087130e240b449a38446268a4cfc5dd133d272611194ae933b1f344ce49c78bca30e20eac76503a9271602193c49387295c5024875817221d24dfc7e324ed06e62d789c4812706e4049443b8d5210ea052c0a519cd26e600282db01b2484a4d8c39728a926ae113905a81ab0d2c06a49a984464822391c2290e45268e3e78ab4933f1794a9c499d860226e243ec23d10f9266601d899c930b2b1445649818b02469235dc21f0d7525b61a78c7892d7042c8bc4959a31a51c22f8c5f10bc21d443864957871e04f233dc5f90cf525564e589c90922271a4a8c103218922e612c8d44827b04f476e88b891f723ec97348e1841a0d1a45ec035280d22a68e6859e90f7091412088bc827b22a409e86b5047e090c43d413d827a26d246bc35729b507e611681f8917b0d5400c413d8fce4c1409e4597850e3aba2c9c2f30b171eec10783a681b326042c580d929aa165c2c9849f117a25623cec7bb259103663ce897313024aa43e192d1131626042c592a904860904179820f0f7636541d392fd069226d44ae80070faa0364a2748c39efe0d747ad45938b2609041218d9513b9162e2c589ac917b09041218d948f3b260412082431b2a26042c994d50f3a22f42cb8959093e277245ec98104860904a6a827b047e005c7309163136a0c0c4a6479d9302535413d858b047e0904121801713de255c18185971cc2458a2cbc58b1302164c3ce859712ad1e762c589810b2612d425089da8b2f12744aa4593821a1ac44e8458b848609044c082f32552083c3dd8d9529aa165ca9185c90b16164c538458b9302535412082431b2a4aa43dd82f3041e165c2e495230f3a162c538479d9302535412082431b2a4aa43dd82f3041e165c2e495230b42556c11f82430f3a0b422cbc7bb137e165c4f08a71047e090c9bf48b9847e090c454952305a113761a0833f0f721372454c23f0486) (q (ReplayFast.packedGroup 6 0x2c0e8c993728ad716d46278c470ad62c0a2dacb0b0b6920e659d8b1b16c22d6c247883895b72d8c2b78ada8e17473c38543e5964a2c845938b2f16320f9459651e9a3d2561c2f94dd1808237421dfc04b077d13660c284d88b37167c9f1859a9bc71d646f151c18d4e4702789cebf1e2609fc7c6520b8832482a002c13d000a1e8298dd08d029a146a7b6d31b1ded3ce66b184111ed93a0e7418f389a6b52d46d244b79e2a3e947d48d3508ee12da3f7cf3308a63d0232dc231010502ce32d80b308ee1fbc69a55a38886386aacfc5f328021b9ca844b558da23bf259ccb3916a22a440ce8b54ab3b3adc2d1558d85924b024edc9db0a35560630d8738aaf31f643d05571882246022efcb010bbd556e573857b178d38068ae846108923802a14cc332851392e0208e4aaaa70d0caa287b90f8642caaa7c007154e4b6c5eb4e9b8bf63a6a4eec12b13b955263738d44aa8f537c10b90c4aa8b50041a1553fa1f60a9aa9cd197254620d2a9ac21704a954bea008346aa470b241535521845a5082a8cc66f0be553dea7b82a689b313642974eb185160a1475843ed87da167a3b7c76f0ed640fa4bed1a522a525ee04c925692ef54fc597496392ee25f44bd89a312c5545e903930caa271f443a154c38fa61f2c63d49dd825242344ee4f0996e6530c54a493d8bfa180449e8f08aa2318143c591e4aa1b18148e7870caa07146c74c8aaaa9ef187c84754efa39e1b8428d54e582921fca94ac6dd25291fee0c987faa0b3114482c543385e20a9a9f8c7c30f761d529a1c61d2b0d492e3e39137a26e50ca773d3f12685152e7ed8fe9082236421b9c3730a96492a3b8c7711dcd53768e792d2831b006c0c654cfa20e03daa62c6e123bd52be0878a56a94f0a3c1418d5095f7147c2a98e9915f5528e74e8270a93f4b1451d5481a8021f1aa3bc06f04ed51c61778346a8c70cec3e3545b89f62252a2ac89509fe40e2a20c65f28671dac2f9542d9d322f42399c5b30e6617caa15c57d15d130b6558834f1741309e5d3834f156d2bee57d8c2d1852474461354119556001c5cd94a117d1503e0038ab725ce2e9a7fbcff71b91472e8e58d0a9d1f1db4a894e85829a477a6eece851d1d375e6ea8ddd08a6375aa03c4ff09fa40c2a00c7350e6217ca216c7d705b603643a4842d00094ff633487c6905b20b4a264bc595ce2f345e48bc5177d4f7633185f2831b008c0c653cda2de28ea9e5c1551371379e08b8de6a78b0e7c1d0820f25414f0e81d942ea7731a0c70d53ab827a1f6470c87a0a6a318949e54ff783263a8219ec6e7067a2d7c2f945878b0e16723cfc79f26a23fda9d1c7d70f414e7e10a820f03ed4e4e0f581e104354e1e14d91fe8ba71eec85744bb8ba62faa25bc4b709754dde30187530d8e47fa9b9c18d04354d463cf9350a6af13dc2e1431f863e17ca9a8d00308a23ff29a5ce2915694cfe3c791cea64b0cdc8cf5317a39e17ca96fc603027a18ac3f386c525bd4bcea878c3aa5bf46642f952d7828e00b2968ca3513ee057c504525f8eda497a964c0072a5e2a5295ec3fb0aad4acea8588190ca14abe3b68552a0a31ee43e186c89e9700fc2fd91051092442c7a58f75273e3dc27a5c5fb11461ddc8288f4b0d663eca955c039104e204ca15529b837e086a66eccdd0b9e4a6a890d12113a541363bb85c299bb046c01d904d19b94a6e08d80b12746337294bc9df0a5d337601d8cdca52b1caca6f52918cae2582945c48122e949ee7c78ed304fa3ca293bced11f1a09f47935269aa323ec2930d37d0d5e203a90ac28305123ab28cfc6e70649126690a92610932467a930d21517c212bc5ef525f8cd2111a91bd05f1f9a3dcc800800d209d48863b68558a43717443e352178fce469290acbc9177e12745e352139ea63c0413e8fbc8937551424d84b116b53c16208828b1e094156228845d09f24152906c60326b145766ff8f99089e3e5a7b4d40d267604d2664cda90c1a332257bcaf712423eb42248fa096bb1cecabf857520f1125e24b8b5d14222d14456921496bb12bc24c8a19115a2d6a24bcb4716ca286c24b88ad16b9271e47292ea90230ffc4e388109d4f0dac1494e9d80e601bc10d4e87842a45747b486a90915263e367898e99c300dc2308ce09a5717f4695489989fe226441484ca9cff011c8674895912a3a1c74e84f91cfd3a1e27684ef1d0d225644a8ea6a1af1d9c1c387a2833b1f4ca4c90d703391d061a88740a4131d741c0852a8883110c22086690aad24be4978534a40b0bc4ab951f5843606c48674e53825604a458a821a97ab49cc8d886e71ca52a6654c8d3e842308445ea4a678422299a5d2c2111749324e1088c929d1308447444fed84223fb24eac21113a947b6108958096bf08445af479584221e52527c211149d10b6108842ca3d30844abc51e784224f728f2c21129c9474e10895468dc3084437051cf84225522847c211211d46de1089432a3630844acf51a58422503a373c2110dcd0536108814c977308445dc519984224aaa8c9c211244124ce1088932a32308448f247a984221ea28bcc21123212ad61088ab4a1c3084487050f7842243da89bc211226d27be10889eea19f0844867508d842242323e3c2110f8d086e108821aa2eb38a43aa4b15842207748674b01962a2c02035c06b053a361a8b8c4b516b5) (ReplayFast.packedGroup 6 0x1a84053895d254a0b64105887506364e024aec3830736325c0608ba492ab029c054465ba2320b52311cfa31efa3af44e88e66814f461c053437d8eda43da18ecacf0c463c4a053cd3506fa463c960895d06fa0c748fc80a7058648bc4aa950720a218ac32d8346967711a47d949c1851636ea4d6cfb31b7a0a2c77c49558462029c1be82c3245e0374071831d23f23bbc0c189550bb20c748fc80a720a254b24d2c34328ea060a4aed2c106fa04a4095807b01ba038c18e80a7059e0b0c828922f28a601ac6568b3b06820d24003895d134a26b43e9901e867f5514120833e8ab3156c2ac85010b45259e01c926092c70d2493a437d86fa04d24aad5170c9d0df66a6868d0d0e541418e80a712aa45cc1be806b047e54ba4aacd4d0d8e4c121becd4d0d8e47e4362920b283e1a34343868f0ce25414a0d831d014e45cc03583470f7e5004121813d06fa0dfc4b1926912aa27044b389a3135935368fc80a72a0a0c7482883472382244269ad233014d2bee16a836b05750c760539233063913c6278945b205d0db657d836d1d060a1469a4afba2aa42b414287ee863b484c854831c95b72b6c70492111c052b6e56d8f9908da3ed256dc46708c23e824bdc2891ae520666c7828b1da1147628c83d2863b0c7440c436d9dbe1134145827d1a990c763f3919d07060a4c9e8895706fe08c456d80e501c6350c1b680a701ba03249098245286a04cc488921701fe30cc350954b063a337c30386370a3a495ca7c8afa86db029c199833701ba0914071818323f204ac0948b3b043625ec643836d25812b6e56d8818989b006c8af436b85aa0dac16c4adba426029c199920f0fce08c48ce8383026a2b6c62652518fbe09143629548a427463c90952218d8a1b1c30f959ea427029c34682450d0e50048fc86c50d8e43dc37381351a5a18ac86d927b258148062d1859f0a8a146a8fcc0a706a62062712d4751c49272682b89c920ed40e62ad85012441029e0538818a05b1b842984b1783422c5c2bf8b0c863f04f418f837a9ed33ca47c782851b213d2e3f78f4c9e87093c9034eb7a7b24ac488b4e3fa04a3a5427f906a95b7541417686c890731f7c3aa46238eb20a24700446596022b6a1ebcf8d1f0e11846fe41a18b02161463640a7a7a2029c152846501ca0a6c9078643230e06843f3919d04620e0c9288b7707322ac45ef8ba1180a001c5798bb50b5a05ec3e5871f043e1d741eb4465a05a029a225c4651c7e418c230903082d71e9c75b859c814f4f440b580a706b21f7c31190d50c8250348c381a10462495ca448bc6814f0d643ef862321aa05ac320940d0ea21d2c07180dd01ca461c0d08835287604ac094926f014e483c97586c900d2552c10d92c10592433c0f185a3178e401c5eb87f1107249a413e921308963d0a57ec76d0dd5188e8c7816ba58204d41ac864102d620d4a2b920f27c20b541c195730c4505ae1ac87df230e0684343868d0c8218a43a587510d8a04d457e8f6928ae49bc3e384431a8a09343b686e10b3e14540b58e991176311a78bc70915950c7e15c831f06f136aeac087c6992b1b8495744b793be14c20d0d2c11e2e068481c82cf054a0b0c917864505361f9c11890d523f2191486a940d01ba04441fe84b71e961b2225bc6b51b561b245df809d2a96325425b51f9aa0e414492b8532a3772b2ca8c5039834240b615281349e9702747d84f1786ae0682761c13d1c5a1d448fc41a1a7a206826dac46d08aa36d2060c0c1057531e66a08d751e2e0a047614b0fa0725154816889492f316dc5878978984b145c0a6929293b7276c28f41a183420d625d9c2ed05a92726229845b2062503471f4979913a15d42bb8b088c4745e49f091ba8bc34f5c90041a18c822bf40d082410bc208fc9379483026a437ca448bed12f106863208afd034204d47b4862913921a9c311913f2b1a550c5a7d48917da2c8a4e4c7df034204d48c786c88343190486d945715fa50ec5a786a1176654ac31a8acb0d8a20d49078751267609343ef85b72a964674118838318264124190837f05da325c16a8c79014e03241f69193034227248328ef71d26419c8bd8f4a939330944e49536969f20d43208afd0c5218d43a8933b28ae436c12687df0b6e1b2469693e9042245e460990490a363a643b685a3169e2c049094c9589224fca5d9c635138e0254071950495fb1f7c64a941f0d4a435433090b30c521d2c87b8afd026a2ecc167813c95fb515c937876d08891a2e34587d915fa28142d95257a7ee50ec92b47338e661f1a985c309292a0922971c38113453b667658ef51dda3ad40068ed8a4ef1f643d252158d4e188a803cfb11f4a102c7ce4f13a4ee48547894ffd9bc63e3a758c6370be5354e6e38f0105163ef2070c7791b81036e06d80e1005935067588d5304fa35025f6c8af17d93d9e7ce88631d811ace7c98f671ffa3cbc76c90070d6639da93dc36f23cd009e013927a9bc736441458ed2989f1d943e34c198f821e921ebc1a507ad2ece3b68669183211148a386e5003650fc65c8404975b1b7c565416b808e436c0b5427f851a09fc6a84b61a7fe2d825b1ccad25864b8a5b0d2c3261a0ffa272c4e51d312d6e5d98bab176a4c2c5d64b3b830600b410d814f068d2c6e0c6821a96170fec06147598eb2378c6f041e38a3e146c0f185450b3d))) (q (ReplayFast.packedGroup 6 0x121c2c584849cd32f3c5ec849d17ad37bea3691af27993316600849117c107a60f49592969b3e6475f8fb7273639a2059ceef016505f65a6817d27c233148b982310fc633cca85806b074a03f43a582d5070655cc7634cc582fa2d3429f8603198935365698b2716620ecc5974cc5aa163cccaca4b4da36614fc0be8b4d13d2279c8b98cf301fa42b41da4c819016408a5a6cb4d02f9054e0a38152980f12647d84b4da2e601aa0bed33b02f929c63f19304944b2894434417da30e05f250ec761166228341808b188ec31d8417e830316f11d8651e82ff14411d6643b950e82fb47a429f817d1c362d32176c487090a4a0c107821705d912863f1872d22b90c761f6851a82fb02a40be862f04b214fc18e87470e9a29c218ec53f236647a48cb80a902fa18ec50e84a1063a3202250c4850f76301a18ec759063a1284933475984b21f8c3ac863b0ce218bc79991c10a6a1d849a583910d2a1e8c1d2855d043a3314740827d166245645974cc590d233146a64c818a7e2d348f44a7196be29c2603c487090a083c6408d96969b2f645188303164928760be80a9236646dc12c806b106a1cb450e89430fc649cc3e3876f23cd2876054883502fa096439687e306aa49cc6f787550dbe40fa0bec53f236632d40be82591c36180c8ff90ac82fb14fc8d991e9232e27a465a825900f6301c856817d090e121494182170f86287457d834682fb14fc12c8cb52366465c856883f236e01ec0be82d907060c9c26e8027169905f61a48359254605f2856c9e9107e487c4f88c3b0fba0e448d282d119b21d9c15d4c078a7e01ec85691ff180e0d240bec74f02f947a699d918723d10d361a68aa0a3d33ec47008eb98a7e1d3a6f7c72d16bd1d3e5ec8a31096a2f5a3a4c74f0e9134e669c8eb88f5b1eb48f444599c6a413c22c90629517417c8338ef716722a2c7494dd5808637524e5c9cb1bdd1c860e58720a417168c96e859ea3fb1f5c3d15003a00638dc0e58e94a37b1f5c8ba4b87a37a33ca534cffb171528965128b8714d147e60de896f212a167a8efccd319e54706799903ea377238c3e34f41a4e24a0a71fc5731c7d3a067408df308aa3d028b8d1df1d3103e63e880f8a0ff0ad48dd50738bc6176c3264f7fa5061a0a763c7c719760dc26e8c03d1ba1375601d803f1ba93ae63118863078e3b1c9c48eb89ecf31947b34b8ba7be06f49bd4b399d2638d40e59000943b2ce450e8b8b148647044fe4c47a77a4cb241fc5e5107d2e46276907296d3311c52c84b5189129fe16886630a6928a67bf8f92944f40c47788f00943b287451382ff060628a2513cb9105fa29fa512c2ff0606289424e8a26943b28745b444a1a8ca41fca3284a122e147c664f848aa3d71aac17c51c1833a29725c5c2fd06062e2a7bfce031cd2072c7bf426b84d61c527bfcf991efe3edc44c8e68a37709b42f94e25a802389263bc5e918ed46de00a91ea9dc7198c9d04627a586189c4ac44e589d613920bed54f17a605f45534c07849e301c55347498e922d7c2404bb99dc6077c5dc518f8596319a8aec3552ad1455610681f499bb113c66e48118bca204288dc0352759435e3ef921a99c3104467050bf80ba42fa269c54109a53e9e2368fa6930f04f44c3408d85160232856c29d2a71415636292f29133010444c492f8cbe24ba3dac4ff0f69391e9548e469957176c6554cb38d4232ca390c4ff0e41267e2f4899e84cf15041334ac58a822b12817c7d12985407e11191f09fcf0a6c9bb47698fba435a25cc4190971024e3b480928a83535412c44e78a8214042ed84450046177427345c5806e1712264c3af09913f8e3e892ee9f4f1964a184c7389ee31ca400c3971001023601a808c93571f4c4d54fa387b62cc21fbc3f725451dfe3e8877e99671f946594859875e2162799c65d236d339e1228ce69e63046c6604f13a8322d42740cf331e62113c6f745a183d6168229fc0a70a7e011465a94f28cb73f6c88d8fe48b430784649453f814e02a4320865b0a7e1682059cfa51eba3ec47d480b31e29168632d8687014e32d405482590fce3a04952820b0d8a18ac20d92df0b4234b49cb8211239e33648fe94ef28591686952820b049a1f9c34380a7196a02a436292df272e33648fe85a110693a068c3824d0cb61a3c338837f0706268c32d80a71d020d64126839b1dc61f9c65a85a101513bbe7028fb1089e3ea22d0c687014e096434694010d1e1b14315841b21ee34b43b694ef15d6168445d4ee3a09205145dc49a397ba2eac5eb89a315d106864bc81a116193a0699d8e80970f0bf45c34e818cb6319c16287e7074e083c12a82cb230e029c05486410d1a1a1c65a807b04b21b14315841900d6567c8fb84431d020c745678b2f28d212ac9334e019c0245747d384551c053b7e883826d22d93a0e7608ef11f3927b64f690331c8211848324e81804e2ce218fc31f08be3f8a18fcfe708923faa0dbc1b7063d196e9f0865a987b311c61e849f14b1399e818903509fa3a02663c0a704b246ea64bc95d198e1fc45e5905520ad2576819902308c640c232dc9550c8225741ac89110d421f9c9829141014e319c1c18c970142006c15d865a92bb450403589550c6e414405382590fce4c144888acb2ad2257416a8045223202826a6cee304fa3cda69acf9d1cd63b049cd8fc092bb) (q (ReplayFast.packedGroup 6 0x3d22649c48b0216361a54ccebf1ae20a347c6418fa392063c7c64065953201947804c75a34a17ca13fc27f166531b630391fe967b2cf4612ca1109562d125edc72b08092e96229905692771f4c49d4b55a53217ca586d4ff1b4511e628d851f0a4e11e2585c61f19412c1602883d09607006c0df8e9c868350041a04a75aa124772513d03f144b199c33590e093cf4b0c20e45979ae60a34760427f84fe165a4e6ce9d1b0d1c4e3a68747156a473c38949b5951a2c8c6c88651010e26860538a0c92f714341e5462596460f6c55242739dae42c4296852f0c4a5182138c97b1a7d06264e68271258609cc0c4958691b32a3446c8a0c8feb1a6c3fa49819d4e46324b9c61d0c99165e2cb8d3e86972e54552834b164525060a5832687471f8c1d14895895a12a451d4623993e12122f6c1cd2555179e8f383468b43250453a8bdb206e119c710459196be14d229fc9811619124e254849317bd07ae5aa8eca83c73bd42798efc83c31f543e68c6c82fb1e3c3c3948080d31ac4ac240278426455200fc17d003e536403480a9008a394c99d8026829b128c8f940a189463002013c0a1003e02a4976801f01524acc00f80a9014e0284013916702fa53640368069012a039409591930252011468d90db0ea212844ec93d1058605349008e611d0a13c458540278142007c054817d004e0b244ec402782fa007ca6c806d015204a405380451a3649bc8b381e10c0a1d448f88fb1004e21a20f0c01f02fa536403690071a69028600f80a90133029c328401f82fa026400f8259160a02640be853f027a0b3c06c8cb5083602844b982ff1369053628f851b03c6167c26a8b028143279c12c85e70142454ca8540a18e76091411f85ed1342319463a8af70c4502660be8099014204ac094908d2155028604c817d008a2254050409982fa053409580990a7e4294302883f27a21c320a6c17d008a026465a814d0ea251620a6c17d008a028403391b70132181465a853f0832106c4f4883f138e47c40a6870d0e2244640f584430b224a4a0a6c17d0a7e20fc02280a100ce181420d8ba50e2244640f081b5184902660be80450b4202640be841b19262894855908d029a4c6c74c8a270a7e2c2c919817d008a20d473082c313b12c2e7598b28944f106c0be8c93144a42ac8468409008a46b469a4a25813205f40228f7f0141188e3118d3910c6392a04cc17d008a02642d0c12b014208b488c409982fa32d40228c93013242348558895005902668c385a102fa324c29f89e9196a106c0228a2501320394855814d235a3a6420493d10a6a168c5138c97088a2c2c22085570f824922513c5a3113a289a512c17d008a2e948db915d0b42324c29f883f196a106420d91731d0a0114074930503c206d474387bb1b5a121c7198a24a2e74a8c97587b92a3945760be8045235a457265ac0dd196945be1fd855aa2bb102420d8d348b4305f402285a10256028444a817d008a04ac050841b0a3e07ac88c45a182fa106c0228c93263642ac0508ba50b42077488c45a182fa011420d8c93263642ac050851f0b424462855c09917f9268663289a0a14b1d343a883a6a0bb2bdc5e84c93842a04a46494b05825204ac5824f7f8fc64c1488c4eefa1564b0a67fc5d919fd0d36003834d000e2c7c1a78a8c9cff1ee41d047bd839e1ef2582d08d1cfe07b409e80da95c32b8417f8b049d733efc7ce8b0f88be3ec244ad119008a07740f28ba489e32c3c44a84fd09e13ace5b982ff17d53a0e55b8a8308f62a8a73dcbcd175211ec573434d86a20d326eec38f03f5375e6eb8ddd08b611b473d4c9b87220b620b7d08d02dd053ea0a85e91935052e0a7814b043532061498514989f167c9494b87a33e1112334c39b07064a6a217c42f1bfe42947cf442f885e11a42358e08885f3f0c2368e06877f2b6c741417da2ba05f41df8cb527c2465c21746658cca19a48bc89e889774b441819114885f313c7bf82d4877f05f433091df196a05f41df91970a7e4fa49418a1c87bb320477b43bf9f6210bc78684bb02fa14fc1ee842f077e3c3425d817d0a7e32d48df8c611bde16949418c4e87bb45cc23f83dd2376169416a442f897614fc75c916f085e542c4f48b86885f3ae48b78adb0a7e05f425d93e12366465c65a9187085e3bbc1418289250641740358eb2a2df14fc0be84bb22dd46cea71916f98c24832856d3f129e938463e187bb289653b2635c4ab18d5313e16a866d0769174e3ee8c4e89774cec708817d0976506ca82823119e64f4c07e8cd32a9619a48bc44bb9c220d543f191871d7205f429f8cb5236610bc7778f410ba61d443a5919f18ea1d848c38c65097533ae675851e8e0b1c14ac94e1182fa14fc7088cf313d2334a708ceb902fa14fc12c8cb523663bbc99d89ed232e4a0c03590ac8ba7011c70885d29d7305f475c823119e603f48b751bb87064dea8d7d50f239d45bea82941b27a645ba8cfc66527f91d668cf83210eb20c9275cd1871d7145be9f08eeea2bb05f4679915d246a176c669515d82fa5414a0d823127a633cc07e8eee9773283459884b5165d174e8db80472092028411680671772174c2454eef8d064fa416a4b53a4fe2d4c2578b509d8f552c8dd4e81964a2dc417f8bd8964f124c5934c41a13e564a52fd16f14be127c620442f885e12ac2548a1a8b17) (ReplayFast.packedGroup 6 0x2c4e5f48aed0af62f4255fcabf09f22f6a55fcb91206915ae2af857517fd14fe2da853f0ad5280655f8b41010a292a1bac3e314020dd21bbc3770ae615dc574437795e616045eb437586ee0dd437294868acf15ac2b38581162522764968c048343068444e47678ece47b25aacb5517a116be6008a3d15ea26dc6048bb7136616ba677cbb916622cbc5068b190d36478226eca3d15ea30245db822109b9335e5ee8ae907022eaa66ac60b0d1230e40be4c599e6614d2627c03d1bc930c63df87c30e65030e33080c297b713bc8154b5596e62bb45f58be901ae28d25a8cbef16e62bb45f58a350ca62f423a7c67d0e9d2cce575859d1175225657a8c0907022eda33ec8951c250f0e1e1867c8ab71db42ad4b0d9862001a582ca13094612c45a84a5592f2495462c4a4d9f0a362408b8e0a948f2954528893914991cf63e994390fa61cf22cbd1990b2e291a567cf911f0e3aec88f8dfc956b410c2069024948f46645aa47b5828e479a26ec0d11d190ff61fe84050036042c57590c489832b2c3644019a37e00621dcc72917b50d2e862862302161012032c7cf0772130200cc4dd0fbe019439680190ea9019663384dd003218d432187df014e1ad41d3822d00ca291c1a587b5141a0e0c3478ab486971374321864100ca2aec1a54ab5966a2c84597897112ea328456947b584fe46248d683832a821ed200cc6290c861f7c053825900321b148e78d2c8f6b308414787b4948f137432180188f6b0a0c68a8d470f6a355a312c40b1b5d1376312840900ca319c3f383831ca60a9c1658c6700ca189420487e70706394c153952304a2502c1c89305014e096435a8ab5259655a426e94011a8648c4149865509ca540c7fb91cb148e2c3255ac0a727de51a2312c065014e096463387e70c4a180c34382cb054e0d34a0095688c4b319c1c883830fce4c140328625014e19145178bc715ce2f3480f88eb22d22ef48258ba88c4b2c143124a4788da2ad2505cd5505ba3592493cda3022e387a33dc67b124d01962a5806487af0b74510406580ca2b3c0c78a0b014e291c1eb8b331422463c1534acf80ca0b3c6334a0b80ca1b1c3228a0b031e2b3a599cd1b166611847534b339a0a0a146f54acf8d1e19c40538c67260a0e0c1658b33141f28645038a1f25c6283a505c64500ca0b34599862b159e36540538f8f1b223fa4668811d14152b3e03286c70c061b1405382590cc617cc16382c5031e029c1608b3314262b3c3738a69818a29a25d6c1ef24b12c163228018956b00f40e144a3894e128c50c495d92ba117422f9076878744341e149f3817e086a4eac16503ba299c01649c98452088c4f9467ba21a19ea4daccd71e2514a638087090be511e628d852908f126068e980e8803346fc00c4713a68617cc472902c8beb17ec9d2910484d71a9c135406580ca3e3c6c88f2900ba26d22cbc2b90be501962cb8f68803317d45d685f50fbe006403293f10d91126e15483d1965e2cd4569847b164101967868635014e096431486410fbe019435386a125160f44582846580260ed2032c635014e0964314864113aa437c16a40198bea00649f889528033126c2fa86350c82029c12c80650d4a2b2c4c095650dbe522400c834a80cb17d43a387df014e096431a86290e264a2c8cf849b0b2e01947938e1b1649019624d8597284208347118c670bea1d1c05382590fbe190431a86290e264a2c8cf865521c21db44ea8ab50d6a0b5403293b1224e313a032c4eb1fae32e4893850300ca335423289c899ab03d46d194fd206530866108283051e352a610cd6d050e3c4224dc5f509362eb631a80a704b218a43ef953320a21b248ee9509175a1d5224dc5f50c821f7c6c88cd51e1a3e3c6c88f29050a3fc40538fe921aa126c6104cd59e5201747c78285136b3f6c7f88fe919aa0474ab84981814e096431487df0d92435494a8aca8beb1ad46779583136a189463387e728420e0c1078e53240e187c2fa86090c0e09c41a68981173e511c73a82db04aa0c1c16193c69ceb029c8af8011003651641da4981ab2203dc96182731302441a729cc8718c2086472985970c36193c303834d2596137463f829309ca146c59449b599de3d0c67789b50c123c34793864f0c3a3e3c6c88ff11e523f6c70a94e31fc23cfc142840d022e46024daccef04fe26d2677ccef1c461f9c31580a720a2450448886a11ca64b0c8ee915f083a5424008801b1e1a03a457d4e53aad20d32677c6370d6a3fc46c88f8f08123fa408e8e531faa3dfc7f48ff119aa3f6c01b8f0523363b4c45291891e4e205473a8cef1c29394e7f88d911f1e102408e8e531eff10547868fe104e24cf47694e539fe236447ed8f051da63c9c15e8e528b2f529c2cb428985120a3c69e4f27809e46b2759c6a71c8d3a9e6c782851e4d346e7c38d8b050a3c8a610cf291b223b4c13f85fb1a36240224fca4b1852127c6104e878bf6448484d4e85842e32e2038c07107f93986832904f08ae418a66bd41919ae286218fc31f1fba4afc7ec4e539fb636447f88e151f4e3d92725cfdb10163b4a581c01d160525ee306897a9c671e1c8704e218c0e0f4a6b8c14b064934e612189d49a372cfc24f8b4493ab27543894cb5aabe09fa650d28d203d165e7c78d73050e3c52138cffd04e23ff41478596992f36ec77b9065153e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cf4527847d859a168c1bb90311cc63c020e8c1d100b2180c29a8d970cbe0fa68bc89d683a307440e782cf00b214d432f86031b2e039c06f813d059a19c41a49305045a31648bc8fe704f60d4c84f8cab0f92070409e80c9083a0f541f4847d09d60d94a9d855d0e9e16e48338e751132408a1f4c3f907d252ba23ec74f000e3a0c3a18b7f156230045bb822524310d960f289d483a301640e881cf00b20d921f8c2f30f3a0bd21b2c2cf027a0b1c1668671069214d463b93b118b22a6c0f4835305360c9465590c901f21d3c1b2874f0ce203e43019359083a1acc23c8cd70b4638fc5a8436598fa001c3a187532a0216ba0e7c1cf20760164301867118b214d49ac835306ae0a8432f866306ca0b441c1838f07e1073e02c81d100b2073c1508c58839f016462c8059039e11f23a1c8ed124a3f8c60887428ea728ec5208a0925c628b21b2c53506ca198c1ce82d0839f073c20e43f19d52167c7ff41cf839e0e7414d835300b24fbc748836507e237ba399cdc1050a3d3a390c94d0645165e142827d1a790bb69bd82ec8b2339947a1447d93ae14d21b2cc772b02164213bc751182907463a9874b0b21073e53f805987221f741d28059058e3b7495c9119059a083c02d8093039e0d5454d8d3305e634d20e7c277243d016e1c887dd074a082c16392b91dba083c106821d027a1a241a4835705360bcc02d87970f0e46944fa85290dba4cfc2ab809d0a7e3ef202dc13d0d12180c338874f000e03e449c805b09862d5c38986331785016e00387d30c0619c42ae878d0b7e4794477890f00b61eb41b2871280b72f4c5ba8a37195e2fca02cc7dd00b2024c02d4171839e07446ec40938f0e25f202dc39100b2016c049813d0fba4ae426187a319b211f41aa8783183a05c223ec7dd07222d5c13bc61d083a1942049c60323fe24bc3a891fc80b701641c887dd074a083c10592b90eea19c43cb878d234a487c1aa805b13220b048d691db0022005413b832105e633bc3b0872080b7016430187dd0f1a469490f835507220b4473b8689027a4d2c2ae83a5043a4ae43388bed0d2a2ee49f78a1922b2286a02cc34906ae0a6c150805904f60e443ee83a5041a087495c805b0c664d0c60e93ef148d016e1c882d10fba04f495c89f516ae1b7c4b78b1d1176249c5184059872204f43ee878d234a27d430191e50f2e0b4413d83a5041e083410592b91dba1a2420e805900b621cc9bd847d0b2d016e8d2813d0c06415439985971faa42da02cc41d05a221dc94382b3163a37bc02c84eb26f242dc02d910f169a39f49f38de680b304f42ce80ab0126156c02c8b4d282612f400393e71ce1264e4c98f94a0431e1c3c791e49e7b4ab428f4f2f8bfe22ca6e1cdcb09e6370a748cf491dee36ecaae90228f2b41543ca4e8b9b0e00448d6487384f621cc8624e77a3ba0bc48bc4b1d963a4dea439c09d10e5379e79e8ee127323bf21f7ca2b146628b451e8a3107de28e269fc9f714562824520938f1469278e5698b2f166a278c5904927a8ba249c4058de71a7d39c651b949f13ed399656284df12190f5e1eb8fb2973b2b8c54194a115e52c4e74a8e3725a10dde1bb8b12921b26e417945b9800e40bc5ce88ed121a16e45bb8a3b259a30025cec8db110e39945ce94a51559399698f925d1541003673b8e651ce23a2c0068e909e433c847858f2f06ba3ff2803cbc7154a001ca508b949fff22ec4d14ffd97262a8ca508bb4983b307484984ad095229427fbcf8525853f769f78a2e8feb03e43fa8a309fb328c45ec830116e13f5600d93968247048c2dc4fbb9d322d52741c007146a290451589f7084e28ea33cc9a3000e40bc33c8e831f7652842bc8ba68cf32ac45798bb5180a087c06886789f7716e474188e9294222345d38ae325022e4a7d9ca411476282486c8a2c9c6f3ecc71b81171b791fd65ec8b7106021fd269aca1d1a6903e60038b7715e630045eb80f9147533be50e8cee8e7f1f4c39f4fa7800e28ac4fb94a114753e368be82f89cc73a7c9cd907890f73eec276cfb909da3e720b3d03b02ce50ba3a4cb0110f516d67ce8cc31d8107a663b87370e9207a22b3c0f71dae4dc229fc5b50ace14fa085c487090a042c7314f85a31a5644562947d05e53dfe4fa8a050dd53da67b492271f653da67ff8dff08ba380a7a1c2f3042a085c9e54f13842a083c0fa416782ca059ca14452585ea2b1417987c30f8226e40a385249e2326e417b47219f2a39ac7c08e051f821c847ce47498e924b4a1f7c71f07dd171605885c49d1b3624a444e7d9a7a2f2c6d04cdba162336c79d4e759cfa330c7284c7b94fa12b463d477b8ef6170a63ed02f0f9e1f5463e4107820e40824d1ccd71345394e037848a9c27330c8114c1d98aa426460e43f389862d5c2e983f3090a382e245810715d5130e3dd84c284df04f40fd90a3213a059c986826f23e912fe3dc84be9bfb46444fa417196de2a945e48a2f172a2c8c11281709b2b30c429844cb899617f49264d898c0625ca68dcbc9145e12b45de4375a8860dd476b477380264d32372c78d0dca1dca5f3c4a5094e286a5edc61b0f29031e06389de97233a3c2ce46f78bfe1bda42cc61710b11bde37b910496af04f43488b41940a1e8a56ec183068d160656e85830b022d5a56ecadd0afe2b5a55fcabf20dd158e5f7856317cd) (ReplayFast.packedGroup 6 0x21cc5e8857517b921ce2b9857917dd201685b841c8feb1a249a5456b8c5e4a2a297c2290751031e063852e8ad31c043c3878f1bf90fce1f9856b180a15a45fc47dba23221ca3c6c0a72b291da63ed89448ec315048f543f98f6e0fe238ac5ff22351b9632f86e48d670e1c70646798a8232aa122c24525ad178612193dc8b7b03942f045918fc62f522c0c76d2071158e3c99510867b091419e44e984162c5211dc0310475136609e88d0888b3b7c96543f98f8249ea002c7d700090fce2b18be887df180c27b43d7874241c41cf4213a04a202c77c40c78426085c063417182e2400a191c11d02363432149d2c928ce0c04a3441af8c1a47bc5a04165844e2722061c0c313e62baa02bc9b90d560bda006d1a705260f5c1f780590c1a1a4c331865f257608b40b285a518ee00341668c13227234ec02b8ddd1e26009c4c38501128225ac3b4400d85260f5c1f780590c1a1a4c331865f2576365c116816523f6169463b81c104b24c1416887b901ce300c27583230e9e0fcc0fb9245042a06bc0d890c516b611141fc8c7d0ec200321fcc4e907f24baa006ced9001a00fc994884d104e058c09d81391f9511164618f9287e71404222432387de01641eb860d0d26197c63b873709b20c8a1f7d1d505250f5e76e8293852627c48d383f318c10dee2c081a08527469c338829300b20fcc1a9860d0e6e31dc349865f0cc60c8c43c837b053e0b3489c83f1000e1d3c7908fb127ce0f5a1bdd1a705260fcc02c860d0d26198c63b873706a6197c19188791b2e16940b2867104b20b449d89119180601443a78bd3005a1644359843b016e03e42ac891b0b3e2d6c7ba835d1f9d0a4e1cf820b07421edc38a82c106f65684129935904a20b3433c8c770e6e1eec3dc820f041a469c33885bd04b2001c3a780f9052634ec81c90c50b3e246c1518297068a0fba149c74f08120a4c51484311fb10a4e193829302a63eea2dec39f041e0e843dd81690b7a052486287699bde48da38ad5a114fe19e4ad08c770e6e0e843db87b9073e0834105827b234e10249d8911915360b1c1bd8327068609e4153933b117624ba33cd5a107421eec1cf820f234e19c443b93c521a60bdc12b82a905823ecc3a786788b773bf45e590288a7315ec98444f78c6617ca25fd44106f50c9625b89df13a90c8e19281b706450fce02c91630e9e0fca0a5c14b06410fce1f984bf098728747d844bf80b218343448259097e50041f987dd02ca0b6c1d2820d041e130c8bf83f725463d441998cdb0be62e445ab44c3803e3074800906719ca3a4c77b8dbb007e17fc145830715a62cbc5468b2b141a1f540e28115244912fe1ac83f38e9e0edc10683530fba1a2412c80590c1a0fcc6188d951ea23b242f98b5709ae2e421f9c3b7041e1f7402c860d0ce20fcc25f84c316ae174c2f2826701f2246c83143f386a6059402c83f309ee15741db821d0eea0eec33880f916aa1fd42dd850111d622fc23980c9151513de1f9878d076e083c106820b0eea183443b826709ee3b2419093b1151513de27b83f1058e2a2c59c850115d913de12b826528220f2428081550dd61f0c38a43f38eea18342758c0307a64ce400983f3272e47e47648a8a87e7183427583d3005e005460182d104f61f743ba840907e64a1c20a880518390fce00384eb04ae0bc47d38b9d298a32bc1f981cb1a4e045c73543f39bb6390c27b8e3c82cb096402c860d112e01546af898b261e0fcc1c781651dba16943498c770cbe198c63d92bb1bde31fc222c38f246d0fce1f9839d00b218341c8869316be31dc39b8d5f00aa05a422284d986a627c2222c739082a13621f9c05900aa0fcc9d8816887e7016430680551a8605a401183f30d26198c4c882d087e7016444b930f131609643068689097e130c3ee85d30ed23dfc22285e507e637bc67782d11e1a0a7c9f7904f20c6116482f853914b533be1d2820f0576099c66c907f06b1018668480611b7132be73c9009201e4d5c76d4c958bca325248dc91b0ac215ec5784c7da8120bdc9cf80e88e6716547d846f785e2361a2cbc5970e661bdc7564a07a7de2fb459c8a06891328242bd8a3a82171224961810a98f7041c64f90c4900b37bc9f38dbb1dee24a44024c1d8e9e3ec22cacc55183905c60b8859487df38dc1f74c159aea04647034c1184ca1c525f9d5910912159a5e9c71504f12f0e25f8f7e89df418c83384ef20bd2dfe2618d9680b301645b0c2a5003d2d4612c8c7726b2188c6f744dd95ea30242c284dc969b079c0ef919295030054a3f4a4f813a16d2523cc7b095212ac5404a37820e122a50dca6905a10fee1fd855a921b0acc486494d8a3e112c4a649d58f7236524a6c3771d3e41e47809031280e03d223cc4790b4524be3a789279c263bda45dc74f23ad0bee08382fb090d21ce12c93b105f5027e04f801e8f930fa49b847ad8e3e553229dcab30a7627da3cec29b19e91d0e6568b6080b301643a184091d191d0e1ab80590c061024a4245b985f2083c1db44018a2a3cf427443e9a31a0fa2084d4b70212043420045af90f20dec3b5832487d33e14ac885d928dd0746281935c80b3461c02c41cf850a347a02cc60300b214d46cb865f07d201640e781d1059e276429a909f233a1ee4118860326b204f432f873701ca038c51f9507227e1074619914f19be)) (q (ReplayFast.packedGroup 6 0x4d145cf458b912e1e8c2c5489797ba50ac5eb48739ac624646d94819a4ae52223c7c46920b11a2602c82d48b2f22cc79785fb20f9162e57c857b1809124e734849319890f7e39b85a507bd0cde48d83368adf3d4c6e38b851e0105360a6927e86d70dac9d48afa866f2bcc5fc856f17ad054e2c5868902a6165c00686410f1e1f9c1fc91271846471c3228359066e1f1c35086a715f51e3e0f883851901165e344800d0c8209642cb858a8e730ae416945978c8a45042e487e70c6e18ac1ac83370e721a841fb801f0b2e107239cd24b0f69165e3f390af0b2e1b22344c00d0c8a19048a085c90fce191400f86c906b2061c20e45e783da2a6a2e4c06b13cd162e00687e70a36096432086c921aa191431586370d4245b456584d706b2007c20e8f3b030d15ae16a8013235915863e785c08a7f11747d0416582ca2a1a278d28d0d7513766ac8d6b1af20abc6b3443d9b920a147aa43dfa55e1d221e4cda51b3e116c68343ab84c64a1a082c1050cc24dbc2214377888215520c3c7c3195a0d1c0c38cbc821f083438940b3816a043a025c60b0e15003600683910096191c05940f987560eb480840b381660f7c20a80f91f620ddc30683c881f302cc1ef841506ee169407c91bf0b1637ba07cc0f9001a0b2c02583df04f60b3c162843c81f302cc1ef841506ee183407c83c9a37e2d4207cc00d01660e3c1c191bf07be18341bb86930cbe365c2d2800d059e0b1433884590b46337c07c83c91e2110f671a8f731dee266420d93ee87bf0034165843d009609ec20483df28b910f6059804b04f6003416782cb0ce20f7c21e838f070646fc204875302362d64894443d87be012c13d800d059610241ee43df86ee0034167860326b210c2063cc7726b2188a059c37718820ddc02c85a5001a012c16782c5059610241c79187018e02ac21e8415016655ec6f7918d07bd10f614d804a818f0ddc8c3800d073a012c1a9838f00b2169430682cf058a09641e48c770e6e1a4c5af8739082a2d44063843d0a0210b63a4906281f3001c07c875313461374114830115be15ec2f343778c8a012a02dc5611139012e0068391003e012c8df800d085a0ddc3208bb906fe19c41c7805a885b0ddc320860300960034165827f07de4d640858dee87df2a64144c28910310dde02591bf0c06012c00682cf058a0b2c338825913e21a1c31586c70d8a17cc1bb8259071e0e0ca1086e7041a554c1a6818f141d0dde36286c70c0609fc3738b0b24425004a9a834284230bf45b841e98ea23472025c04b001a0e4462c41af86462832025c6410d0e1a3c025860d001a0b3c165867104b20d64a00838f0c561b1c36290f724961db48c3801f0b3e1d241918d53141d05f66e08e3b022e3eda025c0590c82012c02c86870d1e1a34006801f059e0964387835928020e3c3f3839b015618ac36290f71a5a1db410888a909e217240d083231469024ea5c85a280970164320804a80b70e0c4f1404b80b20964347804b0c561b140d78d2d04221452025c00d07360e3c12c80590d1a1a1c1ac94010d1e0ddc454400d83d256840f4800d0d1e016402d8259012600340f48eab00b61e3c3c3868f0f2e182c76e91a7074a082c10782670e021b7499f8c0307a6155c358804b0a7e37bc58940938f0e1a24216868f00b21e3c305809302fa500466a92d90ed20bc447083a481271e1c344842d06b1016e0f495a1012607a434780590ad600343c78689081209648d383a5041e0fbc14d841500b61b7c8d78a1b090d024e0f4868f001a1e3c049456b83d2568415081e90d1e56847868058836f008c0db82ba83d300340f4856b29b631023b4cc031a760b42198c17b0661047e112811e83d315ac006825903d115ae2b58c668adb3a4c493902309ea417a2b0cc99125a15845ff456b835e00321baced729ad06be3a886c70d8a5432006c1af06ea1a3c006431d863a168a24ac1a506d102f615d80c1017a2c6a23ec47d14e6125452e447d88fa298a24ac56d14f912462488a6b092a317a248c491095629921bac56b06ea191400f43758ad6469c9538c6706ea1a1c34681af04b21da41ac940110e6462478690dd0a36167c2a190f690e709642b5868d0d0e319c0d7876906b250048d392a706ea21cc31586c521ee34b43b682110b3e1462439c56b0d0e4a9410591a7254e19c454d82d105524b7c9f78fb28f4715e42c28af28bcf2b7c5bb8b6d16fa034449d43ed8b3e0fb457e4597a21e32f2191ce370646305223ec5790ac229da1bbc62b06f90dd62b586870d1a06bc12c85970ed2007c1ac92a50fce5004105820d041e0ddc1608d3b217a0954008801506ea107465e862725be179a1bbc769234e15ac95385a301564a94107801f06ee11f46018b13082a47dc6a989b488fb0ddc2d180ab081211f46a9894c8ed319142b5459798ce15ae00681af8ce2096439d88730c82225c3ba86890d221f5c3c187691c5240fc2b5862f0f46191c3658059035e15742cc858d137e0e9420d84150a0245e4786820b041e1bac45d82c727be420c2438def22ae165c6a648bb85a24c449d948978c8e3164a6d4873a9b621cc3478691276a01641ab8a71137e300c6468d3b07a6007c008955f17da225a2cbc5971f61225e00f8bb9140d21ce32088d729b601646018f0d1dc60b422bfc87317d230142bf8bd690e7) (q (ReplayFast.packedGroup 6 0x449c89682c90156443c8678029028a0524080810307ca04bc1aa94a3098e201416789e510d2144c9e8862f1602453c2a1412f8b6e029c0978a8d10d2089c62983e10b822b6410181d287cb3f5c5b1835886ef08c40b4813d096616dc06d877d0462085407e80ff0202040c619824502920e941bb87b706f20f92259c0db261e2cba0b4c01f026504be09787d5295904be5b287d116cd036e2ae87830efa055c1188349025e0dfca2281f1003e143c8878169219e00a4081912b01b620140538a8f168e2d14ab38ad4825f1df4118812f0f1a07bc8878169219e350c0a18101074a1ee4175cd87068d04be11882eb06b1036e3be850504623b5c1ac8e2b197212cc0b48c3300ea036c069812e8f07102405387830f2a007c204877d04620e3c867810310311e5600f8135081250323c6c01f02691e0e4ec8650898f029c5478b47166e2cfc5a2817b093a131a3bec047009a04d2063d2ff0e1e031a3a1c0592479141628293408e431e0c9d146e5807a34a494f442d9baa37420c2c09f014e1262069c01f25fe027c05389d701a6180c3c640d3803e0a940698103030a5234245418581a6040c00f829d250e027c0538ac713ae025c15182a5097224ec11883a717fa1eec0c2895124fa451a210c61d23e1034e04f80a7158e275c372801f053a0a8c152872101a504ae9e8821881a7027c0538499003e025c06982d502562ff4072913327a20e9c3db842119be10b2069c0d312751c86a468cba8dcb007c371c2a5237d097e30b825e8bd7409c80c84572049165e234938a888b1eec60c43e3a2f641921c6c603004a198430f85f3017e0314011801b00261b14363825517a61b84a408567146e238a1aecb611f3a3b0455d8ef080ef03dc03b8609052e431c6c38ff704e60ad4222410d821a37241638dbb0dc64db41f18d631b3604f41c68d8306ba2eaa1c6d38d009a051c083913f028e4db42f785eb03ba43d2086cd731b76165c3718d9b027a02ec02686710d720b4c341810d028e091437285ef0bd6371c0ee81e50f521df45338b1d146e0e343528c5c8dcb320c6a1410d8d064f7c05d804d14d22e2c08692831176050c93e81e522ca03a2371c0bb009a07b416780e91b92029c6b986b917b1165e16489910176013424640c3890a122c10b80c28ab30a5c15180188a3b4dc4729827889bf270c9f4957a89ab147c372851a897f4a1c3589462855f3f447bc9079055e41da1fad2c30e850f7e97f80c6842701543b440c7826a031c26a82130c0604f402680a701ca01644f98d4326ca262c20a863316fe0fd44568bc307be2752109c29b018e264426a80a70222084c20491a718b624a2109c0c701ca1fcc0a484d5009a350c14d899105a6443c05580dd2a0e28fc13d80a7022232944eb940d09be084c11891a722ca4f4c390849924ae12fa109c4eb068e32b43dc87c32306084a26fc7a123c632ec9c044d5818e09ec0f680ab0fe6308c2758149028a050c16482cf04620e749e8916527a6460c14d84d50812137c28780a70926249a26fc409014e044479e8377082a279a26ac1ed05921fcc0a48029221e308c02680a7281a55449fb9297042512fe1bb87490a862ad46de4213814e4d1444b88ad0932249a063d2ff026a135410982a10536165c31f8633127a04f405380e501c601641638415180650dc51f9507097e53c45fe80c713ea137c87781550a3a26143718794818f04f4053853526b2031c32f855884274f4415084d505a6038c072893d0b2e102409e827b014e283c11883a518b644fc3db86831866337c1094a0f85420b4c0728409027a0a6c13d80a702221054a8394f117fa08c41d28c5b0f6e1a0c66f842113cf1d242498542927b13548d3459789aa0a6c15080a7194a275c2cb823106a6469c95c83a50a6a1eec65d872181ca0b4c2cf9381037a1c846698d708b2f029c4eb940d09aa0a6c15080e500b21e9c169823106a6469c1d287bb19764e048448749228e254424c90628adf240472f44d5826a032414d82a101ca0b3c1619437127a279c204864722560d4c1ce93d10706230c2cb84d50add084e2c584930425279e97f9187059e0a8449e88c30536039407180c9014e2b1c9e883830ade147c28d8ce3186644fa2b7c58b014e04442d18e9f0ade41e4a038bd117de2fac5768baf0cee1f3497b493d8536503420482cf0542316c89580a7022224a62498c968b2f044404e893c8a8736f477c89290b2d135628f851b29de167c2a184d51b551da630383ce8ecf115c80d44a58fae1e843b393a281431da425280a08ed32f5c2578bd889bf279c3d382c70ed2137c4fa49e78a02279c60185db2879281e8eb892693e7029c664805893e3183402c46218c4229e2226c44d1f55279e28083d28b6b31942da49e3a77643ac73945598ab2337c4efc74913ab124c83149c999d64f7a12fc2dd00c6097a4dcc031007234620c0cc0d1582060455c49a3ab3a16724c3cbeb17de25ae33b8bd0929b20fc9a34945979a2f2433b8bbc8f431eec3e087a0927b35cc7608f15153e3efa49dccf301fa0ed2496c5fb24764c7248dce2f1dc10f26a4583c891c3480ca8948d18b3a2ccc2d0414d829a2d4a109d3950425230e49e8ee89177090403b802c9153184426644bf827a12fa290c5d90a41137626e8d76913b17dc340910d21f1225e9a294888f47) (ReplayFast.packedGroup 6 0x3c0c06186e10dce473c0bf8105017e2394747808d02a62e1c1c6953e820b14548978518817f1b1c03b80a704b23c0c362817f0c0602fc31681d301861b8437395ab0c8a270c12482a7020a0c8e64a8309a48e36b2124c0c3267620d47f48ef71f62417c7e68f49204627149de90e683a71b1403b80bf049105fe0e9817f00ee030c05f862d0c8a1b14053824927d20414a9f4249818618b43228249054e12e42e5848a849303dc941851c83a71a1c0bf93af0d8a1b1c03b80a704b23c0c8e786e70dc2030c05f862d0c8a180c47287131d1e2e1ca6f820d071a43ec94394f682ff180c03b862d0d1e1b1436380a704b23c0c37080a704b20934a1091870416262a09dc3fd1c1610ca061c64510a2131a05fc0bf065201dc316864504f61b1c3628603014e09643438f032802520437086e7239e0d0c9fc876d1dae0d04106934501860a5c14e90cb138636ec7e690671dee417c0a08a7a817f0d4c03bc0a7001a01da046c8e50a5901de36386c50c06029c12c868702761efc046861d1a5a1db4370815315d6007c00990bd00ed0236124868702761a3c04686c5014e19c40bf918706120dfc16582c5059e074c2458485041e02fca1085471ed20d72184d1870d8a029c952820f0916270c7d841d38eae270c7018ebf1f323d6c30080af03a6307c60d86c30dc9074e7008ca31ed105fe4aa82490d0e04ec04686c70d8a180c0538259230e05fc9528c67043a083410783490e26122c4e18309240e074c5a28b4312722d22184c0a718ce09343df86870d1e180c12c86290ba23514928875111c64cbc5de83ed0f3d05fe8c3824d12aa0924343813b0f7e1a3c36386c50c06029c12c82cb058a0b3c0bf86291a8a49443b691cf07da49cc2ef8b0b18f22c8a0bfd20702fd092604680a7049202348cb804a849302a4a44417fa7de2fb4508413b8d8e180c053825921ee4694654864e811b21448c380a7267636a49f7860300ee1a3c89783cf248e0044275817f0aba55d44bd824917da28444a48a191032287c7b684a3298e3ec47498dbb1c6a3d24833905f11d6017404685ff027645a4a5893eb117a4c5487442498d0e1b1c30180a704b2187c903955f06aa4a2a0bfc68f0c06029c12c817f17da09c46a9861f26a20df423e417f8d1e029c5088a191032287c251857920c5054e30e80712a8e1c4a03bc61d0c061b1c36280a704b234b4347868700ee4b0c08680190096054c1ff83fd0eda05fa0a9c6030c9e1d44393860304b245e437086e70e261db4a6f8c35042e43149b68a1b0b362afc28a8c29185e292c60b85790645043630e8603079e491c00893f7080a4de410b8fed218901de0a981090dc209ca025d4890812012c086899100ee0062086d4890c3a1b1c3628603014e0964204810d0cc6178437091cf0dce09240a9810917e6239474788f284933c1ca448409058e159c5f68ecd07aa09242088d0b1b86118407a4249a78e40ac7e48da3206a387c124814100ba17fc42284c92316406c607835b26f50436783804b1576522430e86c70d8a029c12c86b508120cf45f68ecd07aa3ce416e810d061221bc6968847239e00846d187152069043655d93ef094e04746d18021108a22d4086887280972aeca4486c70d8a102426a8f070a4e0cf400c8bed1d9a0f5427184a7023a368c69380f528e613ac27d8dcb1b8e1d440254527a912187436386c50c06029c42582c727dd135616084c7059a4fbc30e86030c9e1b1c36280a704b20cf400c87510e9645e486b8b5f1a8a1354370869e89c71b1c36280a71576180ca44861d0812091cac4884b1e720cf45f68ecd05ba263a19ec3e90d8e1b14301861d1fee159c07b87c90536138c293833d0685263e35a930a9097178437094ef239e1a7e74c8a3487ab029c12c86c70d8a1ad47838abb0c06522430e83d5204636ec01b8601004221144258849116a233c43889e51d26278c9f7830905ba3dcc2f086e1239e417c83391d70d3e263a4f1c2c71ee60b7448c904f26da198429b85f30dc2473c373905f20ce475c4f149e58042211445a8dbb00ba00dc05382590d6a27949f7804d058e3dcc16e89190a9a413c05685ef26da03a469681b50eda1b842ab49e5a92200821eec92707ba13aca22844a93af13fc69549d5852e33d24dec32916210f9614d83e48ff70a2c459428d851a1fea4c5c55b0b3d1a7e367813b21ca23f462181610df21f2c0c9869e927b1944903801892530474494493b801a2e22494c40f116522ee409911c9033029c50947a9852e3a2a274c2a12359019e8878067002213a40f291928f4b0a7c1ef47979d3a557a3cac75d07021b0a0fec9bd0e2207f436e84b68f0f2e9483b40278a6204f480a80268f07041c9164167827a059a3b1c7b928391c8609e87208d0b003416c45598ec60aea2a1c7910f12473c63a4505a86a55e2263c2a10ab112ce0438a1287cb181c67a43778f4e1e94290861314090bae01d80351a01012e3cb804a84571f6430287870d0a1b1499f8c7483a73d241428dba82a74a1cab5414995a243544e14145814e054a0a1c20724d9043e3f291cd216632cc087412fa4ca1e3206dc38f003e04f43be80db186608aa06dc231071e0e943f187b9003a42340a1814702020bac1ac4029803e04d41bb801f06fe12cc2db80db0f061df40ab82310692029c08880c903da)))) (q (q (ReplayFast.packedGroup 6 0x4f841508f27028a343c346800b09d200bc00886091aee046c15e8d65015e10f43a8838b03fe3734235934f02c6203c2e788b5055a0b6c6c38a0a83ff13a400a81ff04e510f69f082a11e4e0514687811b057a3594057868d0016373c2fe84ff02c636d415e93e11aee002c2748013088a282c7fd838f15bd046e9f081451aee0a847938d0f0d1a002c4c8843d1b9e13fc22284f515a6156408d80a702022bd417f8ade8ab315648848a088ab30bf41818adf21a22bd227ad3c31e26093450e92a126091116346800b09d200bc00893e1218e04fc19486691b0910f61508f27028a4f846bb8d0f001613a400a86090d5a1114126843c888b1d441508f2705ae13a40098f0d132218248ff8627088910f6053811b9412046c6df438b89d613d438886dd1b890516346800b05423c3430493e10ab61a4c34f838b1eaa3f4c7df907b1132045c14289a102890e2e1c58751054226449f086091e1a13a40098f2705ae111431387e7001608fc95383a506b20834a97866d1c363efc21e8ad6888b324422291a90b7225bc2ac469f854213a400a86090d3e41ec356c0770ffa0e1c4ab469f8ab61a342fe84ff1f7e3d5485f90648d270a847938e408ab70a847938e4109d2004401782a100161a3430489911e1a431c2ad8f2713d909ce3cd82728ab7361c2ad81171f7d156e0018815114a43e42ad8409240e1d4483d455b85b633041e08f7b19f224dc36e855a8d1b264475046278c120a8411f87510c4d002e4c8800b1d411a2e08b811d1c711a1e55e8089011627f2313cd1d0f8a27a42a1438b872209ce3a882bd0c120a849f08f0d0e1a07a436e8c87083a09cc3f3950d030e0d62139c2730c4d07fe3fe838b12ad01de03b86df12ae55843fe87910f121f1c644897c80170a847938e410396403415e8f7b015e4f846e48fbf022e073483b8f0d0692002c83d879b0ea207a40538a410f0a001a005ce412066002c6709064828b1024326861d03fd024e0a280928cd31b44726460b850a46022f0ce67280e13ec83c45d18ba2175444e45df8fce149a2e8c5f70df63c3c49a44e78822247a1d6c3ad22a1127624e944e887310e472880331a790a1e1438e5687a7007c68c414f89ce14041e98013002a053a12ecccb01d1054e430825c8107054c04145cb80aa4e722cbc45f0b2d15a612085688b671f9486a40778f8601da1c3c38718c510b61dd842c8b37034c9fd43af8d1a27c207cc3af01f1137e05384de8697327c1a54591871e19a217dc04505f50d960268364878717e41e145838486164202bc54100ad159e3028d388ab7090c83f42df834a1f341cc92e321da1ae416f847a846708cc2c494a88a8f029c16c84df05a114b6944879508f623ac33882a922d24efc16a452780961b2228ec383176513b65918b6f05fa28ba271c63f09ed137e33182c527a21a4c4f8847e89ab27c434944c9977a4f4400644ab9b52016223ec04b21a910e601a803f1a4910ce2759170880b1ab430e848487ff294c5c182fd168d0ff630489d4821b3d14871810c87f7027c00643dd8cee2c921eac45b1d6d0f1e13d801e871b180c9b4864917b61cda1c4d11900de01cc9c9437d802602ec1fd4341842e0d0ca3b433d9b0e006214fc29f23a90c8e1a98e7f134909261248a9a86131b5451d42499322388a0ebc4ed1f79074e28988a883772b741a380e3287d05fe60080a71475058e01e8d30808301040b18829078d05a6305822b2041054e0808168827739ac27d8fbc821f0b3c95c410d80764df2082c14707124ad2060d52515a502fe3ae821f034a160c0eb408d8b0a291203bc7b9264900ae3f18355005501c6367915a8097461c06086c50d8e01dc05382591e061b9c347808d017e0a9431686450ce201c409d8771009636a492392d50219012e0bf80710d8a01dc322862d011a04ec053810f138610e436382591e06473c37386e10d1e02fc15082a50536180c0258153020a2eb47ee415382a62afc5d685a303e2286a0bfc10f0d8a1b1c03b80a704b23c0c8e786e1017e0a943228e9929de012c0a9ca4b182e12ac614410f81821b143638077014e096478186e70c8a18b4046807102761dc48e786e10d1e02fc15082a5053609ec301867102a6043c0258a0682a718b405382590eda19140829405157e0684831410f8bde286c0f8810da7de1d4a038c077017e0a6c06086c50d8e029c12c8f03239e1b84347808d05420a94316864504f6180c038929d1386043c086876d0ab64f540dd8153225e4964a4483dd05a1054e4e184df1f61043e36286c700ee029c12c8f03239e1b843228603020a0c8a060c6c50d8e01dc05382591e06473c37386e10d0e1a3c04680bf053618b43228603058a29a4038929d230e270c060810d020a0c22060c55b042a0be45fa80c0821b4c142cf408d80ee18b436386c5014e09640e980a704b201dc3168d2d02fe1b14053825900ee18b434580bf05420a6c32286c70c0617a437391cf0b661cbc046876d29be04340a9810f26da166c50d417f8d8a029c12c80770c5a1b1c0bf81d38dc234b20bfc6c5014e096403b862d0d16190c32286c70c0605fca6e810482ff1b1c30186c5014e096403b862d0d16190c3858645248e2afc05f82a50d0e3c0c472808d0dce3a3c0a9936d0096112c60b40bf80ee18b432286c70d8a180c05382590d0e) (ReplayFast.packedGroup 6 0x170c87985370ff121be01a899a8d1740a480b840f1b4d0466345811890c34cec4f645eb81b63e3a228c4510bd521760038ffd185a2e7423d8c268fe71fcc14b86430c721914a9e804b05aa319ca908c23070648142ef47f390ba029c92c802310ba1fca42fc0a724b1217632186390c8a54f4a90484b8c861c3a2fec5fd1fe90d4600884150ed1050e18184b50fa602141a8814325b5210e14582851c9120f633387c6906f0d4c00f4835a322457a146d0611df63fac74b9027051a36fa414c0a704b22b2a06cc2db01b21aaa40dce1924ed0296052921c900302944004819814a31c240bc0a513611ffe05293068ff7029499847e5814a20f2104c0a504111f1605287fe8f7f029440b47a5814a23da3cfc0a510851e4e9f980da8a7f1e4c7da853f1f851e4e3c98f9908c63e7a3c9c45f16751e3e12289a48bc310242da4185896a1af2098c1350262040c0c240fd81fa092227dce670bc213ec74f42df8faa43c485c41e985be07a239bc605262d1c16a6787c88dcf1c143cc86e7027a30ea382c9e10e6e197a373ce330dcd197e61d86052a52197c2f94611963a0b520b4c6110cc20f2c3b4804b002e169438281688cbf197c87044cd8a1213323c3c12f0019114e22980da8ecf0a2c84d42df8f1e1d9c81941e98f0e40c20b9c1e90f2605ca004c409031e00247c88d691d762b3c2fd84151166017c7c4400988120b7c20a80db0f3e00246c98d8f08ce34123cfced11bbe119c76a40099fe200d42fd87fb2136002402f884d1fbe22ec70742df8812538c16f438580be24a20d9c1b3070a07da3c8d37f05a91e261a495208f0b016416c412d8afa04b23b8c3491c451dae0a880da8e5f11b406d47158ce204b2385c70b16e51c4e3e692f48e17034c8b246fb814e034c1ef86508dcf1e6409e816884db09b498646d58daa11842368f4c8dab37dc22f8df28d9b1bb43d346c7814e096489189330a511b161f7833da35a3c34008833c8d5b0a0c6a742f185e23a22121c243144d1a1e2be8223251245ac0ec44fb89f61a1a34fc22524f116b66c982851e55169e4b99488850f169c1438d188b4f0a3c1418d148a4f1efc89b43678932029c4e1421193ba007a0f0c21f293505ce4be878b03d1059e00986c4825b23ac8b488e9111a1a7c0ec40db81b605cc10881c102ce039436a40db82e6036c9e8821121a621dc97f8aa7172e001c5ee8bab0eba029c5ec87cd03c20aa4118810115d204b441b91a717ad078638f839701b604048c6923905e62f3c34a82570b5a23ea096c17301b621dc5d593d117ba2ba40d2821121a64bfc553821f19ae2e5c003834f0eba05ec118810105520b0c1b3812d10ba22420b9c21102e60e3c1c88aa70a4e0d5c32181e08a4f084406d90d3172e001c1a7871f230e001c5eb858b151105ce55381730a4d150635385de82e7469c5eb821111ae036c43b90d30b4e089c0b99287118e23a42a08edd15d228c45cb8bab179e06941cb86cc8a83089c46388e90faa169c0038b9717562f3c5ee871f25c905ce10888d7000e084435a825701b6434c46b91a702e652845cb41738faa036c52f8a61096a4a1c521825702e5078671181e10fc615020f0c1e10a832a9c8df821101b6434c0038bd7172e1d3ca8f41e1954e2ba406d821121a62e5c8df8bd7146208440f0864727e907860bd8c6101b621dc51883a7041e335c8df82110a8218c4323863d177a099c46280870bd21b1c3568c4903c220b2372c2d105a600344fc46c78c7a4a2a362c02312191b0e6088e468a4f149c5ec4211803e036c8b28b250422149e3f380db00961fb216fcde31c950846518830317b1036e16f80db014e28c41088b2485bf0b7c06d8643000d0b7e06d87e70e760274293429f86a6318206dcfd901b61b0c16f816781ca0e3c0b3829f0a8d0b7e16f8ae88d870b7c06d801f0d8e1b140b3c38f02cd0b7e7408aa725fe001c5ec912b17ae4f445ee821f046204442be901f16e2265c47488eb111a45a42de8b9706a60e7c1c18bab05be4a040ec83d902ee05e44b345bda03e23b449287d12931036e36186e50daa1b149e8838f297a388c06d85bc8dab4bfc36a8edd0e1e0e3c71187a50a8d1b9636186c701ca1b5697f8a8515fe2c1c9e88b090de602ac38795271d451b1e07286c595c22b5a361d3d103821b0c05582310d8a3a8c5f892fd1d011b16118870f25fa07a4a8546c3954e1ab60af8bd08633005418c89a48d3f206c94045d1801a36a21ffc27b07fe0c0c51141b18362322a2cbc46d0ef217422adc243056e00b2134cce704d2156a228c59720a6114483446938d4a4a0c649468d8bf2114c42f8918836f04f42f982bb0ed606da305c05d0c151a1e27c8ea28cd3103448346158c0e187420a864c8b9f034c09a456b88ea3372086c4770219156e15c82b71c4915665378a6d0cee29620ddc0511301051e3a8956c8253013c27440fd847e013c6198147025203f410785590ab60f7c85e82c90bb2020c4ec919d06b21ee40dd455b8ab20a8478d4559841e0b241cf40c181822a3227ac615210d11ae3228cb082ab141c0aa44458e3e1cfa0a9c153282d070e32c84ff0385110e341856b088510f630f8a74871709ec3434273820e121a08cce0902323ed20ffc5130e1d058e99980150ff905165418ad3010a282208dc8ab05ad002e1508f0d2066)) (q (ReplayFast.packedGroup 6 0x467c39b408393223c9c18e815080d3020c11a820f00c6096400e827b003e1f8c034847d22ce1654144860908421932034c083046a018c00e827b003e1f8c1aa8f4100d1020e031801d04f6007c3f1914d1e82461c034d1dd08fa09ec1ff859515a2182478685a680c7007413d801f1de5007613d8095003a18bc03182310105007604a8641230e0074031c27b003e018c457403d807a00dc0218cfc803b025431d825900d20d5413d955f23ba004400e8149207e0ad402b414980d21f8c1aa827b2abe00743ac91dd10ee4c1404a862f0ea21d2c31d80630656007c89e81c91bde05220e4c27b2abe443c00e801b28ee512412c801f073616443cb876d0dd6136c2a284bb22ee31bc1458d2682930b4c4c982a9112a0c0c5168a09147611ec520406980c6025413d801f0fc632148df82890c8237ba031c095065609ec00f87e30c8246b400a80631d1612843ac8069001603e62d68283051e3552034c27b1d1646b40098f270c5e18ec786806901f230846c5874b01b63b1c1e440f984f648ac79380f90e5e33ea07cc27b1d1646b40178f27047e102439d80f91aa20a0c0a4872f1a2105263208409235e1d1c3a88243207e35748cf82dd0d1a363207cc9d709fe03e444d8d031a8e22d42cb8c8f1af60af46ad406984f63a2c8d6801324561904317863b1e1a08fc204873b050a0a3c034916124be45e48708e591e3a3cb479180f98da2280a034c28f050a09ec74591ad005e48ac7938f0d08121cec03485f903921d4407c8dd71ba6052472e41c99bd63c9470b814881f317e414280f908563d1c6fc8149822e171207cc5f913ae13fc44d88a51142227c45a881511fa442c22d94cb276e0c0c17f877927b2110c6f682bd1bd101a614289cb01b5018e13d91ad005e005400980110fc64c149158f27012a190431d8f0d047e1024195801f0e760b6c889814909420ebc33c87590f861f0435586cb02021d4400586eb06d613ac26b84db00d2111c0e481cf00c60a1479b406381f2352c6ce8da71b3e35f468382390c2e018c2fb8657027202c441d41c98bf20f1444d8433039211ac11c8a031b6e36bc32b83ac88d7280c6ab41c98bf20f1445088fd114a2054142845b03920c0c9ec8df488b73c7c99b8f4688872464a0b8df0886717e41e2889b116a3a8c26587791cf20af421982851caa246472e44339a42348c68a88591a2d0dae13d801f09763a8c8bb8f35050a349a080c3a70742083c080414984f621dc8d68011218e49cc381802a812b052404a91bf06d6029c13d801f13861b121b5c149012a18a43f183a7041e1a9c12a8567014e096415a8ca90ea9052604a832b0fc609ec1aa8149242a1b220a4c7e3012a0cac13d81491e1a3c9c1b541cf839e396a1b5c27b0d921a8422180c482930cac04a87e3014e09ec00f9187029109f64218d1304fa345204ac36b04f602541aa801f086645948ee8bec88670dac13d8095003e461c8488ad12b220f94a44835a8803461c6f743cba772036a1adcbc9060628ba04ac36b04f63c343f19305003e459c3a5875109d22644793860907fa450c3e38011002a4fdc1d7835b287e02544ed84330e160bfc615911529d50ebe17a82bd19b10d6e13d801f06b50dae13d801f0fc632148df83a121220a2478682bd22ce18241fe8ac506b7169c1ff432b80960cac13d801f0fc60d6c64291bf07424244165828886b709ec02c83af1e1a36a43c6918721221e74568432b84f6007c0068135059e2762192c68b08221892189cb7b0fc908ae35280a7001a24420a7c117128d04ee10c86050fb208ac260412787be0a9a080c2bd05e503d60538103020227ba062ce1b01b5030e28a86e1080102ce03780b280eb04ec7ce406d83ca07b49524067814e096456586a527ee01d44ca400f80ce116c06d80c3001d019e22d80db0c8a019c42880671cd6012c7df845b0c72191435a827b1d8200fc86f8e0512c24c742ea86570cb221147d48f5d119e01b47e08e871f7a053c1e593df1f7213ac448406d8d6a116c0258fbf04f6191431c806721be3b04702931d1092442c33f8775109a39ac42584eb0a1a17b47de40679cd6012c7df84c71f3a3b04300845b0d6a09eca1280f5109213ac632910b27b6212a007c00f0fe60a9c22d8645009609ec35a8fbf1d8235cc1ae803528be074c2878fc11d0e3ef2007c06d0fe6116c31c8645009618b413d80a704b20a9402393611f7e3c547c78fa5018a175432a86570cb23ea47ae90fb1c4a003c00e8eb326f60d6c0338f810656220c429831280cf019c1b5400f808e09140938f81001e3ee2062c6b51f7e4e9c760406d8fe6116c31c8645009609ec05382590d6a3efc76093a70caa195c32c88e51f523d74062806d054e0d742668055096d01b602389c7064a01b409344698f8e1db45c3445b8c861914025845b1f7e3ef4234846f1f3a5034702445b88d61fe42c4889d08d6190c322804b1f7e2b6c2d98e0508b61da42d88fa8913b11ac32186390c8a012c86f8af70b6645223fcc6430c8a012c6588eb888d7190c31c8645009611ac86f8eb888d7190c06186390c8a012c13d8fbf1c0a3b0456d845b08de00ec98e912f08d63ea47de8845109a39ac275814f0a1a233c4138fb90ff23f0223cc5b308f1190e02586431133333448848918a6e3bfa439c46908be3be23fcc6cf1dfe) (q (ReplayFast.packedGroup 6 0x4be412c8272806300f49e38d37006237821fdcdd51bc200e472743e38d4e1a8c3528c4d2a950d0e4ae83e284671d4432841478b42036a096c5670ea902fe23f823122ca4994a838a3f190a548c3dc8343211d02862488c3c8133165494e89c2812f1a9c35294ba811b11fc031c0630252018c09a801f012e105a031d187011a018c05380a1178d02361fd812d028e1f34046809900c64f4405392ff003e27641bf8383089e2b9c5d48bc724a625145e280bf04662f02227c35525fe007c046806322562cbc5d0801d011645948ee88b916ed051e03193d1028e4bb4602414780c64f440a391a71809051e1ce8146825b02341fd80a725fe007c5988bc9003a4ba204cc38f025902360538ab327a2026497f8a7113b20dfc1c18a8d156e2a9c00e86770d7a242c4848aa3011a2a0a04cc06327a202641a98ab1234e52f46348aa706fe2adc00386770f9a2a8c5418aa10b0a1c7c4fd8a45055224c43fd86950d3648e454a444796be1352031c06307f510aea63840b8cee3f8a096c0e50a8d018e538806313b20dfc97f93d1014e2c8c5e68bc915ce00743d88bbc80c727641c18a7106aa4bfc9e880a700c62acc55b8a83154612bc944857d0f2a088c38a4063844e102c03188ed105610ac223844f025a19c4971444f966a500c5d3444795c6500c569442b9642500c5c9440b95ea2edc60492e30afa1c5480f43fb814e329437d82190ac64ae20a3c0a70df6158c0a3950c87d7036c7d8438587f6470a1a5c0d301510b0630282fe83ff144c3a281fe849f012c0a841bb8c1206ce30e82fe83234314742834a831f180c17f4169a7e21fd208ec20303224dd2086c47f29b64f14149408fa3860162033c0671b22023c99d8fda811f3e3c0338d91011e3fc4025810d1fd2007c13d8f290546034c12c800d023a3f8430e84b90b2a012ca94872b186a111c98c411d9da6271442288a70776102c5648e4b08ea46fc524410d81a60a7430f893a811f06cc7f44067823a043402782c9011e05a47f88f8f00ce114c7ed4169823a0b34086411d80ce3f6c7c78ed3023a0b047f8411d823a3fa20a8c6e7194a1bf463b411d8096019c7ed8ed300f609c4010884d23721804086841109ce330c22e865b1fde198465f93630b55019e7c7810d00f6019c13d800f1fd204740a88409082a191c7f0805f02d23b4c15388b31e5e17ec7f98ff1180615a46204169821a113c0a884151fc201ec03382971e52185c02f8f8f021a3fa408e827b0d72215415f8f6482a35034086cfe9037601ec127842b00961e1c5c482a72a2a0fac7b282711f1e3b4c70a81511fb604347f08fed2b2215ac7f2410d87d63d940dd8ed31c2a05447ed824f0f0e01ec138818f1f1e0e1408685ff1fca05a47f9445b8f0e0bfa215ce1507d63d94057807b037609c47c78ed30062187430f8f3f1e5233442a643eb849e012c0dd807b09be00341f5840f885654a21f5c24f058a536a127c24f1c290b067828fe8837738540dd8ff100963fa41f58fdb08c2104416087871f1e3d941fe8cd11e610fae0dd8ff10f0e21420e4c811234506ee7c78e1503923fa2047cfe501761232033cfe91e1a364420786151fc2017c0338ed3006a3e3c138811d070a3cbc04785cd0bf63fcc4018ff1114e0fac23a84771fca06ec9c68134881f103c78684151fc23fa40258ff11b223b4c2fd8f8f04e20e12207c40f08b63852207c04b049f3fc47f484670bd5019e6c8824f0812152c7f4840f1fc218544dd80670096254a22dc24f21bd113e1668ff0888f1b7432f431f801e0bc62a08d8683cf02ec006831e801309ec006800881b3181417886ff01b20bda0efc1df03ce086a221c21f044227da1c5cabd071612cc54844418bc6176c17f4325864a2a5a21dd4b329f510de07987c48867469417f442ba99a1942210d58f2b350ffe12c916f27aa44621d7c553280a232a1d6c5570aaa1f0405d88ad0881057e57c815f156d0db64da929d17710dae5b48a470ab219dc635432b8946309218fc31f01b50bfe327800f0c910bb602880e90ba2332a16fd28305d90a1e32c85fb00761a04496895b11fe01fc35742839dce2e3a024c04500920b6213ec00f003d090e5598677156d08e61d3914d116d073e08b860a8393119c06d41bb801a05a2086c44f021906ce22f80da82a302bc3008ce08293059c7fd410b845a06ca07cc5a31d3d030e0af857705bd020e4e08ef680d3568c06d4063895e527200ec06304b2007413d801f0fc6036c034863b0c5e190406187c30d52327c358800d260a020c3a884810dbe12ec055843d04fa03e41438f0d1e4e5382041c0c300c60964034863b003a327c006913d0fc64c143588641230e036c13d801f02920d548ee810b02a21854041836c82a34c1400686b1090e107410782171e1a0e940dd851c82171904310810a829309ec0348641018618ec856410b8fc64c14006801f083a3c3446582d523760b62061c0690c5e018c12c87e302160254061410b80d2190406d8063003a09ec00f8485021618540068e1b1e4e0db2061c0690c5e18ec0318259003a1f8c13d80c306aa1d2c8bc8f41001a11a43b7937b002656cc27482d481870074034951b0c8218ec8c380db00c6096413d801f0fc6488c1d3820f0916185401587551e8247746308e2904fe10ec21b8f2711a2167c06140958e8e) (ReplayFast.packedGroup 6 0x10e021886e8633008c18c4097814e025a1bbc5e507d908fe11f837686fb006c1be43b38c0a150a095d50b02550dce204889686e31a443fa436f967a0cac582435d8d4a177a1a6c7d90a0a1b243808f16867715e4abe433988425664591431f8fd20be60318c84834329540d04191993e10140c842d19f620b440078b2e85a31ad40bf82fd22822dda167c5ff0bf641b2156c6770e2509e6069936a837f034c3ed40a3814606fc3ed40a3803e034c99d82a50bd60a940518f871f1611247d840a3a08e0a9488c8045014509c616786e484c71e4c7d8425f9e9a3ddc85d90528147079c05141bf813e018c033416985b6361a035c8d31ed6404c156825f05b601ac3f74053903223d200bc01700a601340b4800900aa2b6c1ae4169802e01542334047a1223ec200bc04700a609c4026816905aa004c00b866728660ed200bc04700a609c4153861f02d206fc02680130022005c13c83b506de110200bd1bf00a601340b482d907063184711804704e20a9c12b800f05aa0aa40df801704c60ad488982f90b2a0b4217cce890fc618f48ba4271809a014c0b482d5037e011c008827104fe361c37b955f06de15043284271809a014c0b482d5037e011c02a801104e21bdc00c8e1084e3014c026816905aa06fc004804700aa0044158865116461f8c13842b185e20062138c7a3173e421430e856682d3015402381bf02d209c40258b890e520ac40a89318856305a402a8047001206fc0258d89173e014c3018cf504fe2d1c5c68b4505f20ac47118ad485f312d424b42b18ce21af448988f1251224fc5a5857b099105a60238053054e187c0df8603001e524c00b815102d2011c029800f054e06fc30f860300120154008853526460ac43e48279173e43f468d8fb08563011c3018053001e524c0a8804d0e5a4c6409a800f00121cca11cc6670cd645e20dfc04d0f0e014c204800900aa0efa0a3c605255e4fb43178cfe825b151c3424009828e04b43be800d009a002411c8055002606fc19d845e837f04b4029804d028e1df4342839b001a48f411c82d50562002402a801500260c7c3e083f906720be41b981bf0aa21daa19cc21728e10be617c833904350c7e0a3812d0efa003402680530d0a00241ce823905aa0ad402a8013097e01a211cc12d00a601540268013047201643c2868906e20c7c1da839d10790c7e02a804d00a604b411c80590d12051c00487310e6a0c7c31f91a301890c7e11c877d143908e60a38053009a004c053800d0d0a0b541b8823920a20b543e38667076908e60268053025a051c053839d0d09051e02a812d08ce0134096800900a6015400982d905aa07c41a98355073a0ed43f68650825b051c096800900a6011c02a804d002208e4106834d06de194418f8018869b1f0c3dd87c1171a0d144a1883484e3180c49e4147809a1e1c204812d00a6011c02a804d00260b6416a8135028e07c41da91bf2282511427582711772249a096c00900a6011c02a804d00260a9c30f8263069a04b416a81f1076904b6323812c869b014c0048047054e0d34301861f001e54a41b78c611b2d0d36023805300120a9c131804d00260d3422083b4869b013402982d5008e0a9c30f80090c7a0d343338582869b011c0298009009a0a9c13184648013461c004418fa7be0312004c04d00aa0024029834d001e1a2402c829b031e4a1c1e5418f801201340298055069a003c3448059031e07c633680c4831f0154004834d001e0164026805308c900261a68053008e013400882a70c3e09e48898008825b180c22d4009825a011c029834d009a063c004946900a6063c026800d1936011c029834d025a063c006804d0d0a002400882a70c3e09e416a82b10552003c12b8055028e001c0f8885d28ce12d4616418f869a003c2ca804d008e014c1a6812d054e187c0c783b3002209e416a82b10552003c229825705a10ece029804d19350b4642e8066825b0d34023805300220a9c30f827910ee011c029834d0c8e003c00882a70c3e09e402682d1026a4244096918c85a30d340238053001e191c2298011054e187c13c82db04f60154026802f0026118415482d105aa46341f4837f026a0ecca288455022e3874713840d1de22b9c5d48bc72ab6232222acda10042211445a891927d236c21d9c67108d211546848999147628f45048a3309120eca22ac4551c3a389c300866888ab11542ff860102a240a222ad09b08aa21149f488b512324062234d447145d1156a3c866908aa4fa481e4461808e014c1a6864700220a9c30f827904f60154026846107d23ad47b58dfb1ac23dbc30081170cd111861a6804700a60044153861f04f204b602380530c7a005c15a8e29054e50cc30f87e302590d36029804700aa013400884611c4646fc65a8c6108d20b6416a8383055211ac1a6950b17720f421a6cc61237e388c1a683d1239204d4506446baabe0062234c01108c201540238469069a019a234d4db2a164bc4162820f1a6600641798a1c88c30154230846780960162230c053009a0b641c182d5002611841b8957322f20d62230c0112abe013402a801308bf3fec062445da2f219043528c3e88a7014c02a804d089f1d0c711436f8fc626fc93991b106de1ed220bc62b1d610d2e007834a8077105c021803b1c39105e6278ee084e7501489a92bc807b))))) (q (q (q (ReplayFast.packedGroup 6 0x516405d813b1f6231842cf85a300d6181428180250c6609e2035d33b230a168c27582a30176246c05c80ad053a09ec069824b108a22d412f90fb08121064661806a8137084443080d304b2007c152809b0c8e18f40a881f904224cec21841f98cc246f49ac409b84224cec069809b089600341c641b781a6003499d805903f1008e0698595001a008c04dc8610421008e0698def0b2a106410882592676007c04d863f054618cc17d93b1001a0d0c011928303e61e4416f8739036d084606983eb18aa036c99d801f04f60a8ca2e41f98ca241cc29a8b8902a21f5c394875483ef179441f91530e420c7207cc0f903ee030207cc1f7230e0dec07c41f7849a2cc2085c22d021601348ec41f18e4e1baa0f7c5db0bd2198431141d7a7720b520e3c1f100d1060600481c6829728143ee913a82773ec422880da812f04ec2a08096827701b401887df0096435436482d906ce1a84a06913304c5025e0c087df00961b241cd835502760e0c1908097029506060078c87014e1f9c1cd847d02760e0c4a094bb064d04ee007813b06b21f9c23e800f003e0d9c1fa8fb1001e012ca1a84330c12181c0419489164504ee007801f014e09643a8874b0fbe18d402590d50d920d9c4148fb101b60e441c7801d06ee2c8c07e84211b79026600792c3081901b602591a70062332c16c806d009a217a036c00f00da00c42a0809906920b6406492c3199e04ec05390a9138504ee0538fb105a22b4400388d909d90266007806d0a82029c04c8fb1003e13b42108dba813304ec03b800f00da321c10c803105a60b64053940d1392026209dd0a90a8200c416c806d079a003c05389c31f6213b400f948880db00c41698ccb05b215040538259001e0d643f383a51222082cab9806d10e9028627d8b288063150400784e90c123c9c009803100961904007943505ae0d643f383a51222082c350957310520c6caab403189d2004c008800f1e4e15043d486091e1a26449f080770692029c12c80a10ea21d2c3ef862900960b5c11c82bb1a8a00c41be86a5187e52241d284a104160834aab8533133e1ba42728181185228046179503093e52fa050c609001e321c41485de80ef029c12c868f0fb2028431593ab02760b4c03b86a7056a1cda03bc68f02760b6476e80a727620b4c66582590142206c9d58637001e0654ab9807712dd04ee34780a12756003c79381ee81433b0c0078c870d1e029c12c813b0a0900c605382590e96435a00dc1ed003607e416c81f90fb21dd435a86050ea21e6c1df878b085e10cc204803107da07dc0eb80a10caa19ec75e923f1bfd02863a8879b006207dc3ec878b234a029c12c87370a521a947d8930f0141075e7d08e091f0639bc7628fc30272180441240319f7e07e45b087510a161e6c30287d90f1610cc20483bf0eea1ad401881d7085e19fc47f8905119e46e41e08f9f1d7a37fc7be8f9b1ada0ec436b8141220613441438f970a6e4f7c7ab41f9872207ba0fbc4eb269221ea0f7c2d709d2004c05382590ea2065414c813b2ae61b7c4b7401b8ea207b44ab821919fe1b7436c801b19ee003c643841d2152273c1ba8358803707b43a88219001e321c387909f06b253240079141076a08ac00f801b100907b612781e5821e00320f0ca81258e2d34824410f814e07840f2810f0f3209da087c1e1013e029c1ef8c59021e173a0f2c1e1014e07943a892b9188107960f0809f014e0f7c95c8c5883c3027c931847e83bf077c88741dda50a4b6a0d0c2070521067e1a781e0830725e458b81a082bf2c0c41a4107846a445408392fd25da4b44060801d095a3ec2083d115234e0e0c9da810715562bb45d78bef043e0ab406480d125a204bc18f4107a76a1c3c88a91bf0692469c1bf87e9276a001c0af8677086a1c5c223810682df088406882ac820f53440af40fd81223b74059c55d261e02cc59a40c7845a06d40fc804d03ed02ce2bc8b2e812302440cf8b2e812315ec569406d86361ce420b402987be00a2026c1ed03ca07bc03692b7045e04f40268091254e13a414d82a5074a1eec07e80b3027a28dc20e85cb0a120f7c6f780c681fb024414d804d03da07940f7806d256e0e943dd8e4709d20d5c1a992a7088232948539095270212ac16940b381be0d92048c09100da07b409e816f009a07940f792b71866041c9528400812307b409e804d03ca07bc03692b702de30cc7188107016602d41b280fd0422007c117826106b2001c19480c720ce3bdc6dd8f4915a2410425e85ff0842024442b92c5165d05be0f281dd03da04f4026821b02de060a108c1e503ba07b402682110436098409e818386b2037c0c1421180da144c78d81e5003e07b40f792b7027a013405a8e31020e30cc1b280b3083a2d3a036c06d02df07b4130406d809a4d0403640c795a23bdc8008dbb20c6419c277905f006a1dea036c1e5009a05bc9c280c7003e0d6476b821100da018c0818e21100908460f6804d027a07bc10840c783da01343b9813d03de031c036821184e61edc85740c783da04f41088edd018d01b6117806d03de3b741f9842d8e9e418a066cf0d0c8a2142032d57f0aea03343d7806483e3198c0f8440d801e1a4a202c5fb22210fee3e8914a86fb1edc2934025804a0df21fcc06325650fb621683fa869719041a543cb806a1d9a1dfc3912461) (ReplayFast.packedGroup 6 0x3bdc833906520be00d489284ef209a418a014c60702923ec499d8015001a3abc02a802902aa50d40af85e50dd6060428786c701b602cc831415f80aa181c00a933b0052055400688291221055600a8fb107060e441c79187143a126c2924149801a186c3a590510c95051e1458fb0827b1f84ad58c6c81c336fc0708d988107408c6bf8fb1078e020a096cfb1051609ec1f78ad11a4a00548ee8dc106520ccc9f28c471b01049e753828f0d5902be0578c0b282d005e00b8244823746ec16180c4821700541ef40f981a6049c00a82a681eb105430a8351077220e2060cbb718ae2fea044d4db00d31f8c8ce800d011218ec1ab806902360b4a034c0f500d2042c0448641018200341ab87e3027a08e481f91a7215e07da060c51f09f60162044c0630b360d541ab800d021601a407a80c11d92129474c851b0112016435a812d01f103068d380630b360d5c085806901ea1cec19c80c109d6051c00e8b2f141a2c8c2588dba828f003468c8d771af2359c6b584dd1ada27442cb8d2f057e3402060c35700c60ce43f190af018204b600e8d7281830304693410b82162644a6d410ba9b6276400687e3215e2a6c16c409baade026a07ac8d729b6003478687e3233a29c417682d8817b090c553409b95862a3203cc59305e901a600a94da808f15e45534027871e0e8a00dc00f002a00642a0843c802b005400d91a6802b0054023801b027a009c006812d199601a4152829b00f2014475580e903321054a838a3f29e24d540aa8bfc80f3011c0348633054a003c13d800d00360054665812d081204f43a88605083a01e4071809b09d6249c62d8492813707f48a74079808e01a4007827b002a01e420484eb125d01e60238069001e09ec00a8409004e1d44302871101561b743a7856c80d3006c3a8806d001a006c00a8ccb008e04b409e80270ea218149c3864b0c3601a4028835915ba06641764069803e1d44023860519e10056023801b0ea218148b182a113224ccc0188359002a4e1c32594f513d2189c68e894d07ee186c2e99292808f1d4430282ff19fe011c30e801b027a17948f8820f2341011e3a88441003604f430282ff0c3233fc1d98027001a01a403180790466011c15080db05b20bb40ca40798ea2181417f852119fe006c09e800d069901a63a88441003604f430282ff0c3233fc1d9930e80371d44006807922c60a84164933302e6006c0098391073a435484f806880f31d44302839b07220e742f88cff0e1a427c36c807901a603d4099407980f2003c1c1875106b20e741c8950d0d4e007c1cd870f0c0a33fc17f91cd0e1a1b6c36e909f0be20efc013800d017a026c2e483e30a1a051a04dc187083a143404d40bd8d4e1a942cf874902be10fc0c38c7906da418a03cc6050ea20e4438686db0dba33fc38785f10706009c006864b053601e4286918701361d24216409ba55e0ebc30840798ea218141c88cff0c960a9417f839d2a1a1c3436c86dd073601e410a82170a62026c20e40798ea218141c88cff0c960a6c13d82ff08120e74a86870f09d60034527840902920bcc16180c515b65172026c3ad0315009e1c7804d0ea201e476e870f0a1a1444302870d0db2074484f9231036218cc14d82a1054a00341168353212a42bc3dd82d3004e02f47c6841c80f301343a88079129a534c95340798ea216641268d1c809b0e3c3a88edd0e1e18143a8810b254e192c76e870d0dba0a6c152822d036201340fd92e1273e145c20a807903410136302875102164a9c32582a10a260134227410b845a06c43a886330c3e14841ac810b256e1ff4986826f009a4b820d8c7510c0a0bfc76e8cfe834304f402881b083334f444ab41959bde44cc228418b930a4522037c06f03bd041e0539119056103de1c880f70536568207bc6090c060b643d081950046332c3d3876301ee181c2ee861f1dba1dd408393d10fba469c2e980e909b2268c653802f0eae13ac3a78fb10b76036ca60891b051605145988b2f165a170c29e4107a5720e2207bc61f048203dc303814a81ef224c002802308120014a4480f721623fe40c5839120e619441fe87a7020e32e49b18784820f19443eb9084800b10240258005032a1a8c16083910a09001605382591c5a18a402588cd0d420e440024059820e2fa45388aed00b228d453880ab1556235c594801f17d6007404281991ad6072c3de4059946a29c41c18aed175e2fac3ea837f034a0162083ca710342041c5e841a1a37e0d5c05593b517d607245378a17003a06820e4c35701562aac0cc8b28834300344b58e6e8333007404283d2824715ec091408f8e3e0d3c39f408b845212c4a2681a1105901660cc8bd0801b003400781c8801b022c006808f03920d5c0459187069219c402c8da90b2a001c9f78a3b13ee28f411387d51fc617020fcc423000d07268c3804b1e6614d4045800d00b20f945c681c90b72130a0e4c08b001a022c0258594829b0dbc053814c8367181c20a81b28117043c031408994020724045808913fd072650b8087152504ee6f7813a82a3003c0f28150836f18740e4409b94ce120c2034023a30e008a035c0230dc606da011c0d30136008c16682c700d64464138406b80d60a94711406b836e008e04d80230422007c022933b01a60a94a2c80bb027601ac0f991d480d74cec0698045054a)) (q (ReplayFast.packedGroup 6 0xa49f0801b00961ad471a800b019a26442749023002200bc2368fb1286a00cc01882bd013e11740dd409fa0460c94a7481c328f500c62748013019a012c01882d70b66071a046c54127c238d42048641011a1ea4025800b09d200bc06690230d6a11b41e186591f6201b415e8f0b039e3582046c54100c74f84014c00f0679006e00d80150a82003c99a833c80371814053825900960b5416c808d00361b7c1df8a251a89006e7d880150512003c2a0804b20a2006c21e802900c502360258fb105b20b542a0933b0235014e34b8d48808f00348df40218096003430686710b4a07940298259004215748e1957518ee461c2ca956f071a2acc4fb8ab1032208a41d48aa88043014c0f28da9001a18341dd802103f60e14987859502e2020c56988d72925008602981e52676008402387e10b29011e0f28053058a169400681ed004202341538705001a19c43f093f12ade121455b8ab315622aa44fb80470a5d02361dd8083001a018eab78a8c80a707942d2800100a612644a8865d2741014e0068e44809b16fc475916911da20ac043811d009a065c08987fe806700cc046803305f21eec03191bf046200041c7813106ce254408181bf026500ce01984ed00a61f9c04f800d0fd9027e02987e718ce5084107907504a9014e019835b16450136391820526cd00ce007803300a6027c05f804c8067014c8698353237e00ca04fcc6910ee00ca026c053178e2a94029804d177e28bc5e48ba9000e02b45ca80f3276a089434c87d115ce2f340d2875d102d014e029804d2b2e2a9443b8227013e0e5c0bd8bbf145e2f245d4800701e6127434c87d50e3e23b447488870f3e1f141b19352813f434c5ca4053954a0d5ca6d92fd043a4f0402685b72122565c2628383177e28bc5d48ae721a62f3407981a5172a014c944404d813e013405fd4e7178d013604f9597231a0aa4943825724520eac0568bc7172a2a945d4800715ce4ed49738bcd009a2212056d4bd178d027eacb918d05524a1c12b9229075616dc2ca900714e2131473d404d911e4a02019cc3714a20c045c04001809a01ec09a80331dee01340a38247009a01ec000809f015a03e47799590815b0134000940d2046044430086692081027e00083f880bf379477d846f1df101360698dba80670004164808c804300342074001813e36ec0198fb101b6017c0108001009a408c04f810f0812044420e80ad12363bbc30089011e9502b604f8021014e02b44f48cd3227d02b604f8033083a1874000804d2a0e32e48a7404d825e0394a7240018042017c0978fb101b600cc811803701ba043c20480a7009a000400a918523ae0f14452884f07963bec48d88730cca5052000c04d00be00cc811809f021e10241f780ad230a0002056c6dd02550006ab78000809b008402f8fb101b6027c51f95070066408c0878409014e04448b2913f0462273407f810315a2013400a9185015a27a4669891b0ade330a056ccb91009013602f809f0462008451f9165139a2b449e88fb101b60134019810f051a19dc59a40218042017c13d812f0066408c07284091dee330c27580aa8003044400085d7101a394477e88a513ad008602f809f021609ec019902308120444ab780010fee211c0108ef6809b04bc071809f014e013459880ad235a0fba056c0ad014e01345988033204604bc08784091f62036c14580bf1ca2246c77d8665002a21cc8a38efd26c614dc4eb8ef51136233c2d440bf81c613a2056c0a7009a2cc40199023006e04bc07280e3021e10240568fb1051613a406d9023014e246c77d8665002a17e44399147188a14dc54e8ef503c607ac765814110b60f12056c0a7009a2cc4097809f1f620fbc09382c90c1202248ff404d825e0394071804d015a18cc04f8d43017d01360568fb104f6027c2048111009902b604f810a80bf04bc164812908fd00ce0a4815300650136ab78001291e201a019c05f1dee01340978d3b09d60524056840902220eec041809f2ade000440490e52a2a541c20a829729e22ff409b8e9300660582026c149025e3ec404f8a3f00be4d6c07182010a0e013409782c9013e042c23f404d81b6043c77d8ef908ae10540268eec82a70eec7558055015a11fa0a4c14900bf043c83283bb0106102408885fb1166017c20a904082933c3477b4105aa4e2a9a07ac67715d1022e043808a815b027c1ef407382820c5a037c213204501568118083020a01540e9906728be13ac287850920c6417c367806f00e636a483286f5123a213c164906720ca17dc1258ef680e7419c82f86cf1c6a01cc6748ef680e70b2c15e80f480df1cec0a44055a046020c082805500e601ba02ad1011dee106c6dd803500aa0a6c00a813f1d5e557c8338fcd137a417a02ad1011dee106c6dd80350c0e01540aa955f1b0e054c0f2872d05b641943c785fb015a0acc84d8f73108a19642a44155a2023bdc32381ff083636ec20a904100be10248338f2f0222179c9f741538c3e0bc432541498c0e187c17f4105a046020c01440f5a0ce418c8328e3512063dca059c0f5036500a6892802920c603f41f540299f6200a4059933b2a4502ce2e78e350166106c0f040b39d5e417c1d88f49005201541538dbb05960af402e90651ee60b7411d815302820ca40828fcc80533abc02a8349001a13a400a802918a2) (q (ReplayFast.packedGroup 6 0x20148c681b9000e162c3d6816480872aac5f58baf17de2bb411282ac80770e0c074800b00760e6c1a9818d23a500ee074803b002a0d240518035026a010c005835701b609ec164837f01920034461909b109221c41cd91d302ea22640488093024e06dc050412781360c0456f40a18142039415680e281430c045b682ad16f90246461804304f603241858307073203c457a8091036e0282048c55d0121028618981a5176d024e14d81668123147c27d8bea8077003401a80e9017604d400a82c901b604dc3f84035806a06fc00583530736474c0c68391016e014408c810f26aa503430391870c6605f4093859f13bd00d6007800b8586043c08980350142005404981bf281a181c01d80b501220bcc095800b0c560094a5c859e8127007c05080930153522420e8032812700540508035026a00340548415027a002c049413d801a04d401a80a1002a02a420a861d058604ac4ac81378722461c90540a98586044ca0693f7268a0fa4095800b08f1028605080a90232503420a8fb1230e0682054c0a1015204d4164801f026e00542da41379cd6005400681371aee35b46bc8b0f28e504de7ce84111f6102a61648ec0814300d400f82c90586043c0898015007e06fc01d8bed0123181c0288d87027e557ca04826b00ae1f040f88c6c807f0b2409a8015001a3ae47b34035803e04d416482c30226028404880a902323b0400a800d006a00fc140813702d239ba09bcfb108c6113201fcd6f1aed00d60068e9b15d200d46ba8d771a3200fc09b4035801a3a6c01a8281027a39bc09b8e6c827b3a6c0b481371ebe31e47d5813d1f8905a67e38f611f5a3c6409ec16911cd04de8828845218604dc3bb85711ec64d7c7d74137a20a212488590cd11463d62054c075001a005428f853f17a102460508fbd01222c92050c01f05920b0c087811301b602a40508119037e02d409b8051281a105401e9063164e25dcad58b30826f01446a0940d082a361c01e89ad027a095424940a1802a02a400f81350592354c28f80a081534c3c1c8858a806310240ca8137091e129c2d980a88003000401841c780021cca0e1c00104b906fe000854e80ef01dc0f74059800201620dcc0010611052e03b814a836f000422141b18002079a0d7c00107fd0686000836c833300041b5409580ee02520cbc00108010656000832a832301dc134418b800217420c3c07709c50516000814483030004124417d80ee1e0a0b2c00102c905ce03b84f682e301dc1b8415f80020a4a0aac0011a7d054e000853a829f00043a94149800216520a3c0010e9d04ee000867c826f00045f3413580022a6a099c0770a5104c6000838a825f00048bb412d80025162095c0011439049e03b8580823b00045dc411b80024b4208cc0011195044e0009118822301dc64f410f80024ec2085c0771871041603b8a56820701dc50240e9800203a207fc001129d03f6000894a81f3000451a40e5800228b2071c001148103760008a2a81a7000451d40cd800227da016c077005903160008a0c817f01dc2f940ad80022882054c0011429029e0008a3c813f0004518409b80022822046c0011471020e000813a80ef000412c405f8b1e031a000c05f01a6042c02f85cf0252034c8b28231000228fc4e68bec800344ac00080d3014e44fc081886880bf391400080d3014e44fc081849280ab04145e8403196622c9459a8a0d15a605bc590402981a60a8c054401b88120f0a008c0850009002e1c8807718c10016a2788ef103a0772001c00318ce0224036400380961ad40058005006238d413e801b00063bec02f8ef91a7a3bf486089d3120a204c8dc85fd0052053c7d840038062006c13e8e350096003c00882cf0106509c426881300aa03f401481cd000605f427e92aa80ab00c40088083006209f4002800f014e06ba018c005009600c41dd834307d500c6025800f20464cec0418fb10586001400586b520c6419477b8dbb1ee603f432c90b48053002c02590232676015421c8083000a1ad474a8e511d2e3a1c7514005800a023404d8fb1058600c413e80050c02027c14583cb108a212445a910b1d260eec02580a70bde4fcc30083bb0096003c35a880b005210248228ff904bd027e13e8dba813700c40028011011b015474940319dee002e164800a800b09f41f5804b20ca055c02580a700620b240f98fb1286a414488c8ef7011a00540028083025a0a2c1dd8299037233b4a60400582ae0b2405381f32232023400a804b0136408c8eb8cc308120014a4483730c3a100c2d9920a813700540259051286a07cc161800f014e181ca0688cb0a9e00ec320862b198e02d405b83590dd60cd41cd821a811b003c2a08d87013500ee28093548063002c77b8dbb0bf638d423680830016420484d884910e21ad47d88117061500be77c906b27363a52014d117080a3dc2008c0110036419a008c00f0776002c0148641002100a61dd827d009638d4017802908da3baa014c02f0812321c00286ed077609f400580a710c600a4275957f28d62c32017cef10c020eec13e804b1c6a4514236802f0daa0464480402f8096002c2a0809903ad00a601d902300961ad48a28dbf1a7a37042fa886328e6195c27984f91a4a36c46dc8c9d1b79004631a87df0696012c7d890d505aa031401981b72911002e9f08541011a) (ReplayFast.packedGroup 6 0x9406f81290259009601780251e4e0b2446b812900da00a40dd80a880db000c16483a10f720e7c106802f1e4e013c0748025052e0d1408681b08097000c6028677180100be027804b005e02ea025cfb1059a3efc0128f2704a60afc02782c9124200bc08780e9016e3e5466b91a7015e16bc43c9299063605ca017c02f1e4d00960129577006e3ec2015c0030179009679382bf059200ac79382c904a6009446b91b5213e04a4001839f041a0cfc0af8066804b0b248d380248087000c0dc4025806e036c01280190302146479384eb057e0b24166804302323982021ce2306a63b24063805b055e402a012c129004900de0018146804b0b248d380190a02013c71183a10232167c3db81ae8037000c08e80428033006c00c8edd14e21c3a00cc0250036184c15f804f05920b3407480bb016e006404487110dba1b6c8d491a70b0d00660018d3b234e168c00c80d501050096164801b0096022476e95770c26013c38885210dba00942ce8036804b3b7401280e88097006c02782c92666235c3874037806e0604025403780da55dc16680371f7d01b6036804f1dba02ea036c4f5059a4172025cd3b00e900de00180948037000c166801b1f7e012c76e806d006e02560cc8fb080db52f4025c2cd003600dc02784f50176417201bcd3b0302006c632402b87e20a541eb401b9a76006c0278181007e13a48eb956f1555006e00d802b005f0a84711402b80060b248d3801b11ae0afc0158069231a124a015c0030592469c027802f0925006e15f82c9000600248c691a70925006646b870f0fba08fa007c0e301a6026c23d80e480170254592400384fa003c001800b009627aa009c0db17e21c3c2d181831f89003e00780db0006012c35a80131f3a35cc7d48fbf026200dc32b801a8027003c55380db00063c34005804b0d6a004c6b98fa91c0a3b047df92910bf602141ea401385d63b02001c0130a8202640368013045609f4352800f00322144001802b0916083c8e6827f029900ae30e81b3005602ca036d187002608ac04b401380261a0c005804b05a9004e03680132a96177a036c00f2359018e0778124801709f4031800b0172190403640b980c6461c04b4063801e018c0338789020d018ea9081bf017202d412a811300a2003c3b48d870456000c031827f237e25da07bcab701c6021459a40bb817603a206ad18d001102be0a4835d06cd028e00f8d9a814309d4a4e87b311c102763e8809d122a24aca989496813b2084418869f040e4b3a01ac57d232a23ac484916911d2223447a84b50f9e0e549909313034a07643ae847b01961e04368887d006a1f1407780ae812b021404f409380022f8c59840238046052a048c023247901e60118c9a801b003484540778c0a03da037c02311b901ae011882e80d302740044061895210aa023c01d02d500ce254833a80630c0c0c2402b8e9a0252011c0470039008660489b3136e2bd46508bb6803b024400681e5012600c400e82a7059a4fbc010401d812207940498631001a05449f881710c06012c29a9323003a01dc01587c8803b180c04881e5012618c4006815127e205c40259359003a036c01180312b2202a40c583cf248e38d422c850100c2045c010402383ca012c0a4402181220794025807900d20794025800d02a218c49f8817100de008ca6d87e305960e0c0e3806b23da02a410980208047012c9b88023001a00ca037c00d02a2079403781090fc64212037c00d03ca012c941849900d601bcab780cc80d30794034809280df301c24c806f077602a2049c04b00f102460f2844100960034630853480f300040e3406982a200aa019c2a70596536a018c04b0045007602581e5038d0026095801d00120004036401d8012319c0954017833a0a14a11400980122c64018801d0012005c1c88b34806300241c78ad2803b00241c18b20802f005c004830116620004003897112ea2a3427894b9165d005e062800986fe00041c78391070604ac00386b5002e0bf407280e3013603f407f80cd07b60024a5c817e80131f2c2be86bb11da23a490488f901aa223400486ef0de2056494093130e360c541558880802f04ac0008007072202b45be8a9510662dd400f838328860d640c4806304fd00263ae8399111a1e7c1709280800300c4095800910ee01a41c8801d14e200c40004009806200249438e2318c221dc00e91bf00f221a424d40098062388c6308877003a46fc00482a9023a0f42004c7e3074e083c10691bf003a388c00f80890062463454680330012077c611801680872c8459a8ad30d0e2cba019c8692add005e30f80432abe005c396834080630074001804b0c8200cc01880da80870bcc17b8d330f861e3a01fc003004500f6069901d01b900eea558ab2806b0e6407887be805f56cc074400b871e002ca06802f007d002e017800b04f604d41648035002a178201ac00b0c8e003c017810f023201440d98fb1007a065a017c3910706002c1a9800d06ae22641ce839b0076011401a80db026a0b0c06480150122024c0178033077a001c02181370a3d00be00582c3059204d401a803b008a0e741cd80910126005400683571132036c20491870b1604ec09b802e812700341ab8899230e024a021c04302a9024e06d813b204502461a9800d06ae226408990cb01224d1405440918692)))) (q (q (ReplayFast.packedGroup 6 0x1c01180030d36088c084939111de243c1c1807520b500be180905a804700542bb81c109d6000c00e80ab005e168c0118b711e122df433b8ea4805f004408180068047008c0e084eb002a088c00181090aee4e4447588bf22d2168c01b80d1005e2adc43b87ab034a2eea01bc0ab01b60154736402f803a034433b847308e20eec20f81e88047004400381c10006027c081887701c619dc0a74019855200a2009c07f00c500460098019002a088c00181090022036c050809e8023004c00884eb005e1f7439d81c10172008a017c29f0006042400a8aa101ba03440614013802a1cec2bb81c109d6000c00e85a3002600dc39d84eb0382005400985a3002215dc00180e3174e035c5be90d3005d00de33b80ee805f000c0178b3501c60c0c7de402f8e7613ac3878b5d0029008e1c8804680330d2463040118006005411181090aee4e4447689250e3e0ca427587d51dca1cf41a486ed0de6309c1c880d8800700dc00a80030722006403640038006005400e8023000e1f4c0088fbf005201dc154944f11da23a4492804b04ae00ec0548e231dba0d241a9806d014e00bc222403b810608a401d809710ee434c9438099014e02541ca81a502f610da01dc03b0105012ea2788e910d6020ca5080a721a6025c07882e68023005401180070006020c0088076807703c402880d10245008e04188d70206035403b8085003e366c01180f1012e21dc53880b480470054081806d00ee235c041822901262074477856080070054011806d0096024400c88d70006001a00cc06900ae020c1c1838f01324a3c0544003802a008c041801d00ee513c477881d00be000c00c80670075006600a802300da012c04880770106017c00180a9289e23ac8b4827b00ae01ec08b808100fa47440ed92fb009e064c0ac81a3037a08dc186888b014e0d4c76780191499017e00a802300da012c0488077289e23b444388f50f9e020c114806900ae0704711834906a6248c053803b01be0e5c0bd832d022a020403e805f07c21efc09c804f0356208a048c06900ae020c06a800910ee026494780a9071e028c03b404b86fe01d4003804b00ed01d646b8000809700741bf8029004600540418229289e23b447a882b110e01d408a8085010e03540748091015202d402582b9073e0e84a8f820b0f6e029c1bc831b030d0246711834906a6029c0bd832d10320c341af9095013101d600a944f11de207447488df111a23b4415801d06fe00a4154802300da01a402b80830076019c05a80990382388c11693050eba0d241a987b9003e52fc0cd820702ea080c0bc817702ae047c1b480c900720c340fd81f505b20d1c2ae81b52272030420f80b10792183a033c029010621dc04b800901e20d4c08f83a101921ee416c93f9063209442ad4023802a020c1148c6102063b741a4800700ee02a43e9944f11da23bc47a882b103a008c02592750336081c0e5811e8097020c08a808501aa0d4c053819f038a2062011cedd015201dc08180070722020c00a80bf0046045c8e8804f00871d942c6806e8047040c003839118c2366c41b803a8023035411480af0021005600a834900463184602402380462bcc5eb807501a6194c0b78b7710ee2ed2011c771002b0054064810d00ce034c5eb80d115e60a84048401597ae043404e8067021e010c025863f002a18cc011404395e6019c086835317420d5c0038ab100ea0424069801d1f7e010c43b8bb5034a05bc6028391014a2f7c14d9286814b05ec1cb871f0fa2089400e869901e6029440083612009043e033810d15620d4c5d0817b072e0d5c003871f00ea1f44069822504f6043c08489af003a0e3c76e8029180a012c4ce8b7710ee2ed43ae811117be1a0c34c80f31c6a36fc82987a504120064040807d084a06a411b8efa8223001c38f87d1250e095c0b692e6821f2d84033409d813a043603a8b2f01a60c0c085c1091f6102765e38067013a01d4069804321a60d5c5d081f9156102765e3806700ea04240698357156202740034109a30e00da083c02b1f7d040e1c88088805300a416b40ef8e1e55fc83e40d98fba0e4c8d58046814702140514003800601d2022c7550dfe1c1c06c876080431e6c022400380060082049c003012500ee001803a81d3000c5e440c18006030202cc00300b1037e0018bea81ab000c59840bf800610ea05ec00307f902ee00189868173000c4a640b78006054a05ac003112902ce001812e815f000c7d140a980062bd2053c003174502660018bb6812f000c5bc409580062f82041c003014d01de0018ab280eb000c600406d80063022034c0031365015e00189b680a3000c5ec404f80062fea022c0152b4100be3bc8f94804b0e44012402980320b4a012c025000602243284025804a176c3848077234e00743d080190d6616e4a1e4025800600940288045011233c2012d1a7003a006476e81c280333c9c16491a700060b34164804f0032009401482531dba02ec07480b51f62124c8629563022100a60128edd021e015c00482c9009e0afc05d8019059a00bc0144057804a006415f804f1e22042c56640298112094c01480572ac61b0a014c06900521c04011402f804a013c15f8edd021e17642f28057001200bc02785d91dba043c2f28057001218cc86f402f854618740544029820619bc05f4025809e) (q (ReplayFast.packedGroup 6 0x1dd40028109003a0e0c01483a1073e0adc15c87b90f6e082c10693f906320de41a2802d212e01240c3821916de021c070401f80060054002801d1f7e19dc6258b7080370014001801518962a5200cc775000a00741a98019016e041a00cc015000a004c008857916e1004e0018c4b002900460028003002a00445b54005800a15740068e23071e3b74063805a801b15742c583370eca01ba002c005003200343f1872d229a0d541078044801b21dc009800d002a000c003801f166a0094546801b1c460d2403080da80372cd4590897112ea0054001919511d645a4114801b15a6033c1ec83810045009600f8013001a000c59a801d07ba3efa011c1590069007e0038013002a000c8ca88ef121e050c01580308033004c0068001003a02cc05d8fbe802700340008003002a004c5948103000e050c5554013801a0094002801d10ee0e443ee80790052468478682b5041a004c0ea818f0215004e099816304d900368698005800200145cd800d174e040c1c88c6123420d64107801300d60a6c2dc40138e121c04133400d802a000c8ca8005131a23ac484916911d20b6c11487d502122a84006800710ee2e4c3ae877f00262b8c00f81d9264211ec38d87191a91004e00a80070006388c1a48061172d003600a8003232a0014006801327822b8a009c01500064654002800d131a26244759169045221dc46b8b9306fe0f640ac8026801b23bc40e80150452000c0848b1f06062a840a180852486001c2e380eb173221dc53886b117260bdc9938ae2800b0014006801302060d64630401380062cd418193cf15f200545ee80f70a71003600293cf000600740068ad3060603d47df400d800a21dc00a800305b60004084801d001a2c841818fbf0cee2eaa006d19511d624248b488e9111a08a43ea875d03b24c841ec847b26260e0489891c5019e04e4a0b831110ce219441388fd02c2004437c400590ee0054001919511d624248b488ed110e23a4114800102120064009800d000e1f8c2628a7125fa01641ab820f09a6191c84280050e4a2fdc5778bb1017a14b2002c877002a08a4001919511d223b444388eb22d2242400c8013001a001c2628a7111ae0dfc000805906ae4bf410787e309a642140118331047a00145fb8aef1762269c1878026800b0054001919511da221c00c8877045223a447591691212004c0068007098a29c446b837f000201641ab92fd041e191c3f184d3210a008c0bd832f06620e5c46d87d50212148c0028af9179a01347d8400582820054001919511d6242447688b100021f54084800515ca2b9c9958a45010e20b433a8041082500160a086d7076208f400a82290002000c3ea8109003a009c0398ba910fe013404588d51f7e001477f4027a32a23ac8b48229006a05741ec4023802a000c8ca88eb121245a447688db04521f545518ab715062ab499581d90eba0f642918675019e31cc295400d84ca042400a801d0e3e52844af8023045a0e3c711930500520d2400690a105de4c0407381051559008e00181090e7621dc7fe82db002a2e7400f8893281d007e44687d503b21d7498993210ff60e0423d877f238a1b44029401380320054001919511d20424009801f000d004e1cb8109002a1c7ca5080128033042412b8019003f1f8c1ab8101007e0a9a00cc257072e0054001919511d2001c38f801100274a1c43b8001002a000c3ea801d15462aac55486990ff61e7c55b875f072216e4aac8aae8023465447689250faa5262005d31307b204e40ec80390069001633b86730cea4654475890922d223a446f88c111124e0c3ad871d103e00e40ac80cb238a01c436789172186233c42087eb21fe133c1f393c88003005401180030022001404d919511de2074114896912ca13ac084801d01562a0c005800702062be400c8ad30002051400f801324863efc09083d301da19dc4dc815b0c1d0066002801100322b7c43b8ae50016001c0818af90eba005454180230006026c8ca88ed116220ac114810911ae434c1bf8ae305ca05ec3238ae709c2021c27f84128017005400880051506008c001809b232a23b4492801915be04240a18ad321a62b8c5ce8427069e111412b8af90dda01ac2dc40059dba008c00c8003021200540138a711c46001c1a4924111da23a44158887124a23040178229000a002c55b814313562cd48698ba7281e25b412b825b250e4f245f2400b8cee0192002c015045204245ee80db154e4c0c002800b21a62e5a017c0150006008c0848a71248223b4492800701c60334017957f0e81009e1c780230032000c00a80ad16fa2a54114919511de20740138b1911ae388c003834906a64c0c5b54027802a000c3ea8109028602149218007040e258c0134023802a15cc00884eb15d23b742bf40198022005400c855d0abe008c03787651dba2bc2011c01909d615fa00cc003002a004400c8c4b0135006600181090046001c00a924111de243c1fd88e910d600741c7802f00320ba2017c22d018a033471183b7044e0d241a980e326060372011c0030d36004400a81030046038c04d838f019a01d411386bf013d008e001869b002a0c0434e40118022001c08180150aee008c001869b044604249c888ef121e00bc01b80150aee088c0018109272223ac8b481c109d6038c072811b07b100de00a85770022) (ReplayFast.packedGroup 4 0x3341a482a9002621dc072875f035a125400c80c5002e24e41414019800a000407c801101c6010c046801500061f54084800b013632dc47488df0aca004c43b80e518ae0b6c06688f5034e0034003822304f6434c18280dd007a027c43694a110320174935842901f5004e002801101c6033400a80030faa0424005809b000203e4021808d196e23d40d3800d000e088c0568009053e0374a5082e31031004600a80050016026c111800302121a1c0728877015a1a6caaa809e801b0054002800b0136042408180e30d0e03941c18088801729c40018109002a001c00280cd289e388c76e834901c6102c04f40058026002c00280030212005400e8b7d02060e440038a950286513c58c88ed053e24945b58011011e1574366400b801a000c00e8005001600247df8677002a29c40038aa702862c92006c00300361a6c002800b001200543ea8109001a006200dc003003a001400580092b163efa005c005002a000c3ea81090016001c53888d706fe0e0c00d897f13062a5456f8b6d0afa069401381591351006e005800714e2005400187d502120034180869b0033244c360400d80060054478800d2329002e39d8005002a08a400181090032388c00d944f2a3e23a4475888d22d2007c180897f13062dac56f857d00462db41c0800a8047))) (q (ReplayFast.packedGroup 3 0x1f54084801d0016026c00481030722010c003800f8052023406682a90aca32dc47688e91056223446f800f01ca1d7c9278495035a072c0cf8c530505003e00e86b300420e1a004c0050016026c00680c90006005400e80e3001e21dc1c1800911ae00a416c825304a2001c06682b70b7a03741a981910645003e00280e30006042400a809b251223a4446857d0446003407f80fd0faa03943ae800f034a0e043ca8659135200cc33a86b70ff600e498986d326fa04e4407918b24b62102006c10b002a000c3ea8109000a002c04d800101f200440718043011a32dc47488df111a15941c8800d000e088c00e8c610052) (q (ReplayFast.packedGroup 1 0x3e400a80030faa042400e8c610722010c1a4800e80130014001801d00123efc0718677013d0026005834918c20022005c00d0002001407c80150006) (ReplayFast.packedGroup 0 0x11870012040c003800500123b7404d800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34798 : (runProg 6 (evenMask 217) (s34798,get4 s34798 0) p34798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h86 h88 h90 h96 h102 h104 h108 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s34798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3345,(R (R (R Z7713 u44 44) u104 104) u108 108),(R u1 Z3 1)⟩,⟨(R u15 Z728 15),(R Z4747 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R (R Z5581 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u49 Z2551 49),(R Z6951 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z152,Z3561,Z152,Z152⟩,⟨Z973,Z4902,Z973,Z973⟩,⟨Z2019,Z5959,Z2019,Z2019⟩,⟨(R Z2778 u22 22),(R (R Z7132 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1192,(R Z5160 u102 102),Z1192,Z1192⟩,⟨Z2167,(R Z6717 u88 88),Z2167,Z2167⟩,⟨Z2997,(R (R Z7283 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4314 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z5469,Z1510,Z1510⟩,⟨Z2366,(R Z6811 u104 104),Z2366,Z2366⟩,⟨Z3200,(R (R (R Z7496 u44 44) u88 88) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3399,Z7747,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z4799 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,Z5761,Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z6997,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3637,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u116 Z1011 116),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2040,Z6131,Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R (R Z7165 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z376,Z3858,Z376,Z376⟩,⟨(R Z1282 u90 90),(R (R Z5223 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,Z6739,Z2189,Z2189⟩,⟨(R u63 Z3035 63),(R Z7325 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z618,(R (R Z4394 u26 26) u90 90),Z618,Z618⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R (R Z5517 u26 26) u90 90),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R Z2399 u102 102),(R Z6841 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3225,(R Z7529 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R (R (R Z7777 u44 44) u104 104) u108 108),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4825 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5793 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2690 116),(R (R Z7029 u44 44) u108 108),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1109 86),(R Z5015 u76 76),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2087,Z6335,Z2087,Z2087⟩,⟨(R Z2884 u52 52),(R (R (R Z7210 u44 44) u88 88) u108 108),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z3882,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1389 u95 95),Z5270,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2326,Z6760,Z2326,Z2326⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z7370 u104 104),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z671,(R (R Z4418 u26 26) u90 90),Z671,Z671⟩,⟨Z1734,(R (R Z5544 u26 26) u90 90),Z1734,Z1734⟩,⟨(R Z2479 u44 44),(R Z6868 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3519,(R Z7821 u104 104),(R u1 Z101 1)⟩,⟨Z941,(R Z4874 u102 102),Z941,Z941⟩,⟨Z1937,Z5824,Z1937,Z1937⟩,⟨(R u113 Z2732 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z284,Z3735,Z284,Z284⟩,⟨Z1133,(R Z5093 u102 102),Z1133,Z1133⟩,⟨Z2121,(R (R Z6612 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z7250 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4106 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1454,Z5299,Z1454,Z1454⟩,⟨Z2350,(R Z6786 u104 104),Z2350,Z2350⟩,⟨(R u127 Z3151 127),(R Z7409 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,Z4658,Z706,Z706⟩,⟨Z1775,(R (R Z5563 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u113 Z2529 113),Z6907,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3355,(R (R Z7718 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R (R Z4754 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1818,(R (R Z5585 u26 26) u90 90),Z1818,Z1818⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6957 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z160,Z3578,Z160,Z160⟩,⟨Z981,(R Z4917 u76 76),Z981,Z981⟩,⟨(R Z2027 u104 104),Z5999,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u86 Z2788 86),(R (R Z7140 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1205 u22 22),(R Z5164 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2171,(R Z6724 u104 104),Z2171,Z2171⟩,⟨Z3008,Z7292,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4369 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u86 Z1534 86),(R Z5477 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2375,Z6818,Z2375,Z2375⟩,⟨Z3209,(R Z7503 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,(R Z7753 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),Z4811,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1880,Z5770,Z1880,Z1880⟩,⟨(R u116 Z2678 116),(R (R Z7004 u44 44) u108 108),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z192 u76 76),Z3644,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1023,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1023,Z1023⟩,⟨Z2044,(R Z6179 u88 88),Z2044,Z2044⟩,⟨(R u127 Z2846 127),(R Z7174 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z3863,Z380,Z380⟩,⟨Z1341,(R (R Z5228 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2230,Z6746,Z2230,Z2230⟩,⟨(R u127 Z3049 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4400 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1659,(R (R Z5522 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6848,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3229,(R (R (R Z7541 u44 44) u88 88) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3491,(R (R Z7782 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4860,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1925,(R Z5799 u102 102),Z1925,Z1925⟩,⟨(R u116 Z2694 116),Z7037,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨(R u86 Z1119 86),(R Z5047 u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2095,(R Z6395 u88 88),Z2095,Z2095⟩,⟨(R (R Z2909 u88 88) u104 104),Z7216,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3983,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5275,Z1394,Z1394⟩,⟨Z2330,Z6768,Z2330,Z2330⟩,⟨Z3101,(R (R (R Z7378 u44 44) u104 104) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z682,Z4482,Z682,Z682⟩,⟨Z1753,(R (R Z5548 u26 26) u90 90),Z1753,Z1753⟩,⟨(R Z2504 u104 104),(R (R Z6876 u44 44) u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,(R (R Z7592 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z7828 u104 104),(R u65 Z116 65)⟩,⟨Z951,Z4880,Z951,Z951⟩,⟨Z1941,Z5843,Z1941,Z1941⟩,⟨(R u113 Z2743 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3758,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1153,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1153,Z1153⟩,⟨Z2135,(R (R (R Z6636 u44 44) u104 104) u108 108),Z2135,Z2135⟩,⟨(R u113 Z2958 113),Z7256,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4135 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1473,Z5310,Z1473,Z1473⟩,⟨Z2354,(R Z6794 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3162 127),Z7445,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨Z1787,(R (R Z5568 u26 26) u90 90),Z1787,Z1787⟩,⟨(R u113 Z2534 113),Z6917,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7733,(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4774,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1831,Z5640,Z1831,Z1831⟩,⟨(R u113 Z2575 113),Z6974,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z165,Z3593,Z165,Z165⟩,⟨Z991,(R (R Z4928 u76 76) u102 102),Z991,Z991⟩,⟨Z2032,Z6015,Z2032,Z2032⟩,⟨(R u86 Z2797 86),(R Z7152 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z353,Z3830,Z353,Z353⟩,⟨Z1248,Z5179,Z1248,Z1248⟩,⟨Z2181,Z6730,Z2181,Z2181⟩,⟨(R Z3015 u90 90),(R Z7310 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z568,(R (R Z4382 u26 26) u90 90),Z568,Z568⟩,⟨(R u96 (R u86 Z1541 86) 96),Z5506,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2384,(R (R Z6824 u44 44) u108 108),Z2384,Z2384⟩,⟨Z3215,(R Z7510 u88 88),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R (R Z7759 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1894,Z5775,Z1894,Z1894⟩,⟨(R u116 Z2682 116),Z7014,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2048,(R (R Z6216 u44 44) u108 108),Z2048,Z2048⟩,⟨(R u127 Z2852 127),Z7184,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3873,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1367,(R (R Z5232 u26 26) u90 90),Z1367,Z1367⟩,⟨(R Z2238 u108 108),Z6751,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3057 127),Z7354,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4408 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5526 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6856 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R Z7799 u104 104),(R u65 Z68 65)⟩,⟨(R u86 Z902 86),Z4864,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1929,(R Z5808 u102 102),Z1929,Z1929⟩,⟨(R u116 Z2698 116),(R Z7046 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z262,Z3701,Z262,Z262⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z5054 u76 76),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2108,Z6555,Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z7231 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3996 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,(R Z5281 u102 102),Z1414,Z1414⟩,⟨Z2341,(R (R Z6774 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u116 Z3112 116),Z7387,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z691,Z4574,Z691,Z691⟩,⟨Z1762,(R (R (R Z5552 u26 26) u90 90) u102 102),Z1762,Z1762⟩,⟨(R u49 Z2511 49),Z6884,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R (R Z7623 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R (R Z7835 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z964,Z4890,Z964,Z964⟩,⟨Z1948,Z5857,Z1948,Z1948⟩,⟨Z2753,(R Z7100 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3762,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,(R (R Z5110 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2143,(R (R Z6676 u44 44) u108 108),Z2143,Z2143⟩,⟨Z2976,Z7268,Z2976,Z2976⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4197 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1482,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1482,Z1482⟩,⟨Z2358,(R (R Z6799 u88 88) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z7461 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z4718,Z716,Z716⟩,⟨Z1796,(R (R Z5573 u26 26) u90 90),Z1796,Z1796⟩,⟨(R u113 Z2538 113),Z6924,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R (R Z7680 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,(R Z7741 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4780,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 Z1854 116),(R Z5756 u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6985 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z174,Z3620,Z174,Z174⟩,⟨Z1004,(R Z4956 u76 76),Z1004,Z1004⟩,⟨Z2036,(R (R Z6084 u44 44) u108 108),Z2036,Z2036⟩,⟨(R u63 Z2814 63),(R (R Z7158 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨Z1273,(R (R Z5208 u26 26) u90 90),Z1273,Z1273⟩,⟨(R Z2185 u108 108),(R Z6734 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3019 63),(R Z7318 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4388 u26 26) u90 90) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5513 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2393,(R Z6832 u104 104),Z2393,Z2393⟩,⟨Z3221,(R (R Z7524 u88 88) u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,Z7765,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4821 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1912,Z5784,Z1912,Z1912⟩,⟨(R u116 Z2686 116),(R Z7020 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z226 65),Z3666,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1058 86),(R Z4981 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2052,Z6255,Z2052,Z2052⟩,⟨Z2875,(R Z7202 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R Z5238 u102 102),Z1375,Z1375⟩,⟨Z2300,Z6755,Z2300,Z2300⟩,⟨Z3068,Z7360,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4413 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5530 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2475 u44 44),(R Z6863 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3249 127),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z87,Z3508,(R (R Z7810 u44 44) u108 108),Z87⟩,⟨Z922,(R Z4869 u102 102),Z922,Z922⟩,⟨Z1933,(R Z5813 u102 102),Z1933,Z1933⟩,⟨(R u49 Z2707 49),Z7056,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3716,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R u86 Z1128 86) u88 88),Z5067,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2113,(R (R Z6583 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u113 Z2940 113),(R Z7241 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,⟨(R (R Z1444 u76 76) u90 90),Z5285,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2345,(R Z6779 u88 88),Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R Z7403 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,(R Z4610 u102 102),Z695,Z695⟩,⟨Z1771,(R (R (R Z5556 u26 26) u90 90) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2525 113),(R Z6894 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7645 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z139,Z3555,(R (R Z7845 u44 44) u108 108),Z139⟩,⟨Z969,Z4898,Z969,Z969⟩,⟨Z2001,Z5869,Z2001,Z2001⟩,⟨Z2770,(R (R Z7123 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5114 u26 26) u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2153,Z6695,Z2153,Z2153⟩,⟨(R Z2989 u26 26),(R Z7274 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z517 15),Z4214,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1496 u95 95),(R (R Z5428 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2362,(R Z6805 u88 88),Z2362,Z2362⟩,⟨Z3195,(R (R Z7479 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z721,(R Z4738 u76 76),Z721,Z721⟩,⟨Z1800,(R (R Z5577 u26 26) u90 90),Z1800,Z1800⟩,⟨(R u49 Z2547 49),Z6931,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,(R (R Z7692 u44 44) u108 108),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3351,(R Z7714 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),(R Z4748 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,(R (R Z5582 u26 26) u90 90),Z1814,Z1814⟩,⟨(R u116 (R u113 Z2568 113) 116),(R (R Z6952 u88 88) u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z155,Z3572,Z155,Z155⟩,⟨Z975,(R (R (R Z4907 u26 26) u76 76) u90 90),Z975,Z975⟩,⟨Z2022,Z5963,Z2022,Z2022⟩,⟨(R Z2779 u22 22),Z7133,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u79 Z335 79),Z3814,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1201,(R Z5161 u102 102),Z1201,Z1201⟩,⟨Z2168,Z6718,Z2168,Z2168⟩,⟨Z3002,(R (R Z7285 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4315 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5470,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2367,(R (R Z6813 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3201,(R Z7499 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R (R (R Z7749 u44 44) u104 104) u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),Z4803,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1874,Z5764,Z1874,Z1874⟩,⟨(R u113 Z2633 113),Z6999,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3639,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u116 Z1012 116),(R (R (R Z4967 u26 26) u76 76) u90 90),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2041,Z6147,Z2041,Z2041⟩,⟨(R u127 Z2837 127),(R (R Z7166 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z377,Z3859,Z377,Z377⟩,⟨(R Z1283 u90 90),(R (R Z5225 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2212 u44 44),Z6740,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3036 63),Z7333,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4396 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R (R Z5518 u26 26) u90 90),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R Z2400 u102 102),(R (R Z6843 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3226,(R Z7530 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z7778 u104 104),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4829 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5795 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2691 116),(R (R Z7030 u44 44) u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3682,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1110 86),(R Z5018 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2089,Z6343,Z2089,Z2089⟩,⟨(R Z2885 u52 52),(R Z7211 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),Z5271,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2327,Z6762,Z2327,Z2327⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7372 u44 44) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z676,(R (R Z4420 u26 26) u90 90),Z676,Z676⟩,⟨Z1735,(R (R Z5545 u26 26) u90 90),Z1735,Z1735⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6869 u44 44) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3257 127),(R Z7562 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,(R (R (R Z7823 u44 44) u104 104) u108 108),(R u1 Z104 1)⟩,⟨Z948,(R Z4875 u102 102),Z948,Z948⟩,⟨Z1938,Z5828,Z1938,Z1938⟩,⟨(R u113 Z2733 113),Z7067,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3739,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1135,(R (R Z5102 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2128,Z6623,Z2128,Z2128⟩,⟨(R u113 Z2953 113),(R (R Z7252 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),Z4122,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨Z2351,(R (R Z6788 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R Z7410 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z707,Z4660,Z707,Z707⟩,⟨Z1782,(R (R Z5564 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2530 113),Z6909,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z7660 u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R (R Z7723 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4769,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1819,(R (R Z5586 u26 26) u90 90),Z1819,Z1819⟩,⟨(R u113 Z2572 113),Z6971,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z161,Z3579,Z161,Z161⟩,⟨Z982,(R Z4920 u76 76),Z982,Z982⟩,⟨(R Z2028 u104 104),Z6007,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2790,(R Z7145 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z344 79),Z3827,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5173,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2172,(R (R Z6726 u44 44) u108 108),Z2172,Z2172⟩,⟨Z3012,(R Z7300 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4370 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1535 86),(R Z5478 u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2377,Z6819,Z2377,Z2377⟩,⟨Z3210,(R Z7504 u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R (R Z7754 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R (R Z4813 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1891,Z5771,Z1891,Z1891⟩,⟨(R u116 Z2679 116),(R Z7009 u104 104),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z193 u76 76),Z3645,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1038,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1038,Z1038⟩,⟨Z2045,Z6203,Z2045,Z2045⟩,⟨(R u127 Z2847 127),Z7176,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,Z3864,Z390,Z390⟩,⟨Z1343,(R (R Z5229 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2235,Z6747,Z2235,Z2235⟩,⟨(R u127 Z3050 127),Z7341,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4404 u26 26) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6851 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7542 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R (R Z7787 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4861,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1926,(R Z5801 u102 102),Z1926,Z1926⟩,⟨(R u116 Z2695 116),(R Z7039 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z249,Z3690,Z249,Z249⟩,⟨(R u86 Z1120 86),(R Z5050 u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2096,(R (R Z6431 u44 44) u108 108),Z2096,Z2096⟩,⟨Z2912,(R Z7220 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3993 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5276,Z1402,Z1402⟩,⟨Z2331,Z6769,Z2331,Z2331⟩,⟨(R u116 Z3106 116),(R Z7379 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z688,Z4498,Z688,Z688⟩,⟨(R Z1759 u102 102),(R (R Z5549 u26 26) u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6877 u44 44) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7612 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,(R Z7829 u104 104),(R u65 Z117 65)⟩,⟨Z960,Z4885,Z960,Z960⟩,⟨Z1942,Z5847,Z1942,Z1942⟩,⟨(R u113 Z2744 113),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1154,(R (R Z5107 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2136,(R (R Z6655 u44 44) u108 108),Z2136,Z2136⟩,⟨Z2961,(R (R Z7260 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R Z507 u76 76),Z4164,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1478,(R (R Z5418 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2355,(R Z6795 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z7446 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,Z4694,Z712,Z712⟩,⟨Z1788,(R (R Z5569 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u113 Z2535 113),Z6920,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z7671 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,(R Z7734 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R Z4775 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5663 u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u113 Z2576 113),(R Z6975 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z166,Z3595,Z166,Z166⟩,⟨(R Z994 u52 52),(R Z4930 u76 76),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2033,Z6023,Z2033,Z2033⟩,⟨(R Z2800 u102 102),(R (R (R Z7153 u44 44) u104 104) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z356,Z3831,Z356,Z356⟩,⟨(R Z1257 u26 26),Z5183,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2182,Z6731,Z2182,Z2182⟩,⟨(R Z3016 u90 90),(R (R Z7313 u88 88) u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z579,(R (R Z4384 u26 26) u90 90),Z579,Z579⟩,⟨(R u96 Z1542 96),(R (R Z5509 u26 26) u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2386,Z6827,Z2386,Z2386⟩,⟨Z3216,(R (R Z7515 u88 88) u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R (R Z7761 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R (R Z4818 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1896,Z5779,Z1896,Z1896⟩,⟨(R u116 Z2683 116),Z7015,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2049,Z6227,Z2049,Z2049⟩,⟨Z2855,Z7186,Z2855,Z2855⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3874,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1369,(R (R Z5233 u26 26) u90 90),Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6752,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7355 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4409 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5527 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6858 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7548 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,(R Z7801 u104 104),(R u65 Z69 65)⟩,⟨(R u86 Z903 86),Z4865,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1930,(R Z5810 u102 102),Z1930,Z1930⟩,⟨(R u116 Z2699 116),(R (R Z7048 u44 44) u108 108),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z270 u22 22),Z3703,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z5059 u26 26) u90 90),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2109,Z6563,Z2109,Z2109⟩,⟨(R u49 Z2927 49),(R (R Z7233 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4014 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1425 96),(R Z5282 u102 102),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2342,Z6775,Z2342,Z2342⟩,⟨(R u116 Z3115 116),(R (R Z7388 u44 44) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z692,(R Z4596 u102 102),Z692,Z692⟩,⟨(R Z1763 u102 102),(R (R (R Z5553 u26 26) u90 90) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2514 49),Z6885,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z7625 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3550,(R (R Z7836 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z965,Z4894,Z965,Z965⟩,⟨Z1950,Z5859,Z1950,Z1950⟩,⟨Z2755,(R (R Z7102 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3763,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5111 u26 26) u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2144,(R (R Z6683 u44 44) u108 108),Z2144,Z2144⟩,⟨Z2977,Z7270,Z2977,Z2977⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4198 u26 26) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1483,(R (R Z5424 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2359,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2359,Z2359⟩,⟨Z3175,(R (R (R Z7469 u44 44) u104 104) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z717,(R Z4733 u76 76),Z717,Z717⟩,⟨Z1797,(R (R Z5574 u26 26) u90 90),Z1797,Z1797⟩,⟨(R u113 Z2540 113),(R Z6925 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,(R (R Z7681 u44 44) u108 108),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R (R Z7743 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4781,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u116 Z1860 116),(R Z5757 u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6993,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z177,Z3632,Z177,Z177⟩,⟨(R u116 Z1005 116),(R Z4962 u76 76),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2037,Z6095,Z2037,Z2037⟩,⟨(R u63 Z2815 63),Z7159,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z369,Z3848,Z369,Z369⟩,⟨Z1274,Z5218,Z1274,Z1274⟩,⟨(R Z2186 u108 108),Z6735,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3023 63),(R Z7319 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4389 u26 26) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u96 Z1644 96),(R (R Z5514 u26 26) u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2395 u102 102),(R (R Z6834 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3222,(R Z7525 u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,Z7768,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4822 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1913,Z5785,Z1913,Z1913⟩,⟨(R u116 Z2687 116),(R Z7021 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z227 65),Z3668,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1075,(R Z4988 u76 76),Z1075,Z1075⟩,⟨Z2053,Z6279,Z2053,Z2053⟩,⟨(R Z2880 u52 52),(R Z7203 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,Z5243,Z1376,Z1376⟩,⟨Z2301,Z6756,Z2301,Z2301⟩,⟨Z3071,Z7361,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4414 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R (R Z5531 u26 26) u90 90),Z1712,Z1712⟩,⟨(R Z2476 u44 44),(R (R (R Z6864 u44 44) u104 104) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7553 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z88,Z3509,Z7813,Z88⟩,⟨Z936,(R Z4871 u102 102),Z936,Z936⟩,⟨Z1934,(R Z5814 u102 102),Z1934,Z1934⟩,⟨(R u49 Z2719 49),Z7058,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z275,Z3719,Z275,Z275⟩,⟨Z1129,Z5069,Z1129,Z1129⟩,⟨Z2115,Z6587,Z2115,Z2115⟩,⟨(R u113 Z2943 113),(R (R Z7243 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z463,(R (R (R Z4065 u26 26) u76 76) u90 90),Z463,Z463⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,⟨Z2347,Z6780,Z2347,Z2347⟩,⟨(R u63 Z3127 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,Z4634,Z697,Z697⟩,⟨Z1772,(R (R (R Z5557 u26 26) u90 90) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2526 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R (R Z7848 u44 44) u108 108),Z141⟩,⟨Z970,Z4899,Z970,Z970⟩,⟨Z2002,Z5870,Z2002,Z2002⟩,⟨Z2774,Z7129,Z2774,Z2774⟩⟩,⟨⟨Z323,Z3773,Z323,Z323⟩,⟨(R Z1181 u95 95),Z5150,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2154,Z6713,Z2154,Z2154⟩,⟨(R Z2990 u26 26),(R Z7276 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4238,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1497 u95 95),(R (R Z5429 u26 26) u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2363,Z6807,Z2363,Z2363⟩,⟨Z3196,(R (R Z7481 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z722,(R Z4741 u76 76),Z722,Z722⟩,⟨Z1808,(R (R Z5578 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u49 Z2548 49),(R Z6939 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,Z7693,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R Z7716 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),(R Z4749 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,(R (R Z5583 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z158,Z3574,Z158,Z158⟩,⟨Z976,(R (R Z4912 u76 76) u102 102),Z976,Z976⟩,⟨(R Z2024 u104 104),Z5964,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2781,Z7135,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3816,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5162 u102 102),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2169,Z6719,Z2169,Z2169⟩,⟨Z3003,(R (R Z7286 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4316 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 Z1529 96),Z5471,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2368,Z6816,Z2368,Z2368⟩,⟨Z3203,(R Z7501 u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z7750 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z763 15),Z4805,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1875,Z5767,Z1875,Z1875⟩,⟨(R u113 Z2635 113),Z7000,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z190,Z3641,Z190,Z190⟩,⟨(R u116 Z1016 116),(R (R (R Z4969 u26 26) u76 76) u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2042,(R (R Z6151 u44 44) u108 108),Z2042,Z2042⟩,⟨(R u127 Z2840 127),Z7168,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z378,Z3860,Z378,Z378⟩,⟨(R Z1285 u90 90),(R (R (R Z5226 u26 26) u90 90) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2214 u44 44),(R Z6741 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),Z7335,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4398 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R (R Z5519 u26 26) u90 90),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨Z2401,Z6846,Z2401,Z2401⟩,⟨Z3227,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3488,(R Z7780 u104 104),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4834,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),(R Z5797 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2692 116),Z7032,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1111 86),(R (R Z5021 u76 76) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2090,(R Z6363 u88 88),Z2090,Z2090⟩,⟨(R u116 Z2886 116),(R Z7213 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),Z5273,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2328,(R Z6765 u88 88),Z2328,Z2328⟩,⟨(R (R Z3097 u44 44) u52 52),Z7375,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z677,Z4454,Z677,Z677⟩,⟨Z1736,(R (R Z5546 u26 26) u90 90),Z1736,Z1736⟩,⟨(R (R Z2502 u104 104) u108 108),Z6872,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z7563 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z113,Z3522,(R (R (R Z7825 u44 44) u104 104) u108 108),Z113⟩,⟨Z949,Z4876,Z949,Z949⟩,⟨Z1939,Z5835,Z1939,Z1939⟩,⟨(R u113 Z2738 113),(R Z7075 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3746,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1142,(R (R Z5103 u26 26) u90 90),Z1142,Z1142⟩,⟨Z2133,(R (R (R Z6633 u44 44) u104 104) u108 108),Z2133,Z2133⟩,⟨(R u113 Z2955 113),Z7253,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z492,(R (R Z4133 u26 26) u90 90),Z492,Z492⟩,⟨Z1470,Z5307,Z1470,Z1470⟩,⟨Z2352,Z6791,Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,Z4672,Z708,Z708⟩,⟨Z1783,(R (R Z5565 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u113 Z2531 113),(R Z6910 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R (R Z7725 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R (R Z4770 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨(R u113 Z2573 113),Z6972,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z162,Z3589,Z162,Z162⟩,⟨Z984,(R (R (R Z4923 u26 26) u76 76) u90 90),Z984,Z984⟩,⟨Z2029,(R (R Z6009 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u86 Z2792 86),(R (R Z7147 u44 44) u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1235,Z5174,Z1235,Z1235⟩,⟨Z2179,Z6727,Z2179,Z2179⟩,⟨(R Z3013 u90 90),(R Z7308 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4371 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1536,Z5484,Z1536,Z1536⟩,⟨Z2380,Z6821,Z2380,Z2380⟩,⟨Z3211,(R (R Z7505 u88 88) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7755,(R u65 Z34 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4814 u26 26) u90 90),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1892,Z5772,Z1892,Z1892⟩,⟨(R u116 Z2680 116),(R (R Z7011 u44 44) u108 108),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z194,Z3647,Z194,Z194⟩,⟨(R Z1046 u22 22),(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2046,Z6211,Z2046,Z2046⟩,⟨(R u127 Z2849 127),(R Z7181 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3866,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,(R (R Z5230 u26 26) u90 90),Z1364,Z1364⟩,⟨(R Z2236 u108 108),Z6749,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3051 127),Z7342,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4406 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5524 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6854,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3234 63),(R Z7544 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R (R Z7789 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z887 u22 22),Z4862,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1927,(R Z5803 u102 102),Z1927,Z1927⟩,⟨(R u116 Z2696 116),Z7042,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z256,Z3691,Z256,Z256⟩,⟨(R u86 Z1121 86),(R Z5051 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2104,Z6547,Z2104,Z2104⟩,⟨(R u49 Z2914 49),(R (R Z7222 u44 44) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3994 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z5277 u102 102),Z1403,Z1403⟩,⟨Z2338,Z6771,Z2338,Z2338⟩,⟨(R u116 Z3108 116),(R Z7381 u104 104),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z689,(R Z4554 u102 102),Z689,Z689⟩,⟨(R Z1760 u102 102),(R (R Z5550 u26 26) u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2509 49),Z6879,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R Z7832 u104 104),(R u65 Z118 65)⟩,⟨Z961,Z4886,Z961,Z961⟩,⟨Z1943,Z5849,Z1943,Z1943⟩,⟨(R u113 Z2745 113),(R Z7091 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3760,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1155,(R (R Z5108 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2141,Z6667,Z2141,Z2141⟩,⟨Z2965,(R Z7265 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4174,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1479,(R (R Z5419 u26 26) u90 90),Z1479,Z1479⟩,⟨Z2356,(R Z6796 u88 88),Z2356,Z2356⟩,⟨(R u127 Z3164 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,Z4696,Z714,Z714⟩,⟨Z1789,(R (R Z5570 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u113 Z2536 113),Z6921,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R (R Z7673 u44 44) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R (R Z7736 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4776,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1847 116),(R Z5753 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2577 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z167,Z3596,Z167,Z167⟩,⟨Z998,(R (R (R Z4952 u26 26) u76 76) u90 90),Z998,Z998⟩,⟨Z2034,Z6035,Z2034,Z2034⟩,⟨Z2806,(R Z7154 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z359,Z3832,Z359,Z359⟩,⟨(R Z1259 u26 26),Z5186,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2183 u108 108),Z6732,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3017 u90 90),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z586,(R (R (R Z4386 u26 26) u90 90) u102 102),Z586,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5511 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2387,Z6829,Z2387,Z2387⟩,⟨Z3217,(R (R (R Z7517 u44 44) u88 88) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R (R Z7762 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z4819 u26 26) u90 90),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1897,Z5780,Z1897,Z1897⟩,⟨(R u116 Z2684 116),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1053 86),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2050,(R Z6239 u88 88),Z2050,Z2050⟩,⟨Z2859,(R Z7195 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3875,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1370,(R (R Z5234 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2241,Z6753,Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z7356,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4410 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6861,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7550 u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,(R Z7802 u104 104),(R u65 Z70 65)⟩,⟨(R Z914 u90 90),Z4866,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1931,(R Z5811 u102 102),Z1931,Z1931⟩,⟨Z2700,Z7053,Z2700,Z2700⟩⟩,⟨⟨(R Z271 u22 22),Z3704,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R u86 Z1125 86) u88 88),Z5063,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2110,Z6571,Z2110,Z2110⟩,⟨(R u49 Z2929 49),Z7236,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,⟨(R u96 Z1427 96),(R Z5283 u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2343,Z6777,Z2343,Z2343⟩,⟨(R Z3120 u108 108),(R (R Z7390 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z693,(R Z4604 u102 102),Z693,Z693⟩,⟨Z1765,(R (R (R Z5554 u26 26) u90 90) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2518 49),Z6891,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R (R Z7638 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3551,Z7839,(R u65 Z129 65)⟩,⟨Z966,Z4895,Z966,Z966⟩,⟨Z1977,Z5863,Z1977,Z1977⟩,⟨Z2764,(R (R Z7113 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z317 15),Z3764,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5112 u26 26) u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2145,(R (R Z6684 u44 44) u108 108),Z2145,Z2145⟩,⟨Z2986,(R Z7272 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z512,(R (R Z4199 u26 26) u90 90),Z512,Z512⟩,⟨(R Z1494 u95 95),(R (R Z5425 u26 26) u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2360,(R Z6802 u88 88),Z2360,Z2360⟩,⟨Z3177,(R Z7470 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z718,(R Z4736 u76 76),Z718,Z718⟩,⟨Z1798,(R (R Z5575 u26 26) u90 90),Z1798,Z1798⟩,⟨Z2541,(R (R Z6927 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3323,Z7689,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7744,(R u65 Z25 65)⟩,⟨Z758,Z4782,Z758,Z758⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5758 u102 102),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6994 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z179,Z3633,Z179,Z179⟩,⟨(R u116 Z1006 116),(R Z4963 u76 76),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2038,Z6103,Z2038,Z2038⟩,⟨(R u63 Z2824 63),Z7162,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z372,Z3849,Z372,Z372⟩,⟨Z1277,Z5220,Z1277,Z1277⟩,⟨Z2187,Z6737,Z2187,Z2187⟩,⟨(R u63 Z3024 63),Z7320,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4391 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1645 96),(R (R Z5515 u26 26) u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2396 u102 102),Z6839,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3223,(R (R (R Z7526 u44 44) u88 88) u108 108),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R Z7769 u104 104),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4823 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1917,(R Z5789 u102 102),Z1917,Z1917⟩,⟨(R u116 Z2688 116),(R (R Z7022 u44 44) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3670,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1107 86),(R (R Z5012 u76 76) u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2083,Z6311,Z2083,Z2083⟩,⟨(R Z2882 u52 52),(R Z7205 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u1 Z423 1),Z3880,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1382,(R Z5268 u102 102),Z1382,Z1382⟩,⟨Z2318,(R Z6757 u104 104),Z2318,Z2318⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7363 u104 104),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4415 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1723,(R (R (R Z5542 u26 26) u90 90) u102 102),Z1723,Z1723⟩,⟨(R Z2477 u44 44),(R Z6865 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3251 127),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,Z7817,(R u1 Z91 1)⟩,⟨Z938,(R Z4872 u102 102),Z938,Z938⟩,⟨Z1935,(R Z5815 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2727 113),Z7060,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3722,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1130,Z5072,Z1130,Z1130⟩,⟨Z2116,Z6595,Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z7247,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z470,(R (R (R Z4066 u26 26) u76 76) u90 90),Z470,Z470⟩,⟨Z1452,Z5289,Z1452,Z1452⟩,⟨Z2348,Z6781,Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z702,Z4638,Z702,Z702⟩,⟨Z1773,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1773,Z1773⟩,⟨(R u113 Z2527 113),Z6899,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7650,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3559,Z7851,Z146⟩,⟨Z971,Z4900,Z971,Z971⟩,⟨Z2015,Z5872,Z2015,Z2015⟩,⟨(R Z2776 u22 22),(R Z7130 u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1188,Z5153,Z1188,Z1188⟩,⟨Z2155,Z6714,Z2155,Z2155⟩,⟨Z2992,(R Z7277 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z519 15),Z4250,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1499 u95 95),(R (R Z5430 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2364,Z6808,Z2364,Z2364⟩,⟨Z3197,(R Z7491 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z723,(R (R Z4742 u76 76) u102 102),Z723,Z723⟩,⟨Z1809,(R (R Z5579 u26 26) u90 90),Z1809,Z1809⟩,⟨(R u49 Z2549 49),(R Z6947 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7705 u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R Z7717 u104 104),(R u1 Z6 1)⟩,⟨(R u15 Z735 15),Z4751,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R (R Z5584 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6955 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z159,Z3575,Z159,Z159⟩,⟨Z978,(R Z4916 u76 76),Z978,Z978⟩,⟨(R Z2025 u104 104),Z5991,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2783 86),Z7136,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3817,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5163 u102 102),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2170,Z6721,Z2170,Z2170⟩,⟨Z3005,Z7288,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z555 79),Z4354,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1530 96),(R Z5473 u102 102),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2369,Z6817,Z2369,Z2369⟩,⟨Z3208,(R Z7502 u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,(R Z7752 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4809,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨(R u113 Z2636 113),(R Z7002 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3642,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1017 u88 88),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2043,Z6163,Z2043,Z2043⟩,⟨(R u127 Z2841 127),Z7169,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z379,Z3861,Z379,Z379⟩,⟨(R Z1286 u90 90),(R (R Z5227 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,(R (R Z6743 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3045 127),(R Z7336 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4399 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R Z5520 u26 26) u90 90),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6847,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3228,(R (R Z7539 u88 88) u104 104),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R Z7781 u104 104),(R u65 Z63 65)⟩,⟨Z864,(R Z4859 u102 102),Z864,Z864⟩,⟨Z1923,(R Z5798 u102 102),Z1923,Z1923⟩,⟨(R u116 Z2693 116),Z7036,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨(R u86 Z1112 86),(R Z5043 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2093,(R Z6387 u88 88),Z2093,Z2093⟩,⟨(R u116 Z2896 116),(R Z7214 u88 88),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),Z5274,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2329,Z6766,Z2329,Z2329⟩,⟨(R u116 Z3099 116),Z7376,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z679,(R Z4478 u102 102),Z679,Z679⟩,⟨Z1737,(R (R Z5547 u26 26) u90 90),Z1737,Z1737⟩,⟨(R Z2503 u108 108),(R (R Z6874 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7566 u88 88),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R (R (R Z7826 u44 44) u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z950,Z4879,Z950,Z950⟩,⟨Z1940,Z5839,Z1940,Z1940⟩,⟨(R u113 Z2739 113),(R Z7085 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3756,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1150,(R (R Z5105 u26 26) u90 90),Z1150,Z1150⟩,⟨Z2134,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2134,Z2134⟩,⟨(R u113 Z2956 113),Z7255,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,(R (R Z4134 u26 26) u90 90),Z503,Z503⟩,⟨Z1471,Z5308,Z1471,Z1471⟩,⟨Z2353,(R Z6793 u88 88),Z2353,Z2353⟩,⟨(R u127 Z3154 127),(R Z7437 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z709,Z4678,Z709,Z709⟩,⟨Z1785,(R (R Z5567 u26 26) u90 90),Z1785,Z1785⟩,⟨(R u113 Z2533 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7665,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R (R Z7726 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4772,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1825,Z5614,Z1825,Z1825⟩,⟨(R u113 Z2574 113),Z6973,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z164,Z3591,Z164,Z164⟩,⟨Z987,(R Z4927 u76 76),Z987,Z987⟩,⟨Z2031,(R (R Z6011 u44 44) u108 108),Z2031,Z2031⟩,⟨(R u86 Z2794 86),Z7150,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z349,Z3829,Z349,Z349⟩,⟨Z1247,Z5177,Z1247,Z1247⟩,⟨Z2180,Z6729,Z2180,Z2180⟩,⟨(R Z3014 u90 90),(R Z7309 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z567,(R (R Z4374 u26 26) u90 90),Z567,Z567⟩,⟨(R u96 (R u86 Z1540 86) 96),Z5495,(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,⟨Z2381,(R Z6822 u104 104),Z2381,Z2381⟩,⟨Z3214,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z7758,Z35⟩,⟨(R u79 Z788 79),(R (R Z4816 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1893,Z5773,Z1893,Z1893⟩,⟨(R u116 Z2681 116),Z7012,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2047,(R (R Z6215 u44 44) u108 108),Z2047,Z2047⟩,⟨(R u127 Z2850 127),(R (R Z7183 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3868,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R (R Z5231 u26 26) u90 90),Z1366,Z1366⟩,⟨(R Z2237 u108 108),(R Z6750 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3056 127),(R Z7346 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4407 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5525 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6855,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R Z7545 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z67 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4863,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1928,(R Z5807 u102 102),Z1928,Z1928⟩,⟨(R u116 Z2697 116),Z7043,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z258,Z3697,Z258,Z258⟩,⟨(R u86 Z1122 86),(R Z5053 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2107,(R (R Z6551 u44 44) u108 108),Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z7227,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3995 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5278 u102 102),Z1404,Z1404⟩,⟨Z2339,(R Z6772 u104 104),Z2339,Z2339⟩,⟨Z3110,(R Z7382 u104 104),Z3110,Z3110⟩⟩,⟨⟨Z690,Z4570,Z690,Z690⟩,⟨(R Z1761 u102 102),(R (R (R Z5551 u26 26) u90 90) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2510 49),Z6883,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z7614 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R (R Z7833 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z963,Z4888,Z963,Z963⟩,⟨Z1944,Z5853,Z1944,Z1944⟩,⟨Z2750,(R Z7093 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3761,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1167,(R (R Z5109 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2142,(R (R Z6675 u44 44) u108 108),Z2142,Z2142⟩,⟨Z2966,(R (R Z7267 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4176,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1480,(R (R Z5421 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2357,(R Z6798 u88 88),Z2357,Z2357⟩,⟨(R u127 Z3165 127),(R Z7454 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z4710,Z715,Z715⟩,⟨Z1791,(R (R Z5571 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u113 Z2537 113),Z6922,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7678 u44 44) u108 108),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z7740,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4777,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1848,(R Z5754 u102 102),Z1848,Z1848⟩,⟨(R u49 Z2610 49),Z6980,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z173,Z3613,Z173,Z173⟩,⟨(R u116 Z1000 116),(R Z4953 u76 76),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2035,(R (R Z6083 u44 44) u108 108),Z2035,Z2035⟩,⟨(R u63 Z2811 63),(R Z7156 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z365,Z3842,Z365,Z365⟩,⟨(R Z1260 u26 26),Z5189,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2184 u108 108),Z6733,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3018,(R Z7316 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4387 u26 26) u90 90) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5512 u26 26) u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2390,Z6831,Z2390,Z2390⟩,⟨Z3220,(R Z7523 u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7764,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4820 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,Z5783,Z1911,Z1911⟩,⟨(R u116 Z2685 116),(R Z7018 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2051,Z6247,Z2051,Z2051⟩,⟨Z2863,(R (R Z7197 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨Z1371,Z5237,Z1371,Z1371⟩,⟨Z2295,Z6754,Z2295,Z2295⟩,⟨(R u127 Z3063 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4411 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5529 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,Z6862,Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R (R Z7808 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z917,(R Z4868 u102 102),Z917,Z917⟩,⟨Z1932,(R Z5812 u102 102),Z1932,Z1932⟩,⟨(R u49 Z2706 49),(R Z7054 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3706,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5064 u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2112,Z6579,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z7238,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z4034,Z459,Z459⟩,⟨(R u96 Z1438 96),(R Z5284 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2344,Z6778,Z2344,Z2344⟩,⟨Z3124,(R Z7401 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z694,(R Z4606 u102 102),Z694,Z694⟩,⟨Z1770,(R (R (R Z5555 u26 26) u90 90) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6893,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),Z7644,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3553,(R (R Z7844 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z967,Z4897,Z967,Z967⟩,⟨Z1978,Z5864,Z1978,Z1978⟩,⟨Z2767,(R Z7121 u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z318 15),Z3765,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5113 u26 26) u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2146,(R (R Z6687 u44 44) u108 108),Z2146,Z2146⟩,⟨(R Z2987 u26 26),(R (R (R Z7273 u44 44) u104 104) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z513 15),Z4206,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1495 u95 95),(R (R Z5427 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2361,(R Z6804 u88 88),Z2361,Z2361⟩,⟨Z3194,(R Z7472 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z720,(R (R (R Z4737 u26 26) u76 76) u90 90),Z720,Z720⟩,⟨Z1799,(R (R Z5576 u26 26) u90 90),Z1799,Z1799⟩,⟨(R u49 Z2546 49),Z6930,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z7690 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,Z7746,(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4783,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z5760 u102 102),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z6996 u44 44) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z186,Z3635,Z186,Z186⟩,⟨Z1010,(R Z4964 u76 76),Z1010,Z1010⟩,⟨Z2039,(R Z6115 u88 88),Z2039,Z2039⟩,⟨(R u63 Z2826 63),(R (R Z7163 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z375,Z3854,Z375,Z375⟩,⟨Z1280,(R (R Z5222 u26 26) u90 90),Z1280,Z1280⟩,⟨(R Z2188 u108 108),Z6738,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3025 63),Z7324,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4392 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5516 u26 26) u90 90),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R Z2398 u102 102),Z6840,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3224,(R Z7527 u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R (R Z7771 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4824 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5792 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2689 116),(R (R Z7027 u44 44) u108 108),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3672,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1108 86),(R Z5014 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2086,(R (R Z6331 u44 44) u108 108),Z2086,Z2086⟩,⟨Z2883,(R (R Z7208 u88 88) u104 104),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z424 1),Z3881,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1388 u95 95),Z5269,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2319,(R (R Z6759 u44 44) u108 108),Z2319,Z2319⟩,⟨(R Z3094 u44 44),(R (R Z7365 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z669,(R (R Z4416 u26 26) u90 90),Z669,Z669⟩,⟨Z1733,(R (R Z5543 u26 26) u90 90),Z1733,Z1733⟩,⟨Z2478,(R Z6867 u104 104),Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3517,(R (R (R Z7818 u44 44) u104 104) u108 108),(R u1 Z92 1)⟩,⟨Z940,(R Z4873 u102 102),Z940,Z940⟩,⟨Z1936,Z5819,Z1936,Z1936⟩,⟨(R u113 Z2731 113),Z7062,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3733,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1132,(R (R Z5088 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2119,(R (R Z6611 u44 44) u108 108),Z2119,Z2119⟩,⟨(R u113 Z2947 113),Z7249,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z472,(R (R (R Z4067 u26 26) u76 76) u90 90),Z472,Z472⟩,⟨Z1453,Z5293,Z1453,Z1453⟩,⟨Z2349,Z6785,Z2349,Z2349⟩,⟨(R u63 Z3140 63),(R Z7407 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4656,Z703,Z703⟩,⟨Z1774,(R (R Z5562 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u113 Z2528 113),Z6905,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R Z7653 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z147,Z3560,Z147,Z147⟩,⟨Z972,Z4901,Z972,Z972⟩,⟨Z2016,Z5957,Z2016,Z2016⟩,⟨(R Z2777 u22 22),Z7131,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3810,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1189,(R Z5158 u102 102),Z1189,Z1189⟩,⟨Z2156,Z6715,Z2156,Z2156⟩,⟨Z2994,(R (R Z7278 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4313 u26 26) u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1500,Z5433,Z1500,Z1500⟩,⟨Z2365,Z6810,Z2365,Z2365⟩,⟨Z3198,(R (R Z7494 u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z727 15),(R Z4744 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,(R (R Z5580 u26 26) u90 90),Z1812,Z1812⟩,⟨(R u49 Z2550 49),(R Z6949 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3342,Z7708,Z3342,Z3342⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34798 ok34798)
