import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s33501 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 1098993765584617484) (lf 90117)) (node (lf 15100813469) (lf 963849490866536464) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 1080987063388209192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820872) (lf 1004418176765280294) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 109960357789828) (lf 3277139) (lf 1098969576328626214) (lf 109960357789828)) (node (lf 1089973376620331187) (lf 1135006070465789976) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1089990970752647314) (lf 9298122882434240004148) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679251) (lf 107759387836479) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3408255) (lf 7748515317645549535288) (lf 14161436819)) (node (lf 105565532897460) (lf 1008892084880736284) (lf 105565532897460) (lf 105565532897460)) (node (lf 14564376776) (lf 8855401031261475225664) (lf 14564376776) (lf 14564376776)) (node (lf 8389615723) (lf 7969660047360073564168) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 8855139796094808195088) (lf 972885277557784644) (lf 14698127515)) (node (lf 125357547602052) (lf 1080959575597105192) (lf 125357547602052) (lf 125357547602052)) (node (lf 106390194929471084095537184) (lf 860288693024784392) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 81369229328396) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3162419) (lf 8560090972305744085012) (lf 1204363)) (node (lf 127005338427527) (lf 810733698323546136) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315529741) (lf 8265042160611307880494) (lf 7315529741) (lf 7315529741)) (node (lf 7449960523) (lf 134155384815658) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 1098969576329019430) (lf 9887580933094851559428)) (node (lf 12416622771) (lf 900825483422728216) (lf 12416622771) (lf 12416622771)) (node (lf 64327403610133) (lf 9298023804341949300790) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1004423676739420234) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371656237060) (lf 131948911812632) (lf 7969939296925250109496) (lf 83418980840616371656237060)) (node (lf 35738222026805) (lf 8855247889082935050268) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003407855771) (lf 1008916274136907848) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 801715507710803976) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280084) (lf 6715398548333900709904) (lf 9003002007648207601732) (lf 85837127663781805736280084)) (node (lf 44535120453701) (lf 864791188308672552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 14965620748) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 134148203560972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3244349) (lf 8117450179329202356244) (lf 1006706695)) (node (lf 1433647) (lf 105557411561496) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 981880384332185646) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584210991) (lf 891817741928415288) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 3244397) (lf 115454224498730) (lf 11745222791)) (node (lf 101717107957927) (lf 1008919572671741976) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 9298023806540972556346) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 122609640243282) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 138546786926627) (lf 1044942872669356092) (lf 5838921751)) (node (lf 516151) (lf 7896071240443822080028) (lf 516151) (lf 516151)) (node (lf 6510321749) (lf 113257751412814) (lf 6510321749) (lf 6510321749)) (node (lf 140754468946164) (lf 882780299124572168) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 221199) (lf 8264952072126085890064) (lf 972888577434910794) (lf 221199)) (node (lf 57730333810761) (lf 927847081589604392) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 122610311200780) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 5369200652) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293831) (lf 3162439) (lf 8117540251321749930004) (lf 22541129293831)) (node (lf 1581201) (lf 963865983540641816) (lf 1581201) (lf 1581201)) (node (lf 6510223377) (lf 8855301945472603127860) (lf 6510223377) (lf 6510223377)) (node (lf 1974385) (lf 122610042732604) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3424633) (lf 882803390747803698) (lf 1204243)) (node (lf 66524816023607) (lf 1080987063388209176) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 8265042170506912530496) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781943) (lf 747672307484426248) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 927820693310210064) (lf 120953527566396) (lf 84626873552489231146975240)) (node (lf 1153027620231119008) (lf 1134992876326518812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1135030266232520860) (lf 131949449314388) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 1044909887320621064) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 8043645186436697161744) (lf 134148204101712) (lf 1826967)) (node (lf 972888033719779464) (lf 1008919572671741992) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 1004421474092253204) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 108857020432396) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155655) (lf 3424553) (lf 1098997064119549964) (lf 155655)) (node (lf 319523) (lf 79172890951696) (lf 319523) (lf 319523)) (node (lf 5436432397) (lf 1135039055815114792) (lf 5436432397) (lf 5436432397)) (node (lf 132506789388489) (lf 105014501408806) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1812045835) (lf 3424597) (lf 882796793678037030) (lf 1812045835)) (node (lf 1482805) (lf 100061195714584) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 1008905280631341108) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255332403) (lf 1098986074036666436) (lf 8255332403) (lf 8255332403))) (node (node (lf 46731190509587) (lf 1080943082922598416) (lf 882806689282687032) (lf 46731190509587)) (node (lf 1531963) (lf 6641611578635998052380) (lf 1531963) (lf 1531963)) (node (lf 67626206978131) (lf 981890279936835648) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599027) (lf 747672310303211528) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 837748699420753936) (lf 1098986069003206724) (lf 14698111115)) (node (lf 118211393167559) (lf 837768490630152232) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890961569) (lf 1004410478170505224) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969249) (lf 1098959680723648524) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 7969822183543728963604) (lf 1409359877)) (node (lf 126456052375686) (lf 900805692213133336) (lf 126456052375686) (lf 126456052375686)) (node (lf 7315628045) (lf 927837186387722286) (lf 7315628045) (lf 7315628045)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3514795) (lf 5369200682) (lf 3154255887)) (node (lf 16443154611) (lf 981890277923356696) (lf 16443154611) (lf 16443154611)) (node (lf 64327135043605) (lf 9298059833138968330294) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 1098989372571549770) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 85771907383428) (lf 85766403588124) (lf 9002983986652628320312) (lf 85771907383428)) (node (lf 68723570860085) (lf 7084369465202851627036) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956382669815962) (lf 8265105225299742343240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 7969822176946659196936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 7895990169053459496976) (lf 972886377069412422) (lf 121506572230805)) (node (lf 48933703852103) (lf 1080963973643681832) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 14965768204) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1098976173398310924) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 909808493958610964) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 117653515862040) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223439) (lf 9298239972726016966702) (lf 6510223439) (lf 6510223439)) (node (lf 7449731119) (lf 945860937456959544) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3408241) (lf 134148204101674) (lf 1187857)) (node (lf 135801968418983) (lf 117653516222488) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191327264458147414166) (lf 1008908577555513402) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754100) (lf 118760074477656) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14429642887) (lf 105558753935395) (lf 1044943972181000252) (lf 14429642887)) (node (lf 1564855) (lf 864776898415689756) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 9298167932724164952142) (lf 6510321693) (lf 6510321693)) (node (lf 140754468896988) (lf 8560172030501967134728) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 86441664369572614215221262) (lf 7084369458605781860368) (lf 1098989367538319434) (lf 86441664369572614215221262)) (node (lf 99135754527527676485877768) (lf 1008911876090232872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007269) (lf 14966161420) (lf 2007269) (lf 2007269)) (node (lf 3375377) (lf 127550328635404) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666164741) (lf 3342663) (lf 9003001981259928535060) (lf 22541666164741)) (node (lf 1466419) (lf 95665565057048) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 900818889574252596) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 891820491177246788) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 3539321) (lf 972875383295377458) (lf 5570207763)) (node (lf 35737953542185) (lf 1135039055815114776) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769429) (lf 927847081992372288) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 891787497707765768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210760) (lf 1008885487810838544) (lf 891820483728162884) (lf 84628054252200188107210760)) (node (lf 1614019) (lf 9298239962830412316700) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 1008923972329013334) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 9002956938666584981512) (lf 2056415) (lf 2056415))) (node (node (lf 2214830105) (lf 9298023783451228373008) (lf 990907373990936658) (lf 2214830105)) (node (lf 1044953874296242312) (lf 117653516222504) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076870068535266164902) (lf 105014500868134) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522841) (lf 990902974870536204) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 134148204101644) (lf 77978150488493595035746308)) (node (lf 1876149) (lf 8855446040869469945872) (lf 1876149) (lf 1876149)) (node (lf 7315628107) (lf 9297969756748374245422) (lf 7315628107) (lf 7315628107)) (node (lf 128108541542600) (lf 105015306240042) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5033517067) (lf 3424599) (lf 1044926379995037734) (lf 5033517067)) (node (lf 33538661834773) (lf 1135007169977434136) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 7084387493895012302902) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 1004421477447696454) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074117) (lf 13086556184) (lf 8560181064089500958776) (lf 46730922074117)) (node (lf 32439015923739) (lf 783712105122873372) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 9298167925027583557696) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 891787497708011528) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537051025421) (lf 79170474672144) (lf 945863681135755332) (lf 33537051025421)) (node (lf 118210990497927) (lf 98961684070440) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564941984) (lf 1004421473286946824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 909818389160312844) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 81369229656084) (lf 4630683653)) (node (lf 57727112241161) (lf 1008892084880637976) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 963865983540953134) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930661) (lf 945860937054306354) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723143) (lf 3228003) (lf 945863679390810154) (lf 5301723143)) (node (lf 134702591025301) (lf 1135012667535654936) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1008906380142968886) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 122610042732624) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966516703364) (lf 105557613084712) (lf 9003056044246666379320) (lf 98966516703364)) (node (lf 68723839311901) (lf 7379535384781250838556) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057755) (lf 8855446071655795523656) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 74772159889416) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084564) (lf 9297942718657935556624) (lf 972886378411655238) (lf 990879889489084564)) (node (lf 48933166964745) (lf 900822184887795752) (lf 48933166964745) (lf 48933166964745)) (node (lf 1089999768121016514) (lf 122608834625548) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3482023) (lf 101160438923276) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 990873288056635412) (lf 11208351879)) (node (lf 11745419407) (lf 8053391384) (lf 11745419407) (lf 11745419407)) (node (lf 62127843434569) (lf 7379535397975390371892) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 105015709368376) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907356971112272592904) (lf 3506545) (lf 972875381952970802) (lf 82209907356971112272592904)) (node (lf 9076653869361651826838) (lf 8053751832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 9298140900131284402234) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 1099000919121363032) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 702640708586242064) (lf 127550328799292) (lf 48929945346069)) (node (lf 70922862567481) (lf 900805695434719260) (lf 70922862567481) (lf 70922862567481)) (node (lf 68725718556701) (lf 1008923970718318676) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 7969885227341442498568) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 7379535378184181071888) (lf 990910671452045392) (lf 1564833)) (node (lf 128107668906183) (lf 109956800512040) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274567) (lf 860285395295158292) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 909834881834975244) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3490125) (lf 7231952430489609371686) (lf 40134926082057)) (node (lf 92487031301390908245950482) (lf 900818886352863256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 63227757748243) (lf 9298086853637220974644) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577312605488510992464) (lf 1004413780731969604) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 3391869) (lf 101160438956088) (lf 10134659219)) (node (lf 66524279119913) (lf 819740897712603164) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865689) (lf 927847084408291392) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 1044909887320064008) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 702640709391581200) (lf 891820485607211076) (lf 3959660571)) (node (lf 1613893) (lf 837765192095219752) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 9298240000213807661152) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 990866692060708872) (lf 2023615) (lf 2023615))) (node (node (lf 2214797329) (lf 8855337954478412857360) (lf 990910672525819992) (lf 2214797329)) (node (lf 129207314800843) (lf 8053751848) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500754985) (lf 1004403883113906214) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 115454224498700) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 7748380189865518874644) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 9298239956233342550032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529797) (lf 7084387489496965791790) (lf 7315529797) (lf 7315529797)) (node (lf 7449976939) (lf 122608700391466) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140957195) (lf 3473755) (lf 9002956955159259398182) (lf 1140957195)) (node (lf 64325524332597) (lf 1008908577555300376) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672078421) (lf 864791189650931766) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315731) (lf 1099000917913403462) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980732527781374738436) (lf 100060054863896) (lf 990893079265935416) (lf 83418980732527781374738436)) (node (lf 104466155454618) (lf 7379508363183486566428) (lf 104466155454618) (lf 104466155454618)) (node (lf 138003542139083) (lf 927851480038883400) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 801715504489578504) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 1080943082922639376) (lf 972885278900027460) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 1080962874132037672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942181) (lf 1099000913752653832) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 97859890659340) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1220741) (lf 3391803) (lf 7453367392674450538516) (lf 1220741)) (node (lf 1333122668064743432) (lf 95660598951960) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 131405532717255) (lf 1135002771931168814) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 1098983324385181746) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3178857) (lf 107759387836458) (lf 11745239183)) (node (lf 31339772796967) (lf 1080973869248479256) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 864793388674187322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582258228) (lf 14966161488) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3691192343) (lf 131948912074792) (lf 107757508788284) (lf 3691192343)) (node (lf 11658900734477227950108) (lf 9297996768450533867548) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 51133398294557) (lf 9298239987019668127816) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792886373586534460) (lf 74774038937608) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 7600869285471334072336) (lf 972888576092667978) (lf 270363)) (node (lf 44535120437257) (lf 1080966172666970152) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 14965932044) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 101162317971468) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 7969939277134040809492) (lf 13356032135)) (node (lf 1433745) (lf 864786790262095896) (lf 1433745) (lf 1433745)) (node (lf 6510223433) (lf 7600923348458071916596) (lf 6510223433) (lf 6510223433)) (node (lf 16040911055) (lf 122608700391484) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512712200) (lf 3309941) (lf 882803388868755506) (lf 10035389081661512712200)) (node (lf 31339772813337) (lf 117655797940248) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603545) (lf 1135009369001230394) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 127556167499880) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 819734300642705424) (lf 1098993765584617532) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 963856087936303132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103053766813) (lf 1080983764853276756) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 909801896888844296) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 7379562399781945344016) (lf 120953527566416) (lf 1564827)) (node (lf 119310502109321) (lf 1135017065582231592) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 122605479100436) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 990899676335603724) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110510650499207) (lf 3490127) (lf 9002839861568947552294) (lf 110510650499207)) (node (lf 133602945179827) (lf 981883680853491736) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605092909203) (lf 98964100251700) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194345) (lf 1004418178778546244) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 3506557) (lf 1098979471933276216) (lf 12013723795)) (node (lf 66524816023577) (lf 927827290380107804) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426767385) (lf 1080969471202066496) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643491687329514818043960) (lf 666607515668217864) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 7379400270195359711248) (lf 8117477227315245695044) (lf 6107389979)) (node (lf 125357748953282) (lf 95663149137960) (lf 125357748953282) (lf 125357748953282)) (node (lf 1843297) (lf 860268901815189512) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 828743699054886924) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 8265069165716397735952) (lf 1098997064119713880) (lf 6509830161)) (node (lf 1053962173398212802) (lf 1135024762163740712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642313) (lf 1004410480183771174) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 7248412684) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 990910671452045324) (lf 155653)) (node (lf 12953329809) (lf 981863889644453904) (lf 12953329809) (lf 12953329809)) (node (lf 5436432453) (lf 123153356161064) (lf 5436432453) (lf 5436432453)) (node (lf 108807456308923179341512744) (lf 1004421475300212774) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 109960827576454) (lf 3293523) (lf 7453367402570055188518) (lf 109960827576454)) (node (lf 1089971177462849682) (lf 837769590141796376) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8929206034056095482002) (lf 8855419039062914973748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 107764958199876) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7969876246530466807864) (lf 7748434236364146507923)) (node (lf 12416630964) (lf 1080949679992406044) (lf 12416630964) (lf 12416630964)) (node (lf 123159866687688) (lf 963875881427320896) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615707) (lf 8559955857719852957704) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 783705503087001616) (lf 990899676335702084) (lf 12550627475)) (node (lf 1630279) (lf 95665565057064) (lf 1630279) (lf 1630279)) (node (lf 106390194929471084095471648) (lf 74773166522376) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 945837291111350284) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 873778601320824964) (lf 3195187) (lf 7231952420594004721684) (lf 873778601320824964)) (node (lf 100067236438150) (lf 819740897712504856) (lf 100067236438150) (lf 100067236438150)) (node (lf 7315628101) (lf 8855337970971087274030) (lf 7315628101) (lf 7315628101)) (node (lf 7449960491) (lf 860288695843356722) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 3440993) (lf 97861903990826) (lf 1171471)) (node (lf 101716973740181) (lf 927847081589604376) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045637) (lf 8265042165009354391606) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867123) (lf 1044946177043005514) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516339626131) (lf 131948912074776) (lf 9002956965054864048184) (lf 99516339626131)) (node (lf 35738222026781) (lf 810733702887145500) (lf 35738222026781) (lf 35738222026781)) (node (lf 8191345281055680184474) (lf 1080973869248577608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019261) (lf 828737102253850632) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127663781805736280076) (lf 7379481334988652527632) (lf 1044942872938086468) (lf 85837127663781805736280076)) (node (lf 48933166964805) (lf 900819985864507432) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 122607492284428) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 882803388063301644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 8560172037099036901396) (lf 2617319431)) (node (lf 25841409253391) (lf 109955994943512) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998018190) (lf 8855446057362144362542) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449960527) (lf 1004411580903374904) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 3211631) (lf 7248412714) (lf 13892706439)) (node (lf 101717107957911) (lf 1080977167783411736) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 8855337977568157040698) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 1098993770618060882) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159251) (lf 138546787147816) (lf 107759387836476) (lf 12282159251)) (node (lf 516143) (lf 8043645193033766928412) (lf 516143) (lf 516143)) (node (lf 68725987057749) (lf 1135020364117213262) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 7748515291257270468616) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 516123) (lf 8855247882485865283600) (lf 9002983996548232970314) (lf 516123)) (node (lf 48933703852041) (lf 105558753935400) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 127558314950668) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 115454224334860) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666164743) (lf 3211591) (lf 972858890620960788) (lf 22541666164743)) (node (lf 1974465) (lf 981880382318559256) (lf 1974465) (lf 1974465)) (node (lf 7583965201) (lf 864790092555223092) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946281) (lf 14966161468) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 3449251) (lf 8560181060790966075442) (lf 1543675923)) (node (lf 31339772715033) (lf 123153356161048) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106505241) (lf 8855337980866691924032) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577650871) (lf 828737101985054728) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054144109948558278664) (lf 79170474541072) (lf 127550597431356) (lf 84628054144109948558278664)) (node (lf 565315) (lf 8855446047466539712540) (lf 565315) (lf 565315)) (node (lf 1135030266232520860) (lf 1135039055815114836) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 74774039101448) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 8265006115321614434320) (lf 8117540285406610391122) (lf 1564815)) (node (lf 1044945627757707400) (lf 1080977167783411752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781959) (lf 122605479493652) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 1044943972181000204) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 1044956066809085964) (lf 155659)) (node (lf 352291) (lf 1134986279256752144) (lf 352291) (lf 352291)) (node (lf 6241738821) (lf 138546787581992) (lf 6241738821) (lf 6241738821)) (node (lf 1080992019110461640) (lf 122606687453222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885787659) (lf 3539285) (lf 9002893904764476096550) (lf 2885787659)) (node (lf 33538930286643) (lf 1008906378532012056) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972369429) (lf 1080962874669400116) (lf 48933972369429) (lf 48933972369429)) (node (lf 7718199347) (lf 1099000917779185732) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944596496389) (lf 1080943082922860560) (lf 9002893914660080746552) (lf 15944596496389)) (node (lf 33539064487979) (lf 6862972507520915324956) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626072694811) (lf 9298140903429819285568) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599019) (lf 747672312182259720) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 864770297587630096) (lf 7969939303522319876164) (lf 14698373275)) (node (lf 127007486189767) (lf 864790088797028392) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564942040) (lf 891817738707189768) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8657969217) (lf 828753594659684364) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 8117396136133673811988) (lf 4630585349)) (node (lf 1035927981531652230) (lf 927827290380009496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124504285802479684) (lf 8265069182209072152622) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 137454927306954) (lf 891817741525762098) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 5301739535) (lf 3539297) (lf 891820483057057834) (lf 5301739535)) (node (lf 134702322573461) (lf 1008911876090232856) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1080963973643927606) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867093) (lf 1099000918181838922) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 98966516703378) (lf 810733699330375708) (lf 990893080339775544) (lf 98966516703378)) (node (lf 68723570860061) (lf 8264961085922410414108) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 8855401035659521736776) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 828737105475076104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 8264925050528321617936) (lf 1044943972181082182) (lf 121506840682645)) (node (lf 57729796874311) (lf 100063611633704) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 107764957872140) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 101159096745996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 909808495837659156) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 119852807553048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583965263) (lf 1135002771931463726) (lf 7583965263) (lf 7583965263)) (node (lf 110620845065368920025317422) (lf 972882535221231672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9346855575561) (lf 3441009) (lf 828760193340211250) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 119852807913496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1080966172667183162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706416615604) (lf 122610042896472) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14429905047) (lf 107215269593152) (lf 111057922768956) (lf 14429905047)) (node (lf 1564847) (lf 9298023790048298139676) (lf 1564847) (lf 1564847)) (node (lf 68725987057693) (lf 1080977168320561230) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 882780301003620360) (lf 1056891) (lf 1056891))) (node (node (lf 1319067) (lf 8264961079325340647440) (lf 972892974139195472) (lf 1319067)) (node (lf 119310502125765) (lf 1080969471201902632) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876165) (lf 134153237331980) (lf 1876165) (lf 1876165)) (node (lf 3408145) (lf 7248248844) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 9003056024455457079316) (lf 22541666230281)) (node (lf 32439284441139) (lf 1135002771930857496) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192721) (lf 9298059832039456702516) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084153425) (lf 1004411581708681284) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3422740499) (lf 3187075) (lf 9002983983354093436978) (lf 3422740499)) (node (lf 35737953542169) (lf 138546787581976) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 8043708263219759530048) (lf 53332287332377) (lf 53332287332377)) (node (lf 66528306077753) (lf 74772159496200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107194376) (lf 1080943082922508304) (lf 7969885260326791331908) (lf 84628054252200188107194376)) (node (lf 1630403) (lf 1134992876326813724) (lf 1630403) (lf 1630403)) (node (lf 778331) (lf 1080981566367072342) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 8560262102494514708488) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 7600959357463881646096) (lf 9003002015344788996178) (lf 2214830097)) (node (lf 1663051) (lf 119852807913512) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 860285396503117862) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 1044946171204288524) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 6567788569145960087572) (lf 1106053)) (node (lf 15302295684) (lf 1008885489422041104) (lf 15302295684) (lf 15302295684)) (node (lf 6241738765) (lf 6863008546213539004462) (lf 6241738765) (lf 6241738765)) (node (lf 131957033582792) (lf 105015708942378) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624270987) (lf 3490135) (lf 91266713518118) (lf 13624270987)) (node (lf 64325524299827) (lf 864793387331960856) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 8264979114614571089974) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 1044943978019749958) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 95660598911000) (lf 909828285167910968) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 9297942725255005323292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357895706) (lf 1080969471739166784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 74772159741960) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537319477269) (lf 963849490866176016) (lf 9002956971651933814852) (lf 33537319477269)) (node (lf 118211393151111) (lf 963869282075574312) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153045214564909216) (lf 1044940126038065160) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249050817) (lf 91264834125836) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 972858889278554132) (lf 10000343173)) (node (lf 57728185999369) (lf 1080949679992307736) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523106831) (lf 1008901980485746734) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 972882534818578482) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301985295) (lf 3260771) (lf 972885277557686314) (lf 5301985295)) (node (lf 16443154581) (lf 109956800512024) (lf 16443154581) (lf 16443154581)) (node (lf 48934106587207) (lf 1080963974181027894) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329169461) (lf 122610311200848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 107215269134376) (lf 1098979471933669432) (lf 1237015)) (node (lf 68723570810909) (lf 837755298235498524) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555816989) (lf 1008916275747618888) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 972852292208787464) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120957017759898) (lf 6715425569931664982032) (lf 1044943972449714246) (lf 120957017759898)) (node (lf 57729259986953) (lf 927843783054671912) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 5369225228) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 972878680487821324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 1044916484390387732) (lf 13355835527)) (node (lf 16040452263) (lf 138546786926616) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 837768492375031860) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 1098983324787834936) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389073414974177288) (lf 3539313) (lf 1044932977064640562) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 138546787287064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1008908579166224442) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 1044956072647655516) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301641) (lf 79167521751056) (lf 7248412732) (lf 31337759301641)) (node (lf 11806208975238779568160) (lf 9298059818845317169180) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389369885) (lf 1080981565829988436) (lf 8389369885) (lf 8389369885)) (node (lf 1007727) (lf 8560181037701221892104) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 837748701165731856) (lf 1044953867785797712) (lf 1826977)) (node (lf 119310502125705) (lf 1008916274136809512) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 1004400583371014164) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 107757508788236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760533807327459983364) (lf 3359055) (lf 828753596270444582) (lf 79791760533807327459983364)) (node (lf 92487031319405306755432466) (lf 927840484519739416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 963869282075836468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242064) (lf 107758515519556) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10403094675) (lf 3416479) (lf 990893079265771576) (lf 10403094675)) (node (lf 66524279119897) (lf 837755296490520604) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769417) (lf 9298086860234290741312) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950943320) (lf 74774038544392) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 6420169578360718196752) (lf 9002902928456405270596) (lf 6107144219)) (node (lf 5704851525) (lf 864786790262095912) (lf 5704851525) (lf 5704851525)) (node (lf 1827035) (lf 1135039055815180400) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 1044909887589253128) (lf 1958111) (lf 1958111))) (node (node (lf 4362346521) (lf 900799098364952592) (lf 9003002018643323879512) (lf 4362346521)) (node (lf 120410416439435) (lf 138546787287080) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642341) (lf 105014501015590) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 118753162035212) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 9002758786880050085908) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1134986279257047056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436383245) (lf 864786791604420654) (lf 5436383245) (lf 5436383245)) (node (lf 8255283307) (lf 127556167467050) (lf 8255283307) (lf 8255283307))) (node (node (lf 1946263563) (lf 3490139) (lf 972868786225610790) (lf 1946263563)) (node (lf 64325255864341) (lf 1080966172666970136) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076821) (lf 8265006136212335362102) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 122609103142986) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371656237074) (lf 105557411520536) (lf 1044936275599687736) (lf 83418980840616371656237074)) (node (lf 137451705688242) (lf 7600869292068403839004) (lf 137451705688242) (lf 137451705688242)) (node (lf 121510733373595) (lf 8265069196502723313736) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 7231925392399170682888) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 79172890591248) (lf 9002983993249698086980) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 98964099989544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 122605478772748) (lf 942183) (lf 942183)) (node (lf 1157563658807279808) (lf 107756703268876) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 882786896194338836) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 98959536488472) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813078204559) (lf 8855401021365870575662) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 1099000916571226162) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3211625) (lf 1098986069003108394) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 109959216431128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 8265006138411358617658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434528969722038816768052) (lf 134155384815696) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838675991) (lf 8053391395) (lf 945863679390810172) (lf 5838675991)) (node (lf 1564735) (lf 7379562406379015110684) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 1135017065582624840) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 1098953083654209544) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270359) (lf 810727103401459728) (lf 1044946171204337738) (lf 270359)) (node (lf 57730333745221) (lf 102262634922024) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 122609640030220) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 1098979471933243404) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 8560235087493820203028) (lf 7305658333200028598407)) (node (lf 1974447) (lf 900815587817930776) (lf 1974447) (lf 1974447)) (node (lf 7583965257) (lf 864790090139303988) (lf 7583965257) (lf 7583965257)) (node (lf 16040911023) (lf 122608834625596) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 3252619) (lf 7748515314347014651954) (lf 9731956873)) (node (lf 66524279136309) (lf 1135024762163740696) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 7600959383852160712768) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880279) (lf 127558314983528) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846101) (lf 837748699420622864) (lf 1044953867785797692) (lf 48932092846101)) (node (lf 11806492703664705568800) (lf 1008892084881096732) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103322218653) (lf 1080987063388209236) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 909801898767892488) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 7600923328666862616592) (lf 1098999263142838352) (lf 1826971)) (node (lf 128106595131529) (lf 113255335444520) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 882810540257738772) (lf 15638257863) (lf 15638257863)) (node (lf 3293461) (lf 1044942872669356044) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499205) (lf 3539279) (lf 882796790993616934) (lf 110510650499205)) (node (lf 102816485367955) (lf 1008905279020367896) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 1135006070466052148) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17248952553) (lf 1004421477313478724) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 3539325) (lf 7305793459875714990136) (lf 14161207443)) (node (lf 66524279021593) (lf 85767544438812) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709622509769) (lf 105561170018368) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445145505848) (lf 7231790284410349322248) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 7600761199080276983824) (lf 909834884116725828) (lf 10537361555)) (node (lf 109964384813188) (lf 963865983540641832) (lf 109964384813188) (lf 109964384813188)) (node (lf 53332555800657) (lf 1004384089891045384) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067577) (lf 81367887151116) (lf 8658067577) (lf 8658067577))) (node (node (lf 6510092321) (lf 8855364976076177129488) (lf 1044956067077619804) (lf 6510092321)) (node (lf 981897982089117834) (lf 1080983764853276712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642281) (lf 1004411579695415334) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 134148203872268) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1044953867785797644) (lf 286725)) (node (lf 15100813457) (lf 1008885487811330064) (lf 15100813457) (lf 15100813457)) (node (lf 6241787979) (lf 1135030259721961512) (lf 6241787979) (lf 6241787979)) (node (lf 108807751456828358694338600) (lf 1004423674323501094) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 109960827576452) (lf 3375445) (lf 882796791798988838) (lf 109960827576452)) (node (lf 1089973376486105234) (lf 864791188308672536) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 51133264076883) (lf 981883682867068980) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986896947) (lf 107759388057668) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 3506559) (lf 8117450199120411656248) (lf 1220629)) (node (lf 12886417590) (lf 85769960357916) (lf 12886417590) (lf 12886417590)) (node (lf 15034163400) (lf 9298122889031309770816) (lf 15034163400) (lf 15034163400)) (node (lf 8389615675) (lf 666607518889443336) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 810727101253877776) (lf 1044942872669454404) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 1135002771930857512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471083827036192) (lf 122604673794056) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034785) (lf 972858889278226444) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3227955) (lf 828743700665794580) (lf 1089541)) (node (lf 126456052433063) (lf 837755296490422296) (lf 126456052433063) (lf 126456052433063)) (node (lf 6241689613) (lf 900815591039369262) (lf 6241689613) (lf 6241689613)) (node (lf 7181262891) (lf 122607492366386) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973579) (lf 3473761) (lf 97863783039018) (lf 1140973579)) (node (lf 134702591025331) (lf 105558753935384) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995510293) (lf 8855337975369133785142) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306159701) (lf 1044957722653294666) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99516339626117) (lf 13087211544) (lf 8560262128882793775160) (lf 99516339626117)) (node (lf 68723839311931) (lf 9297969746852769595420) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675162) (lf 109959216529480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 7231952413996934955016) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663780156267462668) (lf 7600842263873569800208) (lf 9003056050843736145988) (lf 85837127663780156267462668)) (node (lf 57729259987013) (lf 100061195714600) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 105015708942348) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 97861903990796) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 882786898073387028) (lf 4764803079)) (node (lf 61026049810471) (lf 113254932480024) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 1008901982096457774) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449960495) (lf 909832140437930040) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892968591) (lf 3285391) (lf 134148203872298) (lf 13892968591)) (node (lf 135802102669491) (lf 113257751363608) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 900822188109135930) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554908754148) (lf 1099000918718709842) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14429642899) (lf 95665565057059) (lf 1098986069003108412) (lf 14429642899)) (node (lf 1581247) (lf 8265006121918684200988) (lf 1581247) (lf 1581247)) (node (lf 53332555767837) (lf 8855446074954330406990) (lf 53332555767837) (lf 53332555767837)) (node (lf 140754468946140) (lf 7969876220142187741192) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 188431) (lf 810727105817378832) (lf 990902975944425546) (lf 188431)) (node (lf 57729796874249) (lf 963875879145439272) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908965) (lf 12818677772) (lf 1908965) (lf 1908965)) (node (lf 3260685) (lf 118753161871372) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13745036271621) (lf 3260743) (lf 9002983966861419020308) (lf 13745036271621)) (node (lf 1974417) (lf 1008901980485435416) (lf 1974417) (lf 1974417)) (node (lf 62128917192777) (lf 900818887158333492) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 134153237332028) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812111379) (lf 3473785) (lf 97863783284786) (lf 1812111379)) (node (lf 66524279136297) (lf 1135030259721961496) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882073) (lf 900825486644019264) (lf 66526426882073) (lf 66526426882073)) (node (lf 1112522164304265398) (lf 74770817318920) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84628054252200188107210772) (lf 963849490866044944) (lf 1099005860212703292) (lf 84628054252200188107210772)) (node (lf 581699) (lf 1008892086491807772) (lf 581699) (lf 581699)) (node (lf 138553297944732) (lf 138546787582036) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 1098953083654373384) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 8855301925681393827856) (lf 972892975481421906) (lf 1826959)) (node (lf 8560262138234951729288) (lf 113257751363624) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 1098983322371915796) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 111056043720716) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 120953527566348) (lf 548875)) (node (lf 417827) (lf 8855401004873196158992) (lf 417827) (lf 417827)) (node (lf 7315480645) (lf 8264952088618760306734) (lf 7315480645) (lf 7315480645)) (node (lf 131957033582820) (lf 1098983323579875366) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033271307) (lf 3359063) (lf 891803991053746214) (lf 5033271307)) (node (lf 31339638579221) (lf 1080963973643681816) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 9298239976024551850036) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896691) (lf 122608834707526) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 85764256006168) (lf 891813886658396216) (lf 29139004497941)) (node (lf 33539064487963) (lf 7379481341585722294300) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584825608357357961290) (lf 8855446067257749012544) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 9002758780282980319240) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 900799095143464976) (lf 8117513256112264724548) (lf 8043618171440365453450)) (node (lf 113812943986823) (lf 900818886352863272) (lf 113812943986823) (lf 113812943986823)) (node (lf 1013431976714764448) (lf 1004411577682149384) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8657838145) (lf 91263491948556) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 828743702544842772) (lf 1409392645)) (node (lf 31338833174537) (lf 85767544340504) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285802430476) (lf 927837188803641390) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727060930667) (lf 1004411580500721714) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239499) (lf 3162467) (lf 909834881834975274) (lf 3154239499)) (node (lf 12416622741) (lf 1080969471201902616) (lf 12416622741) (lf 12416622741)) (node (lf 102762974726248130400632852) (lf 100063611879478) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867061) (lf 122609640030288) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 98966046916740) (lf 98960543219752) (lf 9003002001051137835064) (lf 98966046916740)) (node (lf 35738221977629) (lf 9297978754052024352796) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555817045) (lf 963880279473832008) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 882780298319200264) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87971467575444) (lf 8855220860888101011472) (lf 108858899562566) (lf 87971467575444)) (node (lf 44535120453641) (lf 1135007169977434152) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 107758515421196) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 882806686598234124) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 945837291111841812) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 123151745089560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465169) (lf 6863008549512073887796) (lf 5436465169) (lf 5436465169)) (node (lf 16175194347) (lf 1004421476508172344) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 3457393) (lf 882803388063383602) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 123151745450008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 102262635135034) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 1098997064119550015) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870385950048390) (lf 131948912214051) (lf 118753162035260) (lf 963870385950048390)) (node (lf 1581121) (lf 900805693018800156) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 9298239990318203011150) (lf 8389369941) (lf 8389369941)) (node (lf 1056887) (lf 9002893888271801679880) (lf 1056887) (lf 1056887))) (node (node (lf 1319063) (lf 8855256889685120040976) (lf 115455969345616) (lf 1319063)) (node (lf 128106595147973) (lf 105561169854504) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 134155384815628) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 134148203708428) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 1098959680724369428) (lf 40133852274697)) (node (lf 92484965266054652776169490) (lf 819754091852234776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 8855364995867386429492) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184976) (lf 909834881834975295) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3422773267) (lf 3219847) (lf 1098976173398786098) (lf 3422773267)) (node (lf 66524816023605) (lf 783712100156768284) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865737) (lf 8265069192104676802624) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305946681) (lf 972852292208394248) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 79172890460176) (lf 8117459212916736180292) (lf 1269787)) (node (lf 1663171) (lf 810743593928343592) (lf 1663171) (lf 1663171)) (node (lf 778327) (lf 1080983765390327898) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 972852293551194120) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 900799095949033488) (lf 9003056058540317540434) (lf 4362346525)) (node (lf 6107553867) (lf 123151745450024) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 111057922768908) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 747678906030800916) (lf 1138821)) (node (lf 1368103) (lf 9298167898639304491024) (lf 1368103) (lf 1368103)) (node (lf 7315480589) (lf 819750795330633774) (lf 7315480589) (lf 7315480589)) (node (lf 131957033566408) (lf 14965768234) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 13624369291) (lf 3359067) (lf 1098969576328790054) (lf 13624369291)) (node (lf 64324987412501) (lf 900822184887795736) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 9297996782744185028662) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 122608834936902) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 95662008287256) (lf 909828287046959160) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 6862999529118679597084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 9298239982621621616704) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 1044909887320309768) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 981863889644093456) (lf 8117540277710028996676) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 981883680853491752) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 843877) (lf 105012488142856) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 1044926379994693644) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1122437) (lf 3522871) (lf 81371108704276) (lf 1122437)) (node (lf 1333122667058085896) (lf 85769960259608) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 100949364644900102929465358) (lf 1080959575597416494) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 1044940128856637490) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956875) (lf 3309923) (lf 990899676335603754) (lf 9731956875)) (node (lf 1098979476296319124) (lf 963880277192015896) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151174) (lf 1135007169977974838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 112434676557187077582389332) (lf 127550328922192) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677910035) (lf 5637472291) (lf 891820483057057852) (lf 1677910035)) (node (lf 11658630518499585720348) (lf 8855274910680699322396) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6241869909) (lf 9298167929425630068808) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 990866690986704904) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120956816408724) (lf 7084360451406527102992) (lf 9003056051943247773766) (lf 120956816408724)) (node (lf 48933703852101) (lf 102260219002920) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 12818448396) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 990893079265738764) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 81371108868116) (lf 11208417415)) (node (lf 1071961176664227982) (lf 810743593928343576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 837768494790950964) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 1099000916973879352) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 3178869) (lf 97863783120946) (lf 10035389081661512728588)) (node (lf 1515577) (lf 1008923970718318616) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 9298167921729048674362) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 122610311331932) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619751945) (lf 783705503086870544) (lf 134148203872316) (lf 18143619751945)) (node (lf 11806492703664705601592) (lf 8265069172313467502620) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139103322218715) (lf 117655797940308) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 891787500258377736) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 8264979093723850162192) (lf 118754504278096) (lf 1269911)) (node (lf 128106595147913) (lf 1080973869248479272) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 860288693830090772) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 945863679390810124) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 7969822193439333613606) (lf 79791760605864921497911300)) (node (lf 102816619602099) (lf 98961684070424) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020455122562727954) (lf 1008905279020630068) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209296) (lf 122608700489796) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013707411) (lf 3441021) (lf 1044936275599523896) (lf 12013707411)) (node (lf 35737953443865) (lf 864776894657396764) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287234073) (lf 963875879145603136) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943288) (lf 1098953083653816328) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644179) (lf 6641530507245635469328) (lf 909834882237677636) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 900815587817930792) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827031) (lf 107764958093380) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 9003056017858387312648) (lf 1958079) (lf 1958079))) (node (node (lf 6509830169) (lf 9298059812248247402512) (lf 1044953868054364248) (lf 6509830169)) (node (lf 129206509461643) (lf 1080981565829988392) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129454227497) (lf 122606687060006) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359007) (lf 120952453726220) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 801722102901522452) (lf 1204359)) (node (lf 100617059360903) (lf 85764591550488) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315628113) (lf 864786794020339758) (lf 7315628113) (lf 7315628113)) (node (lf 7315742795) (lf 14966161450) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140957189) (lf 3318163) (lf 1044926380263669798) (lf 1140957189)) (node (lf 64325524299797) (lf 102262634922008) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610181) (lf 8855301946572114755638) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1004418179181199434) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 105557613084696) (lf 101162318168120) (lf 83418980840614172431630340)) (node (lf 1126004372998078618) (lf 7896017197248293535772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 138003407855819) (lf 8855365006862502707272) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 7305712368694143107080) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 1134986279256391696) (lf 8560280149878373056580) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 1135006070465789992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942187) (lf 105014500835340) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 5369053196) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3506491) (lf 7748515297854340235284) (lf 1613957)) (node (lf 10994736881380318601250) (lf 100059182333976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998051014) (lf 963865985822670894) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 105015708975160) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3309929) (lf 1044943972181000234) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1135017065582231576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 8855301948771138011194) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676543674628493180980) (lf 1004421478253002834) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691175955) (lf 8053612584) (lf 972885277557686332) (lf 3691175955)) (node (lf 532543) (lf 7600923335263932383260) (lf 532543) (lf 532543)) (node (lf 6241869853) (lf 1008919572671791182) (lf 6241869853) (lf 6241869853)) (node (lf 141304224719069) (lf 7305793433487435923464) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 7896017190651223769104) (lf 111057922818122) (lf 270351)) (node (lf 48933166948361) (lf 1135009369000722472) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 118760074313740) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 107756703416332) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3293509) (lf 945837292856688660) (lf 1122313)) (node (lf 12953444497) (lf 927837185984806936) (lf 12953444497) (lf 12953444497)) (node (lf 5436416017) (lf 7896071253637961613364) (lf 5436416017) (lf 5436416017)) (node (lf 16040714415) (lf 122609640030268) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715081) (lf 3375481) (lf 7969876243231931924530) (lf 10805715081)) (node (lf 35737953558569) (lf 1080983764853276696) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769431) (lf 900825484228100160) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 134155384815724) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188937) (lf 864770297587499024) (lf 118754504278076) (lf 31338296188937)) (node (lf 12953526433) (lf 1080949679992766492) (lf 12953526433) (lf 12953526433)) (node (lf 138553499295962) (lf 123153356161108) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105591) (lf 945830694042075144) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 864770298930003984) (lf 127550597431376) (lf 1237135)) (node (lf 128107668906121) (lf 963883575726948392) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1004410478975811604) (lf 15638257831) (lf 15638257831)) (node (lf 3326229) (lf 107759387836428) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79174032212100) (lf 3162451) (lf 972868784883204134) (lf 79174032212100)) (node (lf 133603213615283) (lf 1080962874132037656) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 8855401024664405458996) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140753663541480) (lf 1044942878508122180) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 3359103) (lf 7453367412465659838520) (lf 12013756563)) (node (lf 106115288719541) (lf 963856087935942684) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687688) (lf 1135012667535818816) (lf 123159866687688) (lf 123159866687688)) (node (lf 113643749955257345633878072) (lf 666607517010395144) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361547) (lf 702640712344371216) (lf 9002920942854914785348) (lf 10537361547)) (node (lf 1026930679425286276) (lf 981880382318559272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106390194929471084095537232) (lf 1004393985495842824) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067569) (lf 882786895388639244) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813393) (lf 927820696129224720) (lf 1098999263142969436) (lf 10805813393)) (node (lf 1053955576127045770) (lf 119854821228584) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129453998121) (lf 1004413778718703654) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162407) (lf 972892974139195404) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 118754504278028) (lf 90119)) (node (lf 15101075617) (lf 1080943082922999824) (lf 15101075617) (lf 15101075617)) (node (lf 7315529803) (lf 131949449314344) (lf 7315529803) (lf 7315529803)) (node (lf 132506789404873) (lf 1044940128051331110) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3391829) (lf 7748515307749944885286) (lf 1138699)) (node (lf 1089973376620322962) (lf 900819985864507416) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48933972369477) (lf 8855446060660679245876) (lf 48933972369477) (lf 48933972369477)) (node (lf 8255332435) (lf 122608700719172) (lf 8255332435) (lf 8255332435))) (node (node (lf 46730922074131) (lf 3539327) (lf 8560172056890246201400) (lf 46730922074131)) (node (lf 12886417588) (lf 1134992876326158364) (lf 12886417588) (lf 12886417588)) (node (lf 1794139) (lf 8855419045659984740416) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9002677715489687502856) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 819734300642836496) (lf 107759387934788) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 819754091852234792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474265) (lf 882810539452432392) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034753) (lf 81371108376588) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3277107) (lf 7748461254658811691028) (lf 872488965)) (node (lf 126455515504774) (lf 864776894657298456) (lf 126455515504774) (lf 126455515504774)) (node (lf 7315431437) (lf 9298059828740921819182) (lf 7315431437) (lf 7315431437)) (node (lf 16040943819) (lf 882810542271004722) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3490145) (lf 101160438923306) (lf 1140973575)) (node (lf 12148170901) (lf 963875879145439256) (lf 12148170901) (lf 12148170901)) (node (lf 64327672045589) (lf 900819989085880374) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329415253) (lf 122609103372362) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 138546786885656) (lf 972878681830260792) (lf 810733704834072708)) (node (lf 33539064504349) (lf 6863008536317934354460) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 1135017065582329928) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889558077) (lf 828737103596027912) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736230924) (lf 783705505637187600) (lf 1098986069003436100) (lf 85837127663781805736230924)) (node (lf 40136939708425) (lf 1008906378532012072) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 122607894986764) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 97863783038988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 9002893894868871446548) (lf 4765048839)) (node (lf 61026049777679) (lf 5637472280) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 1080959576134516782) (lf 5436465225) (lf 5436465225)) (node (lf 7449927727) (lf 105015709139000) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 118754504278058) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 1135020364117164056) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 9298059835337991585850) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 1004423677678944344) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 95665565229102) (lf 108857020432444) (lf 12282159239)) (node (lf 1564859) (lf 8855301932278463594524) (lf 1564859) (lf 1564859)) (node (lf 8389402717) (lf 1008919574282502222) (lf 8389402717) (lf 8389402717)) (node (lf 139105000128732) (lf 8117450172732132589576) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 516119) (lf 9297969740255699828752) (lf 1044946171472969802) (lf 516119)) (node (lf 57730333745161) (lf 981890277923356712) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 7248535564) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 120952453562380) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 990873289130475540) (lf 22541129293829)) (node (lf 131954281660560) (lf 1080959575597105176) (lf 131954281660560) (lf 131954281660560)) (node (lf 53331750363153) (lf 8855337974269622157364) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913489) (lf 134155384815676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 3506553) (lf 1098976173398556722) (lf 3422724115)) (node (lf 66524279136281) (lf 131949449314328) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287332425) (lf 9298059838636526469184) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440295481) (lf 882780298318807048) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 84628054252196339615170568) (lf 981863889643962384) (lf 134148204101692) (lf 84628054252196339615170568)) (node (lf 680003) (lf 9298167905236374257692) (lf 680003) (lf 680003)) (node (lf 138553499295900) (lf 8855446079352376918102) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056431) (lf 945830695786921992) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 864770301345923088) (lf 9002984000946279481426) (lf 8191210140627507527822)) (node (lf 1044953874296258696) (lf 1135020364117164072) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 1099000914557960212) (lf 15503777959) (lf 15503777959)) (node (lf 3490073) (lf 972888576092618764) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 127550597431308) (lf 286739)) (node (lf 1482885) (lf 963849493148254224) (lf 1482885) (lf 1482885)) (node (lf 5033730061) (lf 810743598491795502) (lf 5033730061) (lf 5033730061)) (node (lf 1080992019110461640) (lf 1099000915765919782) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 2885804043) (lf 3408215) (lf 909818391442309158) (lf 2885804043)) (node (lf 64325255864371) (lf 100063611633688) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 1135006070466347060) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 85766403489816) (lf 7969885253729721565240) (lf 46731190542357)) (node (lf 67624059232307) (lf 783712102706954268) (lf 67624059232307) (lf 67624059232307)) (node (lf 104575551798932480008470554) (lf 1008911877701107776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 882780298319052808) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 927820693310341136) (lf 8560235113882099269700) (lf 1286173)) (node (lf 127008023060679) (lf 927840484519739432) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005191840) (lf 1004413776705437704) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050865) (lf 882796790993436684) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 9002839851673342902292) (lf 4630618117)) (node (lf 57728185999399) (lf 963856087935844376) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 9298086850338686091310) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 909832140035276850) (lf 7584194667) (lf 7584194667))) (node (node (lf 5301723147) (lf 3195235) (lf 107757508788266) (lf 5301723147)) (node (lf 16443187381) (lf 105561169854488) (lf 16443187381) (lf 16443187381)) (node (lf 102762974726248130400518164) (lf 8855446061760190873654) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528306045013) (lf 118760074313808) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 810733704834072708) (lf 105557411561507) (lf 1044936275868319800) (lf 810733704834072708)) (node (lf 68723839311925) (lf 7084387479601361141788) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510321755) (lf 8855419050058031251528) (lf 6510321755) (lf 6510321755)) (node (lf 68726792364093) (lf 891787497708158984) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084564) (lf 783705508053106704) (lf 8560262136579375169606) (lf 990879889489084564)) (node (lf 57730333745223) (lf 864793387331960872) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 122608700391436) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 909828284765110284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 972858889278717972) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 131948911853592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412361) (lf 7084369478396991160372) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194343) (lf 990896933730746424) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3482023) (lf 97861904072754) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 131948912214040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1135009369000935482) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908639412) (lf 1098997069152944216) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 31337759301653) (lf 131948912214083) (lf 120952453726268) (lf 31337759301653)) (node (lf 35738222010401) (lf 8855337961075482624028) (lf 35738222010401) (lf 35738222010401)) (node (lf 6241820701) (lf 981902372551442516) (lf 6241820701) (lf 6241820701)) (node (lf 1056879) (lf 891787498379329544) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 819734305072136208) (lf 1098993765584617552) (lf 1319055)) (node (lf 110514274869385) (lf 1135012667535654952) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 860278798225293332) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 891820483057057804) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 801731997163995174) (lf 40134926016521)) (node (lf 92487031319406406334308386) (lf 864790088797028376) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033618231379) (lf 927840487338524724) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 909834889686761540) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3375485) (lf 882806686598266936) (lf 5570453523)) (node (lf 31339638497305) (lf 810733698323644444) (lf 31339638497305) (lf 31339638497305)) (node (lf 48933972287513) (lf 8855365002464456196160) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926621024313) (lf 990866690986311688) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1946378251) (lf 1134986279256260624) (lf 8560181070686570725444) (lf 1946378251)) (node (lf 1728707) (lf 819750793317302312) (lf 1728707) (lf 1728707)) (node (lf 778319) (lf 1080987063925211232) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 9002983960264349253640) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 8265042144118633463824) (lf 1098993765584830546) (lf 6509830173)) (node (lf 7181295691) (lf 131948912214056) (lf 7181295691) (lf 7181295691)) (node (lf 62129454243881) (lf 860288695038050342) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473693) (lf 1098989367538040844) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 7231871355800711905300) (lf 1204357)) (node (lf 30239724216359) (lf 1080943083460100112) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241787973) (lf 8264961095818015064110) (lf 6241787973) (lf 6241787973)) (node (lf 1925227) (lf 107764957872170) (lf 1925227) (lf 1925227))) (node (node (lf 111061010333835) (lf 3391835) (lf 945847188461338662) (lf 111061010333835)) (node (lf 33538930286613) (lf 102260219002904) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 7600923349557583544374) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880243) (lf 1098987173548294214) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 100059182293016) (lf 972878680488017976) (lf 83417800140907063963435012)) (node (lf 138001260109979) (lf 7084360458003596869660) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 1135012667536113728) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 74774038790152) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 1008885487810969616) (lf 8560262135479863541828) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 1008905279020367912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 876645) (lf 1098983321566609416) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 91266713174028) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 1098959680723976212) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 1134992876326060056) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 100949364644900102929432590) (lf 95665565368366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 122607492759602) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3342691) (lf 1044942872669356074) (lf 9731956871)) (node (lf 1499191) (lf 1008916274136809496) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 7379562422871689527354) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 112434676557187077582389300) (lf 7248535632) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1677910023) (lf 131948911853603) (lf 909834881834975292) (lf 1677910023)) (node (lf 11658900736126696767540) (lf 837755300651417628) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 68725718605909) (lf 1080973869785677896) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 1044909887320457224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120957017759892) (lf 7379508356586416799760) (lf 945866977925791818) (lf 120957017759892)) (node (lf 57729796874309) (lf 1008908577555300392) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 6375997452) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 1044936275599491084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 1098959680724140052) (lf 13355901063)) (node (lf 1581231) (lf 819750793317302296) (lf 1581231) (lf 1581231)) (node (lf 62127843434513) (lf 7379562419573154644020) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 107764957872188) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728584) (lf 3277173) (lf 7305793456577180106802) (lf 10035389081661512728584)) (node (lf 31339772813353) (lf 1080981565829988376) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 9298239979323086733370) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986896951) (lf 1098999268176199772) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 810727101253746704) (lf 115455969345596) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 8855364982673246896156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890977949) (lf 1135024762163740756) (lf 123709890977949) (lf 123709890977949)) (node (lf 909375) (lf 9002902895471056437256) (lf 909375) (lf 909375))) (node (node (lf 1269903) (lf 8855274904083629555728) (lf 1098997064119550032) (lf 1269903)) (node (lf 128107668906181) (lf 109959216431144) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1004403881905946644) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 972885277557686284) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 828753598149492774) (lf 79791760605869319544422404)) (node (lf 100617462112403) (lf 963869282075574296) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410953375891) (lf 1080962874132299828) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132188991568) (lf 945863686705791044) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161191059) (lf 3473789) (lf 101162318004280) (lf 14161191059)) (node (lf 66524816023593) (lf 900805692213231644) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769369) (lf 1008911876090396736) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 6567707497755597504520) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107127819) (lf 7084252365015470014480) (lf 7969903274725300846660) (lf 6107127819)) (node (lf 125907571875973) (lf 927837185984806952) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827023) (lf 122604673400840) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 1098953083654602760) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346513) (lf 927820693713305616) (lf 9003056061838852423768) (lf 4362346513)) (node (lf 129207314768011) (lf 117655797940264) (lf 129207314768011) (lf 129207314768011)) (node (lf 66527500738601) (lf 882810541465698342) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440927) (lf 127550328799244) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 7969795161945964691476) (lf 1597575)) (node (lf 127005875364007) (lf 783712100156669976) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241787917) (lf 900815588623450158) (lf 6241787917) (lf 6241787917)) (node (lf 7315742763) (lf 134153237332010) (lf 7315742763) (lf 7315742763))) (node (node (lf 1946296333) (lf 3375457) (lf 9003056034351061729318) (lf 1946296333)) (node (lf 11363716799950966136882) (lf 1135009369000722456) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48933972254741) (lf 864791192066850870) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 1004421477716131914) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 107215269134360) (lf 1098979471933440056) (lf 83418980840616371454885892)) (node (lf 137451705688218) (lf 8264952078723155656732) (lf 137451705688218) (lf 137451705688218)) (node (lf 120410684874907) (lf 963880277192114248) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 8560090965708674318344) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127537679366701088780) (lf 6641611572038928285712) (lf 990899677409542212) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 837769590141796392) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 122606686879756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 7248101388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3178813) (lf 7969876226739257507860) (lf 1105927)) (node (lf 10994736881380117200906) (lf 102258474024984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 999912930287337614) (lf 9298122879135705120814) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 882810542673657912) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3178861) (lf 108858899480618) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 113255335444504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 864793391090106426) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187076642734132) (lf 1044950575089516626) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838659603) (lf 13087211560) (lf 990899676335603772) (lf 5838659603)) (node (lf 516155) (lf 864776895999770652) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 1080977167783460942) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 7453367386077380771848) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 221207) (lf 8043591143241168617488) (lf 1098989367538090058) (lf 221207)) (node (lf 57729259970569) (lf 900825483422728232) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 122610042732556) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 111055640952844) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3342661) (lf 9002956945263654748180) (lf 13745036271623)) (node (lf 16174817455) (lf 95663149137944) (lf 16174817455) (lf 16174817455)) (node (lf 7584096337) (lf 8265006135112823734324) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 118760074313788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170760) (lf 3408249) (lf 8560172053591711318066) (lf 87970662170760)) (node (lf 35737953558553) (lf 119854821228568) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 8043681241621995257920) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 666607512983797768) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 900799095143333904) (lf 1098997064119550012) (lf 48932092846089)) (node (lf 17248559289) (lf 85769960718364) (lf 17248559289) (lf 17248559289)) (node (lf 123160135155868) (lf 1135030259721961556) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105583) (lf 972852292208951304) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 7896071233846752313360) (lf 1099005860212703312) (lf 1564823)) (node (lf 1044953874296258756) (lf 981897974504865832) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 972882532805312532) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 1098986069003108364) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900799099506311300) (lf 3195219) (lf 91266713354278) (lf 900799099506311300)) (node (lf 837769598330101906) (lf 98964099989528) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1089988771729391762) (lf 963869284357554228) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 1044957722250641476) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3383707) (lf 882806687403638840) (lf 14161240211)) (node (lf 105565532897460) (lf 981870486713860124) (lf 105565532897460) (lf 105565532897460)) (node (lf 15034163414) (lf 8265105220901695832128) (lf 15034163414) (lf 15034163414)) (node (lf 2056315) (lf 7748299118475156291592) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 8264843985735028801552) (lf 945863679390908484) (lf 12550643867)) (node (lf 1026930679425286276) (lf 1008901980485435432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 106389051217826615441096736) (lf 860285394489851912) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658067553) (lf 909808493555515404) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329821) (lf 9298086833846011674640) (lf 1099005860212736104) (lf 12953329821)) (node (lf 1053962173196812426) (lf 1135026961187029032) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500509225) (lf 122606687223846) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211559) (lf 115455969345548) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p33501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19342d84ba19146238647188e0926715a40f785450b01247e48f893314820b8451e493385f20b9c5d0491f85f60b9417b8a849223247c48882f91265247e17d82f7123d4c5e2ee860ca62b00cc03e4fef881a109c7f75313a08e466c2459192a6230d8c018811d25960dd2981cb0506462eea23fc69d08fd327e64f9302a13305f40d6508b8f1e1d0280dd01b2132124c84551599bce3b142498e8aa06f40dc8ac8493228911fe080847ea61f2fc4568806b14114c3655d806b13e5252e04f896c927f2abc1918a9c924b24fc4a582f512493f0e7e18f7b09263ef2985c5690f1a160493883588a1f05cc237850ea6132b8c601806b14250c761a3831ca60f00d4026807c902f211440b4c9f993e0bd416f8baa993f2f341718c9ea60b00f41c05303951e294416e8aaea60303dc24052ffa5e64bda97ec03302524bee00e807ca5f315d42b884fea5ef013411452f58ae615d423d52f38bca17843bb4271841a09c2666cb5f199a0c8c67d52f186de03dc23f52ef8e1e0c721b0c79306c14bb61b7847e8f7b22743de52438bba089240cd24310314bae054824e863f0d1c18f52e9868e1c3c18f52e782fe06ca972c77b0d5a1cd232dc5b90c09195e32d86570b614b86105808b047d164e3ca85929a5313e46944fb389ca137c2718d329f0b3e140af81591ef13e167d981571f094b7e6458c852586323a205d2df08163f64206900c88174b7c970840b1fb94b8e1df85b906e94b8620892df9fda3fa42118fd0a5bb00e409352db8efa1cd296cc413081e467a96bc3470d1e1a4c18d52d58416024411f485d913a2172969c5cb25a300f410952cf8b921b1a3edc89d0fb54b3633d86790eed4b2e42f87dd908a1f72964c423084a3bca38dc5a70b521c6a3d9c5e70f654b1e08a81a084431dac3b3822104a922c6274858090230d143cc820706c120063cc85908f9f1e4c3a246d788d607e43c485690c820d0c0548309113e229447f88cf0fea206447e87cf119a4b1412780d501ae19cc33a85d30086022c013861f0b6a08fc40a8811113a236c3d588b1100200442cf8219027a1b5c0e4875902da1bfc18f52c58c820d0c054824ca5871df438186350a761cdc960c673257f23c447988c8a57b1e041ab52bb8ad21e242358582a5730acc95652b78d061284073811d04e24ad641087d4a5670dac2bb857507394aae3cc92aaa5630564250811c904323ac41052af855a4ab601c8212a55715c41038592a55302ec06f52a7a54e461c2df91e0a54f16ec2de9188a54b040424142bd86820af2951c7b710ad49be19e926ea147082c10690a2a543016494fc253044d4a768c084271fe54a6e0c0817d07f54a6647f8818a52f07440f180dea52b15a42c1819f25272284948c8f30fd949b636a926ca51f490c439528d8e161c242d8528ba37a461c93f9174a37b46f4207840d1ff146f68de84271fc93d667a08f63081a3d62944c34506c14a1e2e0860ca50b070406a52838e1a15643a2528182e6144a93fc415081a3f4a93ec6410ce949ee3208217049d11062bb80c5088149e67a092779ec6109c7755275a4ea461c2128ff8a4eb108c2148fd2a3073fd48ec8427230549ce2b481fb24de160c938c84f114f22a4453526f83f60d6a936c341042e190412781c5057d49ae3838179062549a61a387170c9a1dda1bec03b06f9499e34e8101050506de34686ca836b06d40e581b6a4cb0a5425480e7023d1ede47687b6a4c71c3c3bb525f911a23fc3ef51279f66449c21091169183440c92f912690b3216446d88c0a4c31cac35e525f8832445a3d4c7a911ae1af292ec6e302960b3a92dc49501d2047a92cc6e30296132a92bc1ef039216043fa88ff113d1f6646287d8a4ab04ec369925382d2494637d924f8fce22a4473452587ba020a098c34102721b5415f86fb105e23fc46e412b8e1a1492042c131002e04aa041c0850026020a926c5710b25492e0798126a4930da41eb837ea48f1c5c18d4005800a000c92340f381e603c40f3523d904223ac46a47fd8c0a1d2691e87fc88831974220437b86d20dea3a3c7470eb61d22923c68304e1201e2bb84408f5f1ebc4034867913a219a922c7590cea23f4921c8ff118d21861b483808f3f1e7c430524186d2172c1c0523f90c248f647588b8a46f0da491b480d91d62032440c7a9110122ee2e883848f471e8c45d459b8c0a166c35a48278f52209a91dc02700563f4a431c7a310c5208e1b4837e8fff1ffc4768822a47323b43ff52378b8e0e0291ac7ff11da203a919c7830ded48c647587fca45f2094916c8db102148ae2e98604a4530364913c8a5244b233c3e75223828a05240115221828e050c011521f8e1a0604292521d8152035a3d9c05904510d6619e83588f63190422f87890ad602a40fc8583113e22943d987b1112a1f3c466851301aa105433946cf854603d414146c98d9e1694364521b89d613a42698ad8a4331a4c1415217839a07540d9521582fa06041ff50fda42a445421390fca42b10542079108a26f109c89b52138ec61d840d481ab03cd48460e781d703653f1e7e38fcb084a45827e3c42708463f1a907c7630eb60c7a906c7630eb605fc18e520ba1ea19a487b52099a6211844f8520788b2117422389f8a40b116c22f844b1a35480e9019007084a47c2901c4270846400a900c1fb06ad) (ReplayFast.packedGroup 6 0x4e229cec1c502c11d3e08781a08cef0e24221876d099919c633b874f0ce14e6e0f693998f160d629cbc06b14fd4e562ab8590a7271f4442753918a8231e29b8c55b26e14e3e3c68358a71b00d4109538b914e20729c4c78d06b24e1e9388582a70b02ac21a5383a44a035a9c0c5c10c214dfe4668674a6fb151463c537b90a2234a9bcc79d10a94dde1028590a6eb00d49a447e1a5221f829b9d3670b094dc61008590a6df1f9c427536d84ca27129b5c63f0ce94da62c19367914e23429b2c26101054d8e324824ea5ef177497b53618bb618429afc0d725c619d29aed2250fdd4d6e3818510a6b3235c4505357a5764d5691380d6a6a7235c39b5351840249329a7c85d0ff14d3640b87faa69700e49a4c5c504254cb60c08c84a643012402581e6a63f14ac2c853138f561fe2914c46b24524aea45bc1c9116d4bae06a867325c71f4c46952d98ca2110a95ec1c103454ade2df932ca56323142cf52958b8a0fa2940c54318f149fe328867ca4eb0e2426652738e06233a936c0ab01ad49963bf92578a96160292ac1010d3a0a1290ec013003a04ba900c8d70e711b5e1a386d6a30715a492b459b8b6e166a3d8c52f0f61327e10692b6924b07bc94a491f85ca49b2488c4e524a9241e80c93128a1f15ac287490580524ac2458c785116104c6173813092070cf49394901a4ea460a47fc573264123f62b5931e91e7105496c48f180564b8a476c91112490e061b6838091d70d0c975431b86960c6a471c91f193d20062b8880091b70cf495e48cf8ad64a0245dc365117522a6203927e913b00c4932426d841a09b21adc33d06b509361a1824c847b082c11e423f841608fa44dc1f72439160e2b48582870f0d941c342bf86820afa10cc2090431086e104821a849f0d0c12742498686092215dc3410575092e1a1824a8477082c11d4273841a09ca137c20d04dd214e19e920086af0cf41ab4355867a0d521a9c33d06a511ce1b38472870b0d941c245138ad6144a21ac56f086914362b5850c8fef214c3fb485190a6214241ac8531069207e429881e8fd3214c3f447d390a61f4a0e4c8a903911fc645487f090e322a44384879915221e2422c8a911351f4645487d08fcf22a43f34011908a00423e3c8450f8d1efe42287be9057211441547ab913a1eaa441c89d1105233646788cc90ef233c43b486d919e21b2405c8cf1015222647188889123238c448486b91c621aa46bc8f311e1225e4798896910f23cc443486f91e621ba41cc8f3107122ce47f88b28f5b23fc3d6489591fe2252446c8ff111921ce47f8872906f23fc41b482f91fe20ba462c8c511ad210e46288429083236c42047c391b61f0a325c8ed0c9522b647588ac8f3b23ac3ce487d91d621f23acc9070eb1230e4808758916f24143ac48b592061d62459c8fd0eb1192e461864a8b3f22cc2cf48af915e167a456c8ad0b3d1fee45b859e8ff322d42cf41c98ff207223fbc7fb03911fd63fb81c88f5b1fd40e440118f5a00423d5c7ab00211e9e3d380108f4b1e9400847a18f4200423cec79d00211fb60f785690b06228447987ed02e2068447887050e6a227c47f8837052a0c4a9a3c03b10c10c4e19f8312862b0cfc18a45118ad6144225ac56d096912e62b684b8896f15b425b44bb8ada12ea21bc56f086d11d61b384748b0315a42c0457d8ad215f22bfc5690afd421e0fd9086a63b0d1c98e437f86d20dfa095c5730255164e2b8859286c30d141b0530586d24c12977c34725dd4c061b79300a57707e495d52d58f1a49ba110c62525a903060608220a5370db494d52a58d3a4a92935c33f24d50df61b4837ca493170c9245247868e491a90fc559243d09561a58254888b15dc222437986d20de2200c36d08010fee1b683fa87f30db41fc443f8aee10fa21ec5770879110e2bb8442859b0d2416642d186920b42169c34905a511ee1b7847aa68b0d1c18d4319868e0c62241c36f090511f61b7847c87370dac1cd44cf8aea133a266c5750999132e2ba84ca85970d2416542cf86920b3a1cec36b07390e661b58398872b0dac1ca439786d60e5a1fec36d07f90ffe1b683fe89030dbc24044c78aea131a264c5750991163e2b8858e8a5315cc29445238ae6148a293c5730a4d48561b692148b1b15c42c6458b8ae2162a2c8c5710b21483e1b5920ea5eb0dbc97a52b98b924ae292cc57524b149761a4925ca68700ec91b412780664bec09346c78b821b1a9a0c165267f228c3f1c8e30fc54a862f392a0a67b00c41ba533b806203a499cc11f266f4b2c1ba53358b8218342d486c69013238c40448939152224a418c8e3106148f691e8270a66705fc0d65331832a3bca997c223044a004c2d08212a65b1aec995c3752653217446c501b81ce4c4280bd01720354c9e0d681810ab94a4e3ed88d8a41f01642f3839c817b030405e802286eb0d8c1ba50878ad21e342c05059830e483a81ec78d09d61514087893325264c9280cd0190912128424e903ca033406424a8491207d406682c84a923151d0e38685590e8511fe1b7847ea02f405c80c84a9210d405e24a8491202d4c960f68323264705c40d0518f895212548c75321831202d40f347f390a61fca985c1fb26154c7e0bc870708de144298ec70f063516162b4858486ff00dc1bf531b8bba184298cc4f109d2135c56a464d8c9e)) (q (ReplayFast.packedGroup 6 0x116c6344c7f88be14c2631c44b0a613156019812c97372e6c53fca7f26d92e6e5918a7f138a14c4645845f08b6112c6448c6918de15c49b88c8f173602ec0fe82612552318c03d832518aa0d1c9374b9b8a622c8c645845f19124dc46478557190a1c0c31a877d14fe2714295873711f621441308c63284e0d5253fcb230a62118c230845d1916322463482010b2613ec53f8c7f027607c42688b2326e2323c1318b9b18c64e5c17a878127a60d6a937c17f288206b2815c717063d31e601993210045303e990807c9647303c9408c791646322410285910f2240ac6474b2396464df46078c630f1a49ba95ec03706f531e695e94012502303c63185310f16117c22d844b191231a463782050f22493463c8a7f09f631fc09d92a91646303c63181ed25be509c9dac7e310960d6a937cc791646303c63181ed276a1604455885124de509ea138b9aa8034af45918c0f18c607b46478781066214ac31a93e90dfe1c143818c55190a4cb60c5831ea5bf07b402e8b9b14fe0bd40878160a57b322c1329281938a14c4607928108c6322c2268c6f0ca2118464485710f2a11746348c6316464af41918c55068e1c3c33e87770e8218240db52bd938a31e4591809f14fe02140878f7aa50327146078c63164614c4647833108c64af464547e18fc2067a607c261138a156c1318c8a8ab7118c298c531287a07f41308c631736156c9b88c89265a4a022adc5310ab6036c1328c8b04b2303c320826118c650f40fe8c8f280232242b8941325be0c9462a834702fe06b4019944181e604b2a09c1810aae06caa00c53117360984631943d03fa5004940455b8a622e6c1308c63287a07f406f92110a56504c298943d03fa4aa463780df01460984631826519161e2c2ad543f83160c72a1ec53104c231e45cd8c63164629fc183808505ea043c812543b8b4616b436554359122228aa18c38d0885507627d847aa7231704365531f821e067a298d31f0a6250ec631937119121e345cd943526e24e44644541399124a063c694349137225c4504531938a50ec63181f7191e1e042988c8b04b62e6c607939711364894426942706b514c6a1d8c630f0227140fb931f0a6232242b88201282618d462a834702fe4b9c0d68557190a50c418c831f01ea1d9c38982832842028c062941d18dd14c6a1d8c630f0227140fb931f25020c945cd8c5502fe0c7c38c8c850a6250d2a1dc257181e2e6c1318c8b263e07fc4e2943b191e4dc464481f90f124fcc99692baa877098c6458257181e19044e280a917361df431a867311a21f4453f943983e250de03580d6a7fb0d640d193fb8fe2213a9a9c0ab01a94c7e9a98c8f263e318c4e28b23013e3f041918c5527f632243c8870f0e824b5c2e486caa7f72714591809f263e318c0f5878d27fa152464593fb0b0550d6a138902a86319841335353a63e318c59189c5066250c298fc9c5164607ac13182571916303c054931f191e1e4c9a98c89040e1644295855518f2321404f817301aa1f2c948819f021e29fa9a9d3fd13894c7e4e28257181e2e6c1318c8b164607ac3be93f327ea32243cc8207263e4d4aa19c63525d54dc63c89370a863027c7e0542f911a227c2c2542d8b8a18422add2110172156c607542b826e04d413888270f4d4fc60b893f0a4f7190493d88190ce550a60bd817d00454cb6295852f26594fc619593f0a84f0bd453f5425827205a2a11c181036550860f382c704a9507631f83ed2839507e10a82d0a83b19cc947843490eb225c43a455b8c82155c2ad8c85191e503c31a8873118e19caa0dc17f25d150662c2933f02d51ec60bc87070f61505e3ae87650e8950563c8870f0e89504e3c586350e0a0c949f4852b0a764cb2a08c6db0eed503e1f6940d8c9210d234bc6970eed502e324824ca81307fc9735407909e50164538584a807013c03f54018a5614c4996d32d03654ffe38685550e894d4e64589c51646027c0f5877d0c6a4bac607825718c60cc49a993a8a5d702a432092eaa7530cc49d453fb914a096c9fd53fd8a92027c0f58789257648a4452922501aa070449293fd18c6240c0ab8a7ea7fb07ac04f85492576229491280d50152095c60753fb981e48949fc53c586564f129fcc0a901a94fde3b68254a7eb152c3bf8582a7e722944669225113e4a64054864124fa23ac11880d6a7e31c1418a53ef8f2a16429f6c5c710454fae3c093e986b24f9e39b93e591ae2122436c86d11494f8e03680d6a71307ec9c453e1a6e619ca9efc1f900da13d49eec585267e05a29dec78b27794f060e093c0a75f15d49d753db84d20c4a9ecd2270b094f5e38383ed0a254f561ab93d3a6de05a29e8d22105a14f3e0598436a79b4b8c06a53cb8e3214a29e4c6d9278f050425d53c582e2152c0f788a12522027c0d153c388d64e229c2c63f27094f061ac939301a94efe32093bca6a74ef4424875326a54ef69cd93bba6f619ca9dcc7370fe71fcc47d53b782f2144a9dac4eb14fd4ece2ee93b1809a089a942d28503454ebe3718776a75b177411353ab827605a29d4c78106b14af66318c8f0f022c8c0f68359109e1fc43e88553173629fc13289c5013e01ac95e80cea74f18fc21a53a583ae037a9d1c1730a7e4e863818512a0572c8c6318b9b14fe0c1c0428c7905ea043c2a8902aa73f211447c5281a502) (ReplayFast.packedGroup 6 0x3846106836305120ab495c8e411c26394c71e8683061611c472283fd07fe10bc45d88690f3e20ac42a827306ea03bc2518e490a2a393a6e8c7a910c911c6312934d04410246015822b2912364c6c5836306960d2411285a70446006c2e685a90b42007401f94bb296653247158e231c224abca65820b1ba238e4254837510aa1e7c1c28387085e12c41fe8e2f0c4a0244456879d08e238c26c5c3a5077e362a6c9ced9299239f470d820b04563a4ca448d93074e01141b183490696187c11182252976006c2d385cd1c6a103475183fd07fe10bc1c28863115e1a2c2118ebf0a2a3b4aa64d4c91cfa16f476c54cb86920d2c157932ea99316d42dc8e82a98f04eca2c94c5a49e059240cd485103223aaa61c2dd1959530628a847aa03712a480d54bf808a01daa5ec013003a04b2a5bc867296e0ff2a5dc34706920d2c111801d050e16a411254b9808a055c03b54b7885e0e1268dc2ff06920d2c68d85a1044952d630f88aca9670d241a288e2a963005c4305405a80a20ca68dcd1b05fd52be6f99293120937ce2db82951be522064408864a95b1e342978902a95715bc05981c8a953218c3d0520792b20b844ae4df38d0637ca718d2ed1c61346e1a4834b10c2004c11149eb93d6481c68d844d13dd08ae1a4834b0bce016411554a786920d2c92154a5809e0202924c15f00ed38362e193469c13013c1cd4ccf86460cc46674df38dd2128435d4def8d221b126f5c3d71bd3170c1bc4dcf86920d141824d9d82021a741434c958076492240fcd1305ce32723acc81f0eb12c9e08e92930d750bfe64a8dcf1b3a0bfc3b583470ec607440ec8e091be606b46f48195294a2c9c6f782af054238343a08deb0e560c2c59c54a59be6382417f876b068e1d8c1a28b2f061637ac1548e0d0e821cac5a54b279be60bfc3b583470ec62c9c16e8af306160c946f58cc1160d2c9e6f982ff0ed60d1c3b18349164e0c2c1928deb165a33061548740992b0bfc3b583470ec60d241a282b3055a0a9c7068def1bd637cc70487411bd21cac1858c95177a0b7466054a38616527e30f92e0a93b0c2c139549787661744a4ac045070d524e25e92f09c0f12f41e885db073537de07b812c989f171c626c3d906fd02b6056824e85ff0bfc1a38349291a37ac6279495189a37cc1858de8989f52346f592d31bee527c17f8349068a38347038dcf293a00c42549497189e1a0c138882910421f6c46a811d0d760be4a495497a91a0a546f54e079c1a0d1c1a483451916381ca4b8deaa93f4b4c6fb85bd1c1152661ed949e85ff0d241a282ff2931528634186baa93b0d1c1a480e101ce09fc6f55499a9320d14a4e8deea93f170c1bf549da93a0b741718a6ea93b28ec16f8b8aa9370d241a282fe9c0f38341a483450072084c2e28e070a620c043758deea93352346f58349068a52547069497851e524aa4ad48d1bd60d241a292b91b9e0a34a49c2ff1bdd524601a948f8b92084aa46c34706920a0413f85a52917005c109548986920d2ca43c04d044552163208672a8d71394a355483865e236aa40c33f0e0a22caa3fc82f108d51f658c8c6b0656314223cc479099d1a5e34d86968e6f1c1439b540d81665032a3dc1c10a25323e0fc80ab191e1612642c77f190951e60fa806d08ce50620d1c0b5016e008a0b7d39306b5026e04d816f034551de0b894758e0a0c4a400c207100151ce37082d2a8e30814926546f8f1a51b60fc84670b0951ae09d86d3097151a62a98b9aa6b34d6439c4b9b86562e6a41ac8351155519e910802304ee0b3a8e2c2e72389516e17381390daa0afaa2ac5fb225d3ece7d9912f0dda47fa7d9c6e90de244ca694c4e509e2354256acd2915c62adc2708ad49a533ecc6948d6889cf515456884e71575136e26d945aa8cb1b4ca2c88e7114e224c2c29463837612e2a30c5f918154dae2fd936a89b713d426d545f8296133a9eec1f527b951760fa8168a8b7516c69684f71569516e26e84df1575136e27984db15b1516636986f6a38b04e4a28517982f606b207fc40b11e645e421391c481f703fc07d81e6a3834704803840f2331480e9019194a8af13d42758d24a8ab13cc2748ab2a8a7151c2a4854116c151463c281f509ee4f72a27c1f3065e1e04175835693fb513c509844913f9513e230844d1a8d51363c087030a764fa2a25c34702fe079aa18c0c30ca250c2a24c17f063d50960369424a88f150c275930aa88b51146b78a1708aa352aa22d44508d6115c6a354459426114c4fe54438cba0314221543da6521ad2634c14118d150ce41c8848a71f07ec9c754278e0e4eda4f5c44908c211644f5540182fe4bba30ac1eb0efa027ca1946138c26168430a528583d61f443f89284a7a7027c0f5846127ea4ee691380d482a307e42b480d70f9248943d688a502a216129cbc7f50fc605829bec04304314db60368168a5bf04340f481a0a50307bc22f93f4a4df1c0c39b407f806601fa647c43510ef21dc4524c8b81ea09fa644c14b099932162c08c7fa6b21cd2637c17f036131a636c82bc90f71fdc43d4c63830a079a3f9c7f303452e6e0b887052772068a591c7e30fe91fb62a587ec94ff1f6c40a49c5842a08da298ca7f0a61156e10093ee8a63322c5cd8b230ab627140fe8c6318de02ec63f8c890b2216343af84430a620f4c95445318a62))) (q (q (ReplayFast.packedGroup 6 0x543e0178db08c5b529c3164e2d9c5a483c6f6550da5f217442e98e911be2056c378857115c615d456c84d315a13a3e2ba85771c02483c747550b8b920aa49c64d8d8aea15dc6c6920f1af9532e72d85750aee390e9078df49be315d42bb8e43241e37c26d8c5750aee36c23dad2310f69369e1d783a51cf52ce659c802f1b36532ca838da6aa130f2c4114da79b4e37246e195090cd236e2914c1f92451542695c8dcd1b861bac3b987610cfa529c6dd85750ae635b46b5846f1ac152d610585b529692ce63b487610e8a00bc59c8dc11b921cbc6d44b398c5a00bc01c87690ae2074c0ed85731b820c7c6d081b31b522ce41858da31ceb03d415382850b4a084a316c02f1b35104e077868b105500be2098e75005d18063168600aa0f172495754d581de541270ec6b11ac500be6e18de3005e16dca85402f9b86104c6f194a71d823874a6a95090ae615dc1fc861729b23a1c017950710aa0dd4248950ba5723b72a83c20b2a0d54262ba85770ba61744a80550786ce203445692e10d161a041848e3729e23b72a6ac39f29aa3a541d58eb89ceb108421394d91ce9540e1448084989b172c6265241880e3aea738c03325f604b2209c4132a06490421384151ce154161858ed8a48300e492055039d4e102475c55019d2a483c70554ff83c21d840e9876f054e4a2416788e2a9fb07ec3c6835b24e2421a209c4131d43074c0ed81ad0ae215cc2af44139d42104c20f8e9aa9f71f7c0b4487b90f610d2591cb2302c553e622a80ab03f24f6406b54f78aea15dc2e985d11cd737e49078e6aa9eb0e0c1f14e918aea15dc701920f1d213a662ba85771c1e483c74c4ea19d42105476a54f3a6ce19caa78c69301ea0aac14254ef8de653b647088b4a9cf53b42b8857529ce3552a76c5710aea34a29fec57103a6076c2b9934327f953ae02385d5070953a6340929324b5539e26f8d5ca9cb15d42b9847d25ea00742d492b2a9c707d43c2858129c32e8437d4d2989ee34a2a6fc0f5007204b2a6ec8910fe9244617d8910a9b7013c95954cb8ed21d842b885730e82157276dc5750aee3b6a3d4c7a910b53b6e02783cf072d3a962d182129cff1a4c1424dc39db6532c73f94d91d4a10546e154d98ae615dc1fd83f9002a168c43040b188be2b0a057c0af01621e72a6bc5750ae64f02a6ac5750ae615dc1ca83970b4e006c200411d823a4a4e94986bca9a71a4c366540b8166502aa68d4bb0b05533e9658118a99b03a43409312a997370c2138edaa9931e2c31f81f708ae4dfe9bf835aa9774d9c33a54b78f160d529bfd37f1099529e2ba857327d14b7607a92dca93b12a42498dcd1b76517e34892f4a7fb06b42af53e981ee11f2722c68301ce0dd442a885f10b620843ee8e44a7830dbc9524db19b62483c6cf53a58aa6118c04f81eb0efa0cc49e093fca65b1c64996534d86620cac54940058b7e235446c882110ba00141ba532f8f021c0c9f452b58ad2150c35588b125472e8437b52638f1e498a94bd2b504e549860e593a49db309cc917949e9daf176c1cc47c58fb21f12441c88310513b4e3b6867c9d871ad431a86009d7f03348f04ea98842415a751c55d0302159a74bc5d1076601141c24881853a362c0ca88d90fb6496a23ac475110222ea749c2c1045139f638787409cdf174c9be4e6985820a0a732c6c30e81394e04a831e9ca31b8ca2f4e4f872a0e7402783e89c93061c18c4e478a2a4c02722c8c51c8309cc44e832b0d7938f666886f69c7307b49fe4e3581de1a2c23a4e31801609ca668c85111d12ce66688cd50a662ce2415c27310561fea717c821107d388e3c38e1f8dee386e474885106b5384e3c3835a9c23168c2d686c49bcb039c018811d256a09c23d7c7af10bd37561958cb89b971e743ea4dc591aa1ada6dacdc51b5610646da4da5868e0d2434982a90501365e150948c99170d1c1a482a71915364e72884191c8d362e24a868124c1361e25d8383088536061cf86109aff0d2c1a282669af30f9c4114d1b8ba2180a40bc34b068a4a5c33e82668c4b0d2c1a2929704cd0bfe1858e1681230bfca53809088e34a8c1ba422b80560dd495180748123346c17f94b31b265324a44822b06920d2c1118225265e52ec01f801b0b42169c2e680911b0e36046bf8d8b255e532c6bc8d970062386a048c34b069208942d3822300364cbc14485cd0b4200fca5d94b31b26532411580911cd238fc7138e1706ca0ecc95794cb041a376c7448e5701ce1a0c185847104e639bca5b882881230d2c1a482250b4e088c00d85cd0b52007401f94bb265e52cc6c994c9291208ac6c5802b0122384470d86250b3a1a2c6e58e411c26392471e830b1baa21a440b92e11b49372e1a58349044a088c2e685a9003a00fc11594cb1d2e387c7328ec306163754434881725c2372a6eac38709624bb2312c20d06c60d2c1a482250b4e088c00d932f0512173401f822b1baa0dd442a879f104222b431294cb1bca387c73280e7293918967208e13070a189421783fd1c893756106836306960d2411282230b9a16a400e803f0456388c7208e131baa12942498e4f1c924bb42408515096239141c386251c57219c3fc4e23841a0d8c1a58349044a088c2e685a9003a532c6f28e1f1cca1294249830b1dae3b0c23884810a2a3aa270dce1106920d1418286a10569) (ReplayFast.packedGroup 6 0x4d660bc93d6a60b07dc9fc52f583f24f0a287c5390a1d22c62b488b0a5a30ab4a4d4e6f846239ba23cc6db08f14ad61959476a56708049ca52a583da4ea2940c201282549060f793f491e30d8c47848538f1a214a91ec1051671487e2b9921ea43717442e9908ca41f0ef424f83749ea716fc1de83749ea314541ff4c898dc6322276ac5d70bb21dda765c693054a1b2a763c4e925693b0636a82bc9d67155c2ad4ea18f1218d49ac92809d3f08042c6439780ae0e5a74ece9d07720eb48b54e9d9ea20e847a24e9980a6079a74ac45908ba116c5084e919d3a3a4474c83b31d293a4674e8e911e820eac7a44e9d9d3e3a6474e8e949d3f3a4479e4e9d9d320f148b44e959d2a461274cc3b9077e0e9c8d54e95878a0eb48b74e919d223d841d28f4e9d230edc1d08f529d1f076c0ec8e798d2e0a12735c1f302c9390e1b585e7251938de0f681f703e625426f6c4dd1bd938b60f98ae29c3328d40898b5e962f2c5c70c8c5b021a2a9270cc115021e29ba58bca27162e044c59f4d69a4362b8c90d84d91ad1383e32a85b09c1702a423593b92575240e3c689029c0b02ac22b863f086d081e10387990b1d380e34986c49c03025428d83fe98c715cc6314dff8e1e09d418e81d5059537f629792ba9bf707fc9444df985c20b7c5714ded8f0a51626e0c8ab10a24b526a8c47d0b4a52c26a7c68304e116563c281f5285e51aa218c3a5267900be97c8431005e36fc9fe8ec708523b2a017c431005e15ee9fe84fd9b823b542108eb2805f16cc2f584fd090a12cc29585710aea074c0ed859516b206bc082802f1aa215ec6dc4595890a12cc2b885750b2a14cc6a844fd8a56517c2b881d303b617ac6dd802f032e041427e81af1bf63ab22cac5750ae612cc2428d4e886317ac59c859525f216cc1c185eb07be10c40268da7806a02022cacded09fa4be42d98da70b7200c41ba885f0fba21541c185710aea17ac1f28df928be165468f84df1a41165697c8d911d7a055c72684fd086216cc1b28d8d055e005c2ca86931cd137e697c85b3070617ac1f284fd1b4e2aca6f6cded28be39e26f6d5190b664be473d84b309fa369c2ba8d1f0b660e0c2f583de9b432f6c5f6845317dd165641085951b4238947318e150d1652d26d0c0e90062368c345829104e6047c18581951b41368e6d184271c6d367e44688dc9b1b17247214d7d9a7e356c22a8a06886310c497c8e02886316cc2f583af086237b46fc8d9f09fa36347058d7c9b3f00bc6cf4ded8bd62ce42f58dfd0b7210c42d983af0aea13f41ba885b118a37b470084b31a3d37b62ba85731bd937f60188b389bdb0dbc952945f1bda37cc70744319b3e37fc6fe85b30bd600bc27e8e190862381270cc5eb005e04147504dff8b6613441c185eb29b20f7a6fdc57b16b5363601b84fd0b660ebc26893ed1b1a3492218c5710aee37fc218857b1a7937d60738683247a37ca6c6ce0f0dd2380a6bcc44b17c113f66bc84fd0ae215d46c684a9093e13fc7684d8d8ae215d474584a109fe39ea27ec4fd1af2517c73c8ec1084e527227ecd790b66124c24a80e909163a2c73d8d8d070615c42ba85eb07c613f26f8c5c9055e1b2a6c6d50b2922396471482890d1638646d795051d0d35e698285a525ea171ca6c8d8d092a35e26d8ce9f1d62101c7654d8d9d3a3ab42038ec09af33aac9208edc8b9700a4a5c45618e8215822d9c5cb0b7237ec01e85b310c1172e2f585cb167237d4a7345cb9b6217ac6f88d8d25f2172c01e8d789b1b36c42f58b391be236346fd83bf25f23a441f28e0b82b22aca6d8c5eb167237c42ba85771b623a642e48e0b1cd6004c01e8397073e38b2735c5eb167236c474c85c91c1637c46c688611bf60efc716d2f91c59390e15782129c5b3634748815907d22aca705d4e51d1e37d42498e911c5a37ea6d8d4e51d1e37c46c685eb167200a47058db11102532a716c03d2a11382e2ba85772a0137ee2ba85771cd537d6250848b2a1937c66f88e8d1be236c42108e949be315dc2ba920f1bfe3b6c6fc84191c1518b615794908b2b17ac2e685d30ba216546c694db1672174c2e885951b1a4b4414485cd271a52442d28e9905360a546f88dfb1c59165696882890b2a17342f5805d2a2e134431683c71bea17c459c92d300520564a7b837510be1efc72192b307ca2aca721cb39005200fc03980c9261d37d696885d10ba6390c716950f2a320a446fa55198bd62ce2a87d517078e4b4414485eb0aee15d490784d100ba2ce40ac92d307ca290a721d5170c5a17442e98e431be2057c3788ad09c87545c2e885d32a1e05647218e990dd22942721d5172a1e174c2e881590d26390c08281d303b636c40d681951439390e2e985d125a20a242e685750aee390c6fdcdfb05830b04141801d1d25543e2e885d30bd6543a716c5750aee38b2a8bc5d10ba6539aa8ac5cb2609544e15792d2aa1b543474c551180620dd442a882101ce09c4a2d9310a5a317442e992d129cf4be474852d1a9ce17442e992d11d321ba43168ad0a9cf18b4a7352d18ba2174c968950da8be3a3a968d50d2a22171c968550d855e5432a88d4f7077618b42e885d30bd6543c2ca80e929ce4c42316c5d10ba618b4a888e988c5b17442e985eb091212843168e8eaa2317442e985eb28be3a3c245950eaa1b17442e985eb2a1a)) (q (ReplayFast.packedGroup 6 0x33b2b02c5a30cbd16be96b92ce8b5716ac2d756038c4e0ff2b00c693259d263e2308449131d57fe0098015018d4a8e27492a2abfb137456455fb9462045453d55f984ea4bbcafbc1d5059d4ea69d48d5d09de34caafac14b2b6e0b4aaf9c3bf1dd957c60108128abdf13dc2788cf6abcf0b9caf355ed85f257b2aedd5db0fbd57b627895d6abd751dc37c55e99126213aaddc13b0da613c417995baabcf1dec0f484f1021e1aaca6255e5821e2e42af1c6c923f1522613e9488ab971514ae54e4f9c9e0f7aaf0c879109d12de24984b6abbf07b41968356abbb07e422a8584ab2b150caca55db82e61eb2a41c5a90b5a197a71ec1f30f0e13c4a41854d065e38f4424875111ae4b92a9bc10d065a54da9acc56f26b21c1cae4553783d254dc1ab55d98d421d02aebc10f03e60cc42a888db2a6f212c42787e30fe254daa62c1390daa5312aeac2eb0a61574e0b893c29c5f38bc19c543f84fa50faae8c2cf059a051c1135535aa6a1fd271ec2f9289e1ab471e534182724d02472c7830d5a18d447286f48b5f16bc32f4413841a104a963c171064e4b1aae7d33f0b01573613a831cab9707a42c088a311421f8c9489537aa6e0592ae4c8971185571e2eb860cab8b1dd43b981a9024a068c0f355c38bae182a707c6591c1d57063bd86ab0ded515e99f8162a297452ca2b9142ab7f41742439044ab7b493c73555bb82261ac4a6255b9855e1d021b7c36f06d6131aadbc36f0d3a16c2adac279059d56ce17094aaa68313ac0fa810f268224caad8c4eb02761654a2c849529c156be38381790a2105ae089816a8e9b044c2fd878309e205ae358816a8dfb488c26646f98dfa1d3437c55ad864a1c14ad5c6ab0e694a8e3c286b10a824a8aab0c1fb065a5582ad4c5470af9569e35886ad17e5559e2669567098d56969768528ab4734ec69386b118d556868e99181074a46a2acfd35910ea4e52acec11315f52c26089810f1611566e35586ad14e94f5609d93d4ab331acc29855978d5a1aac5c854f580ba53d2acac32f210d564e0a588fea4031deca27832f0d5a4802886d11b221a0e9487f52a3a54615f2aa8c77b0d5655429c3c78d03e6151c9c3944e834b043c0d25591aaba1bdaa62d4c50ded563e3c28584ab1b008400e80c6ab1713ec2c9558984ea4972ac3c14b05a556160a084b8ab035614ac08b20ab0b04340878c76ab07043c35593f8ab03044c5ae557f83ea07c44cb557d8f0a301aabdcb6509d62d7aabccff70dd63feaabbceeb1fee0efc7e95575821a3862ab9c77f0a861602ab8c46f097155beab78d3709de3582ab7c4f909e2348aa87d50f1a6213e46b7556d85f20b7c659525fa4be05a28dbc3ed236d55ae09c82e7225a52aaab4c4fb1911559e0a28480aacb09d4977556382723b02ab0c549270e214a6a5cd4b089235baa02c7852809557e36984baaabb235c46f540583ea5012aadc7890b09556609c8164aaaf1e242be553faa7e1f7aa02d45b09ee5012aaac45119d9554e36a82e70df555462a68738aa9f0e2432f5201a4022122929c6d50272494a896d24f02d143f687e8fb91f5a10347d7472f8e5e1cac896554d8316060c240554b89ee1e14aa4c169249e1bdaaa3c14b05a1551624890c0aa8713d4a3651b39ee6468c1d391b281a3489c0685541839a1332098c4f9026154fe41782bea38f471c807840f234554f60f6833111b554ee44b8848aa7303ec24047f382e61fcc93741a5834a06e40d34e658ece1d7c732416b8dfa239c3f3816782d606ec0b35537837e0682a9ac8311d811fb63bf87ec9ad735bc57384df1ad526cea9a89b312ae0b6c4ac49b385ce0bcc4d95535939e14c416c896c9bcb12a415c86831bc954ce4cc898f2a63114c4cb552f85f62ab2a96ca4f17960b7c5d4552b89c213b456453d583e64f52a94d25505a5549e02584ceaa4b293c5f784eb180152e63c294b8aa3354645738d6109d635baa91cd0d089233baa90caaf1a1e13ac67d525180b2089a227ccef089e34323a4c6d524a24f5a301c7490c05547e4fd8449142154760f9835719a21beaa8dc6b1022613c48325519aa322b842748aceaa3313dc2788d5a9c3b1ab470e55178daa3b1a7abcf571eea0e947a6439b80ae13141cd550f89ea13dc69b44e7a752139aa86c11313b954263bd86ad0ded540600a801b010153de36a8139116d53b6026804b05a553a63c281f509ee1612a73c4150869539627293aa90db21b42c254e1a6821612a32c11302c92396a3288e4a9b70ecc1df9170a10f421c9388852a99705c48c154c78dd647e2a5cc4f3296353842c254ab8daa1bea76bc3d5009e3b5aa4ecba10b0952260bf831ca8f353b437d547791c2232aa32c8cd0cd93efe7df840d1f79515e2078fca9b97372c08f51c9a34e47242079010a85f07f40d65425806212a434192b6a8331a0c0738272a82703f4141540f81ce353a209c36708254ff624a94e8a7f31394a6353f583ea50629f6c4dd28c9362e14e8d8a9d8f1dec76348818b7622029efc4f528f1323e22a8c8e9033190440c53d783e2509230ac4630c294efe3c593bea633119c9ef47ed86521fb297fd48925fd327e14a8c9e9ea712747a94e8f81fa3a3a6b4d3191ad1382e0fc8e0a8b2b13742ca44318b7210c26fac2951be9498e1a39262a7870d0ca5553a989ee515a9cac0b3281d) (q (ReplayFast.packedGroup 6 0x1db4b26926104b202e4518893f2b72327465785e119824bbc4718b65224917862f0822496cb482c5b28b2b1c3e2b8a657cd6f1c3e32ba5b2d65d2416212c59587e31c3e04e47358d5d021e2d9264ec76d05520b3a49fd4fd26160b5447182f505ee57e449f8a349927593cb2e4b2b96560c8c64948ed993a2ab2411c78926d219ca32bc2111b42083c13087670ebe1db4adc90a70e823304360882309ce230447188ed0cae0b32865d64d059e238c8934da1842209843b3875f0eda56e43a08cc10d8259a4853836b2c8a195c16688e30ece1d7cb3487450a56098493080b9063e28c489395192752597442788a71b4243c4b3794d09b43368490594d108a622c45f250a78ece1d7c1308cc12b7213fc92e88e309a21d14295926104b202e4b07831f2c8a59ac85390f12196534418594fd175d59ae268966a95e32e7c1918af0acef2efc5eb82f9148540be817965caceb09d498e567388b63002b38cd69148e2fc427b8becacdf240c52084f7179959b672884feacc70a94b31566b9fa2548ca7e8d78a13b2efc4818bd29dc33bc41178ee09e1742747b9822f1e154276119822d213959a62e295c699831d9c3af8cc0ab731d9c3af95b89fa32f8c2248c00915322a421084191fa157162258d468b57043c3c194c4817307f4b26926101be4aa4a1781b3017216acae2564fa6f6593ab33c0b901bd4e668179398accb301c5e582f9149d4a7e03881689dd33ba41d28ef0a36b0efc1d391b4a24717fc2fe8d60a21717fc2fe8ae6a05f4decb2d5027829613fa101c20306c1408e811902f0922409a880c0e909264c4232bc76d0bc2195cae882249eb33d6420184191eb53da62f082269e87178494f4f079e0e12a424991229e0f442c24a91009dff3d0c77d8eff09223c1a7a1cf430952124c7b44f439e9a12547a1566385a60c12af7c3232bdd53465e48b0106462eda848c78929a141ce8398233045a4242839d11b046241ca892d11b20e608c47935075a1fe3c9c1df911a9e5341d489282311e5134762248d1cacc3598427984f514a1598652684f91805597e5eb8bd109d22f4a95bd04307723c0a8f7d2b7090e12748f752b7a3f212448f251a9806212a495b41018d3a0402846c0450086423255ac33f26b1135626a8ab4946328c48d456458ece1d7c3a08e652c8959563b3875f0e8959163608e0eac0f1e24a5d55ef82e238e2ae2c1232b8944567dc8409222943ee88683b7075643eaaaac2e7298954860f982f92cb94ea6a9095ef2ca946a68d49606a40b1e1cb22835a9bf303ec23e4d2daab617e4a5d4d1f8bf219d255acab51a3e349426c8d2c9a6707ec0f98ab69947328c70f8d3299b748146984cb19bf232c417c8a8a889f113c6708cdb19c5113e22784652aa9139e27393a9156e2b342768ae2acbb1e2c1ad5655acaa2aaaabdd57b1469596e3c58672acb3555c9b3d3670ce1595e07a81289fc70e9c7f14cdb88a6336a64ecc9d1a2559562748aa4993b1e1440f8c9ca7c34ea42738aaaa6831e249f04c97992e33a408794c4993b32745a3934119f14c7e0f4931ea8ef51dc337565383f61e342c29271271d5946466866eac9f1e2c3374d559aaa137c5684e1f8f0e1b546fc8e1eabfb57f4566564d839a077406f561387c6584c1f444b58da612d21b5c36b06d20f92518d1a903e607b4518564b8e0605cc29f8510ac9321bc450554f8ece1d7c3a08e650d82195a66cc32119b132c66fc8cb09a97160c5b5c45f1a952cde5b5832506622cda5b5cb6b06463362a09c5df2a9d470e18f941326893b063c284dd293a37b2642cec1037e0c4a479c6ab09d2150c642440ba01210548e140ff881603fc4798429084a45eab23c6ad289e591666886f8ac87011c10c512d827644b4a2c474f8aa21d3a92bc77b09ee495ab20c6350e6d58fe1c484ceac7b0cbc1948cbe834f04340d3563b889a3512b1cccd128b158de0f981e912ed58d62a084acac6707ec2c2563187123942b17c8d70e6158b622f89e4ac57044c35984acaac31e34ab040d181a2160ab14c7670dfa399432654b18f0a1b4c26e94b082030404240473f8aaa1cfaafbd5f72c52279c179895cac530bac176896cabef14c44da82f912ad5506459871f0de5481e13a95f70639273eaa0924c9393273c90382f905ce27224e7c9e712da0b7c4e756278d5a1ac450556258ece1d7c3a053a989ce4ea427c84f11a41588e1948b30ac1707341684f5f9ebe582c88b562184f21a7ab0fc1230359443e8879125074a440a65bc327196d587613a8e48ac3744bc7db8427220d21b643683c8aa9707d4aa556198f0e0d5ab07c36b2c1d35ae07b8128857704e415d4d679ad6359cb0c8ae09acf13dc2728d66ac33137456b5617897a0f8ab0ac5df0739584e1c484feac23103c822560f86da16ac05d843eaaeb1e143c38d0c9c3355d470c556d816e016aa95ca8d05c22ab240fd56d103d54763c3951ca35307ec0f781f5144d347e27884e51a3d2ad65598ab509ae2aea26ac4d509c613e42778d5489ab54ac56884d515b13a7674e8f5f23020e9c8d4560d9ebe46041df91d2ac17055c82756058b425812b04cd15168e0cac65e5575aaea04545684ad5a0924154206903a89b7136c56a46fd8d82422a1b7c36f0df9581e55581e91689577eb0190fc834f0cb4aef93fb034d548ea91845f0896) (ReplayFast.packedGroup 6 0x54af8460b8bb6182ab40c4bd0a2a3d442d6847aacff0f4ca52567d84b211e26e3c28925a536b66e38419084254546d64dc7aa2a3a1420d8dc6acf71e44a38567980160282a52c035294959be3c8858a807b00f41bd566b803a04a2b31c3cf06f5598627d8e9eacbf0a8c042564f802a01f2b22c4fb255558e62e6860eac6f03dc01156158f2a162ab07c79524fd581e3458270a86b556ca1a84baaa6b1e242c141218e5616ec31b40e581660482071c0e501c6039ca9a56058aaa20023a4c4f90e9124460f8806b122157d602c95f4ac031e543288591039e110aafed0ab216e0ecc78755f9930a01b451d4a7194e201ac4db55f58bce0e62aeec07100de255aad1c6df099956662d385a30c215576ad1936318ca1ab4692536f95ee01ac51453638d56566291fc6990d2a1dda347d55d25c91a36347868d0eed39360fb87872c720d6a725c7030a6e1cc263fc123024a02f2343c77f0a861acc3828c7f0af915a605993628a13393472581e688eb1e340fd835b1096238436986fb109e229c2c29563027648fc2fc82f90da61e340fd8569067a114c33394fd06b6212c42387e3112222cc735955f28d61a1c28480e9008a11d291fc2f926dd346e425884f1122229caaf95dd1a3648fc45d55eb8eaa1beaaefc35b038a212c3f1936ca7af07dc16f93b527ad55d617a9574ab8718fc22b8672aaf707dcabd55b98da6139437d55b5871249d40ee8442ab4f07dc035957b82de035aabac06b26df51749b792d4aac704ec369878706b6212c3f1889111c239aca3584950ded557e09d84e52abd4db60f8936caa8f4dbcb2e54898f12522270dc78505da386c6f655298712510aa93c78308d6522445188a511c2233437994f38eaa19d2a68c2d5102152260fc846b0b0950fe17c92d48a1719241a1856b1096213c4238891278622cc28584b8a85716fc44e868325254a2e9458bd0a843178c3bb5407ab4e14c45f886b318154fde2fc95eb0eb14f3e9fb82d2a77719043ac4d1f83ee0d623acc7831a3d0486324940d0242093a2b7c56f068619243ac824ea6d305bc06a532b8d2211ea10dc21b23494b7631f811a9a33346469289ed1a4633745e885fb29914a2e5f885f917dd49ee0e781d7285e587c09281a2a4a300ec1bd520f8c520fe2098c5ff0261482e3b3875b0cf947b63038609251934b63c184651a5946ae0a58c8924b211e4a94517b8f0e07ec96a84f3280d048643c881c805f00bc6e1411b8f164eec1aa40038242000c08d51178bb60f543075111838210d286dc0e901ce436a887c32515e544365d88af706462efa883caf5179e0cac5d74b69864a2da287dd10d21f6441c1d09110a21300a49074d8b8b76362a440c02d110143c60f896369ea70aa4b004e658f0655d2384c2a725b91bf638486fc9a671b74ada4cc185ce558a651c719287d313e32493ce915300ac7a9487b8e265222415c6e32a8d11e62f39250828b051423c444f8ade21ea1bfc20d1055080e1a1927a81730d2ca10401f827250aa00cce65115202e43b3875f0e820dfc3a2852b0d42313c00c95b904061db4a3884e7006a330404094ed003e013c47196292c8a445c887844f1a6653f46514d5d91c63ee2627c7670ebe175c8788740803302e44548d5d2a021d9c3af876d0e821d143608c4f0a0a155428084812212020400c96452c061022884c04f2a4d43c63618610a197581caad50a78a5653f2454c0b900f622a47328860a0eb0bd417b8ad09f5f10842038fae915302e4adc82030eda41d447182591982327416644039152100a83ad5b91f733ee4835d06b083210847d6506b9f62109c87f4fb9a23a442420d8fb89fdb1e142c04d69884a105c7d84d5d802e00740404d559ad234a46aa8d5c9a5334a4afe4237846e20244254409881222a49454409a516100e2018409083645ea201cfdd08063fb282fcbd508be2f4a7ead5f524b13f467e89169075e46127e8c3bb074646aa794d1811c3f10947f9480b87460eec1da91aa8fcb202c3f24da183e6324a6bcc389191135164839019093e121c82f4cd3a60215646b54ccd88b611642238d44995f05a49b78352993b01347b4436b88be0daa64bc4951fa9086e8f6849320d5011e023821a96cb16fc01884a926561afa5a2cfd108be35e2595d075076a0f0c79248edacc2597a05cc265017116ae17b8ae2817302e42d588ec94630b845d245abab7228c4130876d0b561404aa388e30172081412c86572c0a0de4adc80df016a577a518c0b9040a096432b960509f6571c06f80b72c2a24fea8a83e291db1d7ca384657840a4aa21b5c78929e6555a05cc65704c21d9c3af80b91cca1d04ae1850509ce56e41b545ab8ece1d7c3a082591ed2178402a8c9c86d7593412c8c9d11c6178479440b99cca1d9c3af87412b8e16ac1b586c10d42195c130876d2c9a498412c80b907ce28c42ef92512cc632744718cc1224a383c86592ef2a324ea4b2e878b2416212c47088ed165624fc2fd86d50de924feabd832319a523b622988ed157e13a456248ed89ee13ac66645ab927e1d9c3af874109fe134473295c70d821a8432b826104b202e4b078a312b722d9447185e11c1e44944768d0f1a1a326c5558b450b5633da476c8ed08a61e2459e8cf1192e2a8a5b2c14b193924fe2688e650ece1d7c3a095c70e8a14ac350865704c2))))) (q (q (q (ReplayFast.packedGroup 6 0x304e2108f8e8b3b304c8078c131fee304c20c8fda84e7167413945638a2a158aa03c44d19d94e6e2268be0a72700d403e5337817602d41fe52eb8d0609ca70fc4171c3d38c61208478954b080c5524807861638c411f43f587ea201a924c45515853b3e272813b24be557a1a5c17306953b260fc958e9d87118ca424eaf8e624afc33742718d060a3c1384003a66e000a72fc6e32b0d21fe28a810090fb0e24b4146b580861ad2432c5c5255d1ad611692488c03109c210951521b112ce314851907fd11ce91f8480870f1464907400f896617441b286e909121a04239800f00120e1c432879f10c6231445c88af0c021ad2239c6810ba216ec25986e908e621fc43e87a311aa3b0a719c08b2625377e3488dbd8a2a1202596c289280d2ca69c980d2962707ac04f92ea8e730ccc356873895e30c8c9cd47f38a7e1fca1a5c1ef0a6654d444d851083c7078c75792d301d5078e1a58e3303be078c0e881d906920d14a5d434b8122077c3b581e30ec607440ec8349068a397c1a582b3055a3b3c28482b91d921d043958cb519420bdc5d6434b9bbe397c0e881d91b7a06b40ca8af11d9e397c048876b0ec60d241a58ec90e821cac5838b2d042e2c4a578cddf1cbe36f40ca81d103b206b404881df068e078c1a48345055e142415c8a2316520bd457854bb8542238c2844eaf9d5e3b22a37c5c50512084a757c4191d5d50462d68480a79b15d4a0842878d2e0a1a593c68101d22c9a9dac251044d06f640f8ae681b300ccb1b40d381a606f406c53678f06212c42688e1119a53cc37d46a9868204e43fb40b181622b842258ac08163112405846318d5218c439852d183aa0c7271cc581095e221c4504d298f0205cc29f8e38959314bc1f68ac895971b7416882d304f20c1a564c5831136144a101c20315a11d0e11682310df5080e3a18a470f0617ec1308963040628b40f5825714be02a404f8463279a49f2544c52b1001239638787ce90331df4b20422b808616e41df822a8e87098c567420384ae080a2c7c46b26ce4aea14fc329053d080e52f874315a607fc523826104c6258c56780a908c61df432086350406521440c8a8911962344464821511c2229c46b8ad10bf62b2416a835f05fa29d4acd88e50df21d4426887310a56151c2c78acc959320444158acd1a5256a23a1c74304c2258a3a1c2630f264a0c5658acf276a095c52f8ac90c822a243a18a4715a22afc3c185fb0cea49d6947939495932b3c523879314be085c0548641049e20744538ac925062b2a564cacf1bfa4b423a1d371159a07e456793b5019207fc1b082d50f260d145238ad10bf652c456486e302961d0c93a84e70c262acc041806f1ed51d0e5688acd0aee134428295271d120e243508a5f1ca21d0c32e80c5247e54e29dac46b25a34dc4566529d85ee4b52811c2fd10553c1e341830b04dd3a263208e838f12522423594ba9cef145c23d4e579e0e408a098c217026138feacb8b9c9b2f365c8088e279fbe10647fd4e17820239426edc1671b6b07cc9da4dab8dc614021b4c3690811369620f841d1fb903be07796069b2f365c20d842723c1365e8d384212311304e6cb841b1825365e8d18421230935d60f9956299171064a374c198b7a16e42df91fe9827109c8ee4b71890e12748004b15a53a108420c8fd696170bdca9748b795ce0bd4689468985ea2baa1a8c5a70b4618321a7cc8908f220aa19dc27705950bfe2e19690848b1e1c09d95bd2b7103b6a1481ac81d7304c7138b0b1aea02441a3833b06920d1458a8e3f057236ac17f8e571d06385c648828b29460d3c1a882450486204c413826d04de03b407586890d0a22da58acc131c4e4b446ed80e7162a0a241578e890d06304c71382ff1d06385c76c8daa962b4b446ed8c131c4e0d1c0e881d905fe395c0d68dab0522065458a4b0b96e22c2c6cb8e2696172dc472b92d11bb60d1c0e881d906960bfc5858daa96e32dc46098e2705ff0bfc72b4c139b6a3a0c6458e5696e338fc1a3834906960d146098c1905ba2dc2645c347069236746d28c8b1cee3a244408dda961706b40ca8b0aa8df0dc4480841b082e4032245c48b20c6466424991e4891756fc24f848b2321346e0f981f712d1181627b884f114e51bc42588e111221f8c17c81fb24e21e14aaf813b2b7237b4aba945d0b6e011468d42718ba60ae41178605117248c44108219001209c2b5bc20b01161e72b27c01b2c9d5ad62358be0990b117ca9a426b92b2256c1358956905b293c581810d17310a7e16d826b0e0a1ab4642882d053d3216417883719095ace23c80c52be949c6a4492712cb906c60c082010aae06c2b58c53711f9576eaed8164ad5f07f40d956ad8aae3a7ab55c7910aaa162a0c2c18903095a2628284ff07125a22b54c2050b19586639a93e52c315a26b448442ad4f043463a56a587125a32b51c5fb14915a8617e8810ad3f062c38c831cad3b23ec4288358834f0bac0d34e098bb63822b4dc5c10cf95a6666886f4ad2f07340d65695932e118c60056938b821b121bcc5c706f15a461e68378ad1f118c4fb55b58ebe1d74ada4185830a008ab46c4c9098e07743b684428e930b9c3a453e7a7ce0d5ab45d3fb06ad19661c5865908855a260ee84cead0f075c29453cb83164f2a388c7110e2a16c2b42c651100d5a0e05d8442abe3) (ReplayFast.packedGroup 6 0x5c8e31a902eada71524b69565b8c8207e4aa754b78c6a596a74cc5472711015e02b8e98a50b027c94253e58efa1ab4176873327ca52daae6c18b0e325732b90c54719095c7e4558851287d5c760618022ae3707140b457198a9253f2b8bc45f2ac123ce0fc88f2ae2b1a44aa692eea6af11ac0fc9356aa63115ca984e2b9c560e12b89cf6d23320ee48ea56078e1a1d02888c53b0c7e4442aa7c5472c0d5086a458e7e8bbf177ca10546389ae1b4c296846f28c622c2443c6f9095a221c46f486d8f0a07d4038886c9b3f13c42378d9e86d30da4aa740d986d20362388c3690e2106161b4818481db0da4076542986d250a293dc36924f531fe1b48c7ea7a30da49e851ed86d247b2b14c3692c51383e1b48e0e83470da40d1546786d2519a63cc36918f119361b4864ca51b0da4946522186d24882911c3692445008e1b480228b630da42d857118a765c42336c5f908b619b43aa86f2ae2318fc31a877d0e06444447c8730a8cb13aca32570f8d32145c2415083882a109c841468582761394657401f8d0a007ab19c5fb26cd0dfe073868306fd32be0f98caea35f07648d7449989fe0f9a0b5c4f102d5122624c8488a4e714ec93947378f021cda783c2931e0d49c60fd92709cef1e34b194e738d3239da68dc1fb1a350cee0a1833a87eb19541fa4dad9b5a39ca75acdad1d6936de6d68db69d6f36b475b40bd86d202f26a5c5791a9553de1a094f6ab6307d4ad8416b85e605aa00fc20d003d3d661b88f5899b7333466d474f83d21d3a0d3c1f3034d547617c951c9c7b0bcc71e553785d654da3a6c2fb0e9956b63c095ac9d43151c75053ed8f0a4fb292bc1e924ad587e0bd961eab671e1cad9570d8c023e8a07fc1b50366485407f93430e8d5abe2ac96aeae171184b77570980d6033a9ffc79127fd5c1e29988ceae0b0f44308570389d653f2a11c1ff28455b262fd8674aae713a4ab956bf815655eab5ec1fb2d7d569e0fb965ca99f397c28054bf85ee17ec9bf53b78e0a14ec1f693b6a9570bd4ad3487587da21d29acc6d326b14e76233917a9007117c2a493888f7b0b34165875d2dd905860f8806b02c1190e0fa84eb0b090fbe17e8dfa863b1d943ae96bd063905763c294aa80eb1a0c1d385d50b7e00ac1b1804304120a3c15c9643100a200c91c88670f7a209c45794eb297e01d46a7826f0c860fbc22680ab02ba054c0ba844e8d771a0c00286baa03307c49ce80ce9e9f18fc9bf4d458062351279ecc7508d626ea74ec03101d23516a678374920f40644838d452d910ec674e8f3d07620ed41d18f4ea3271e34abd518d8462405a79ec3b11e7a0ea47a043b187620f0c1de916889131274244918c890b126424b848523255c067e0914f032e40c2068c1ef0a92118404f80d08a4714a4291870d0acd5bfeada927eadfb38dc1a9537f8f164dfab7dc46308962582b7cd6f91e5a0ecc8a056f9874e0e9479b56f7a4c206b2b7ac1f32a8e39aab79c5bf06e95bc60388f02addf15044814dc18f1a370293ac64124ea596ab76c1cd251142f61df90bcadd71dfc2c055db8ad6043caed56e988de472625c81bf26b545f635591da9fdf47247f7917d082a3f7aadec70503f656f2b73c32526154d6619f878326b1572636995c911f95b960f9965cadc73f4cb718ff0a6b318fc9ac56e389223feab70d18729c312448e64dc19b8258ca9a7c1f529c110c62dc84310ba24d3a99fd33f1fd937462db8dd11175214e19782ed10a55b7e17782fb0a615b760fc93549a5b190469656db8f2e37ea888c879108a112c1f6911127415b6610a8568adaf0be4a9e532386564c8ab17d62f114134a61988d28adab1e04abd516f878245baa3fd47f05792c4e2318b12ada7027c705527387da49ca0d0c1ed02e60682b66c7030f021cd28e0d433256946be0ed8776874356841d083b7235d45de95585669fcf47047f396cd22ed5b4636b846b27e55b3e8e58493209d3f9e2068fe6ad9b10547eb4fe7884e3f9a968c275059a0b2c3b292d0ad9707cc17a965cac871754b2156c9a0ca124c8f356c78eca1d02b62c3a71fc135162688d44ad8702a4b60c1f901a94ee60fc93b90b055afe2298822a6bf1e0c05584570c7e17ec9af436d8276137c9ee436986da0da2b5ec1cb25115aee0ff8360a74f1e0c2fd891090eb4e9c43a88cead731aac7254d2d89e634b2b48c09f2451478e8f19195092247ca8b6d19d1e8e0ecc8b656418ca210f2b1bc4d129f9531635584f12989582692881ae9b3f1b4c17c946b1b3e1bdab03c45f0c6a208a41ac1f524ae20d466055bf85f60bdc55855bd864a23ca28ec7770a3a11caad4c275060d46068c091d70952413a8e7d0570926473a39bc3250e6d144e207851290db13cc2ff886c9e53151c2a08bf29c3f387c794841f1fad517627b813905ce5172acbc2f317153f563718fd4ab2b2f345dd83251815563e5cb84e917212da62748b6899af5604519811514f90ac615883068d3f1d6c34f4b69948e13dc5f84b35ac122da459a833119ad2da61918b68ab0f16743748d96a78f2f8c22a8c00a4bf1b6409d925f278d54e62699594aa5f1a4424043f5817e0fd2a79cc8708c2270aa63d4c723e952ee60382f31731411e37183029cfb1e4c73e5041a08e12648204ffd9ffa418c24e906c9ffb127c25491f896e32dc47fe84912011)) (q (ReplayFast.packedGroup 6 0x37e679e8c769bcf45241df8f2e9bc71a342d84de19bc2378c4ab811512a1378e087811312e937864b189bb021a25f26eec1d703ba040a6ecc7110801207e07c814c837b207ca9581bc8993488c26448af8c2e22ba6ebc6970505100631484008a4314848d74237846e0d6a293c7110a4d061e0c38dd38306008a6e6cfd12b4137260a181029b87119473b4dbf89ea119c6e04dbb8346037a6dcd71f29d136c699681008e2b0fc438a968708892c8e1a08139164536be275811305d61e3419695ca863b09d418e4da9a4de4e7c9ad47218ef61d4439086f49b4702f412a4d9b80aa01440f34d9983ae4a6c90a86550885364622989689b1f16dc9154d89905611fa6c2c5bf267935de14a940e913b12a444e92cb2de504b6010812c98f313dc3c29553249e5172607c5fb05f61be202bc1ff2665003e007805696d7003c60745df801e177a28ec00f0a3911ce00784729673003ca204287801e0a1a569c00f1bf12a5e0078e7894ef003c91f468d801e1a324f5c00f24951dde0078ed48ee7003c9664769801e498a34bc00f0d2d1d86007944a81f7003c07d4695801e31e205cc00f017115ee00793208aef003c9794575801e4bfa2b8c00f24d103ce00780f28ac3003c3bb41e7801e079a284c77b2b5511d608784f12aa910160f683232d164c921ccc00f00ae0e62017c5a90d2a4ec4169400f801e00bc20d84191b910ebe17c8474805f003c75c84271b71003e284802f1db61584a4c8dc3080a15c475d8e8d1d7215d475683af0b6e003a2bac561294e1da22b8c4050a1200bca4c87610ac21dcc33e8dc30ae215dc2ba86691dba1ba45b595c48aeb1014284802f29321d843b9867d0ae215d46b34405880a14222b9c26513d515862bd8509a5f23a9c73d4405a9b24be46d8428b954a2b4c1928a9683cb0f840f0c5db0c19076e2d2860c83a716fc80d402f805e07849a5923c805f074c01785710aea076c0f284ff1aaa5ba42ba857109fe35547688de10ae60ad49e08ebd092a2a9456882f7148d07960ed802f29fd07860e9876883b700bc28441d3a5f2074c753945f005e3af40ed92b92dd1076e14585750ae629d453c846f14ed074e753802f05664be4b748de11b2239840e981e503b606b46df80df1d620654b9d402f8ac210140f08b391b865cd414581d303b60abca89802f035a36bc72c8d851b111016b9a84051aee103c6c787690ae615dc6c68df1002a16b4200440583c22ce46e197350516074c0ed84050ac20abca2f802f1b7606b472e8d858462065457744fd80d626ea202c0310516101427e85710ae603a424988f110be1f7408f818f0abd15860e997350ac11da60e9856183b606b42b041e183c2074cb9a81db035a0abc2b0c40509fa1da43b085710ae615820f0c5c52e6a1da40ed82130026005c18f81e11af74eb43b7c25b262d07860e981db035a101427e87690ec215c42b981e10ac10c06131861283c307843b78e7f05a60c022d9c5a90d9515ee202857a8517375c6bd828b28be535c71d428b8516375c14492d31b4638a2145cd7b05121da40ed85730aee0c7c14585c525a6084c00a8017050a39fc2d68dcd1d1610042078eaa85171da40ed831f1af60a246cd92d3167200b46d48dc305165cd46c28ec51c423664745915906ce03a4105808b0b664de44784da985160a2431692d31d16109c76e4d9b8ed2076c18f8d7b1b9a361614485c9284135ee14597350aea15cc6c293c11af62ce414e8da90ae615d414597351b0a4f046bd8b39053a0a249698e59084e398a6c2cdd71c4a0a746e94d7b85121714145821300265cdc9ba973525a635ec6cd829d1cba361472c8da91cb65bb41b380e9092a16fc022837510aa5adc70a4d9b85120a2cb9a92d31bba366c2138de285170a2c284c1e503c215c42ba81d303b64be46aa85089baf0a2c1448dd905260a446f38e672572375a6f3cde71caa48f2733cb390b8209a40f0876f06060c1c1698263262d0c0636585a90602098c9434e5590ca39526ecd2f91d4e3982145ce6725725cf4146828b1bb15cf6144973d0b8a084c00b8e670ed2076c18f8e7f2572389414b8dd29ccf0a24b9e8e6705360a649a58dd89ccf5cf4144934b1bce0a5c733573d96720a6c14b973d005e399ab9ecb39052e0a6c7338b39051a0a5c144821505aa38943b781e105a21da40ed8693063e0a0280dc29520355cee06689509af75cec018802b1af55cee6ee80291b115ce62df82b90d755cde2ba85770bb60e72b74c1e503c2074c0ed96e88c1f1774307573590ca48f2b76cd85074e396a001c031000550ae14a942aadd314246c881571bc1530e17b94c29d4f15c42ba8d549d37229491296c09d0f04ec9a745b3808601142d944059d0e101420e84111d35101675384051d713a1ea6c96e91d0e10a46d756e9884610946e4564789d224caac2c54712054d361799646a63315549bb52078efe4c62512d34d144a0c94513475b91f2211447a88912dd11b6636c9584863b0bf418e9207059e1d6cb7652dd88964b725b5c57916d55cceb998a5f09ee30dab99c4e909d629a25b4d73316d22fc42758a50ae67293460184f117d95cc623c8c88ae5f1a0c2dd872b0c3e1af446a972d901a208440354d38b82534ab95c6412a9d3a662308e98ae531df431a8ec2a7ab13949ea57278f1219d2b92c0a926ad) (q (ReplayFast.packedGroup 6 0x59dab08c5fd0bf22f3238dc71b0121576e5678d612bb633e29eac78727a957f675593d0abe749640809324abb74f546a952fb802e4beaa62c275268911d60f484749d0f137c74353d585f24f526cfc7871b3d530e149972e8eb714dc3ad4e9d89263a72a32c1f528c949d62259274a8571deca6253bb83e6530a756c4a11d5939de1798e76a4cb11a49dd489d80622272122c2f9048939d6254942a8e2700e473a427d8e2609f2800c78320011c560f792648cab195438a53198f224c62ad8c7852c8d534e15294d2a70b115c9c24e0987aa3822ab1c5150b460ffc01085a50901024610a8090a9ff07a4aed4eaf8efa3abaa62c2e729892c9e24a8b269593112456454c389ae558a071c34101c552ee3c295b0a6d718fcb5e529b8f064daa8d5d6df297518c63c186308e731dec39c424589ca09121d7c4e5075d1a1e1948686a32b1b8c8d54e1b83f6386a820c3052c9e00d4983929b05a52d9ea7f854d16cd40fea2994ff16b53f8e17d89e69ad32c548cc90070836475224bc4971fc5126e6b4849b208135a68ca919b094e40fa20bc4171ad13266a618c9905ca33ea7f1c49d1fc557be8aa9139095240c2aaad0ff204a12a488f52df82e24b7a71ace351556317c1778bc89c6b38d417582e9149938d653d82f5172d220e71a888301dd16ae2d59554996310acb248582883f21541ba44179962105c20f55cb85f22bd2ae2c3f907f6169cad5c01b044d56965f88bc305f2291aad0c2f705ea29a2ab0c2f705ea2b122d5c5ab05ea0bec68755559792300c17c8a4c8817102c8fc552b8ef658627d6c2f319f5216617682eb15a118de42c86369963447487f84232231107e20f8fac993732c464d4a3197e228c45e1551381fa079aa63c2f5144a531a13ec27d2689443e22c9560a20f2bdc5ec8331177d3c9679284271e554416883910e973f2ebc5cf82e1177535a66b491049943328455854c785ea531c54f4f159e2a294a883d10706620c8c5de510f960e443c57a54ff8a9e154c6af53e784f60c6267bc1ed0f024f9a664cd5f19920c9467b54e38e8e581c2af54db8ef61ab437a54d9a446132a315c64d0c553d6e213840f1eb52bf657e833117f1535e58c8c57066231aaa63c3232269529e3bf962f0b053b1e76385608bc3194c2f0545f812a0feaa25cd9b044d510630485b0a84b1cac7b2542183da0d6aa07c68d27214f3617482f70a614e7e3868560805f04040178480a6f3048c0928022a28f454c7e08427227144ee254849522750d563c38354886310c48a34577883210847de4091812215da8dcd1d523a210448dc533d9cbe11e47285325ae62397a925d24b15420bdc55d507ba2823cb4118907aa0e341c41188f249bb3089c00d8dd8a643081406f52ff836606d40199428a5f3075404b9220a2df557c5e2516b88fe241a38cc7192b4915be059856e99432f3c1718ca09b9b085c2b44d758a92150457d480b9792300c5db8b010f0e57ba1d5cc0b14a62f3c5f98bf905f235d21d4c68d0d890e866e683a9074245ac1d591968753202c1d4916e9f6b5b7c7da82e905e22aba7dacfb50a614bce01b96629cc71b7c7314fb585f60bdc5374d699ad2446420d8fb48d0b29145e08be50d0a2f72966c34703cd3be679d8f2d1df2509478c52cb8d562f0a854c7630eea19f2301c5d30c0639ba769c75d1da50b4e16882d305420c1a851c2d12b520b4a7f5c4071fd510c61b29139215245448189155214610c4867529ba4420c12949ca4517ca0be45e044318c3e10c2937c5a10b521b12934cf4b1eee12447b3526385f60bd45a4524f89ee538a925c2fb05ea339291fc82b0a0148f61fe8408a26f0d3c6aa5115869216c475586972ba116ae2d58aaa9f5f3ebc88a4fbfa26e3efa915c6e302960b441508e5ea2c7458c8b35137882a44da8b1d143206a074c86a507fa0fe3ce41189162a36743dc7d5842721dd456651d8a4105da29428a4cb9d14a60bcc6055135944a28da76aceab059d3aee76a8ebaa17b266c0368bd6a0d313dc63a50639d560b4a315c62b0b61412e3bb9286a0372edc3828c04a00b1e0c37d50018f0a1dec6b84b099612287c08a8a549fc7126c8344eed8bb6568a2b8c3470ac215c47764fd18ee2077c2664f85ae263e147a583b51ec53e161de83c3230d3e0e3b2862b1d55053600d814c9eff29dc9764f3dab02335c5674f2f9b36088a788ceab0ac13ba67888ee9077e3f8a78ac2df17593c467e78fdb07663b9a776c7130b613b1e9e686df0b61398e1c785e891e707e447987511d8d326e64d8e631a1d3b7e0fa895c9dbb478437591dc9c433884782815b1ed93b6e7d994c69dab3e1476f815b1dd93b4624984a920013b1607d92ec9d7b3df47c484911f053aee7c28ee29d7358448254eb19efa3e1c2068f7e9d5b12a425391948937127c250849b23413aae37086dd0b613a3622f8e8c9d4f18a42b04e8d88c2547a745c4f12b8139ee7fe91989cf312a4253919e829b00840a64e7789e2044c0b34e67ac4e26ea731c2e715553986949811e9cbb46cca6d8f4b074a3d5272dd5fd1cb642f47884e5b874a0e9c78a4de7adf2379c89a4e59aaf23ec272ad0052be63f5a138c6eb0b6e09c271dc3e3098a0fa2218c4a90d0610c2714c78f23da1d02712c2990a6138860af815720c5148e291855e9c2b08a4a14922103cd) (ReplayFast.packedGroup 6 0x33ea9a0ca9f04c63ee48ac88e30f2a49340e69340a28f451c27884d917ed4d0615482caa64f1a34b49522b9e6210647964fe3a4560bd47f1522b92ba0bdc4b65119aac22a8a512cb3705f6289216cc2d914d9444e02c93d08c6f16f431b83749c534ae4714498f931e4e6c4cb4411a22644742089118953f545454f51358a6213a42788a7a953f098c12d8fb911c60d3cb3b4a25944a44d45588323153d2cde59b922aa64b10548894f159e4e05648124ca19942591c78a52dd97a2290c2788bd6a29b453427784ed14a145368a68202a32f0814b334397abea0e5a8a6c4f917e1451ead28a4909ae294283bc79724fd41c61c8805a9e4b2244aaf83e787060f9a38ad3c50e2932b6b0d8cad20e23c94213823120ed410622180c327593e563bb85b09f073aac168439790560e541cb85e305a12f4e32e8f82931b26342308bd29e8b58347ca8f6b076e3d127cac3c50772465a5d1cba31485329e17182fb194d3e0e06282549dc3254c4cd82f913152e8e5d182e717ad32b67c18ee1046608b47ca4abb995a080a543ca8705ca2aea813c0132cd53ede75582cc9f172ae42fd8aba9f073edc77182311f153b160f286129beb11e41f04a8b80d607c49af46bf85ca2a2a35cc6bf0b321ae26d5d5c3251e38126d2c4e915490b6616c8a5105b628f216cc2f305b1324eac7853099171d4c6494223869e088c23c82250292568a59ac64126812ccea89828485af5b7c17882d68d0b118c22f89c08aef383c21e42d3a64e06d20a1cc0308d6266a017d71f0c5a00d4342826501b6037412c802f060a0c1c15082ad264a050ca4c861303b601e47c180ed2cee3b14b3d8907166606260c4914682870c143428259005e0c1c15093250286369ca76875d28e200f4b3b4143860a1a14017830705420ab415b80dd04ca18b401a80791f0603b42bb94712cf61d7c0a1968325e62cd46d581891915050e342802f0aee5aa4a38875d0ef259ec01a80dd060e0ab403c80ed060a0a847c18259264a036c132862d05aa545401a805d07be11e4169814325f211f44838b332bb63694b5a958725b915de3428307060a0a8401795150aed36ae8a68cafa2ba10847e24c8ba2a240c48aa8df5219d15de12c93252ced10c6b2e835b1cca35ba0c4c577195e3f2a017c18907b200ba0c4c30705420c146d38dab29d900be183967f0d0a036c316802f03121e4498c80190e82110c9078408831300d418283070d0a01e406e82ad01da036c0c4814318c6409a0c4c035060a0c1c150868500f23e0c06e82ad01da0f741cf967f09a2036c132862d05aa008c813818911fe025c0998b3508624f3c6459040a79f099467d8bc3279e33e2820d5ef1f8615dc657c41b228510c602e8caf22c615dc2184b35a20a2cd4820922b279f17ec2ce522bad2a32fc1958d16a0835a3c2ce50278aca24027c1d61d1ba60c62017c68501ba0c1406d802f01f640e427f402f80f2037401a8023005e409c47f402f84b213fc0a5802f207134466888ce706662cea342c62d006a0b54041930700fa013c0258049060a0c1c820922b05420ab4108875d0eca1db47c18741279e4d1413394312e5e1a14a4c8ed28d0b4bec7bf890707d6020c02e83df0bd635a46aa96b5280e4d4459996fd1096213c404887904721a145bc844d28195cbe2928ed2ae3f0d241824497892e126a6eacce50bf6338a667c5a724792cce6678b331baa33f2b89cbd9177e0c945d84d11865e0cb45a94cf7866233da65dccbb06523442b47d105166a17ec59b4da5a2ba456c334914c99171454480c90119163692b1dc4632c75333e6678b32a80f28044b184e514113f667ec84610892276a7ecd40713c5275650a832513a936966d2919f08423f62b14c67d24fe580a6a6c44b2d1d3526b14867c93ff35344ff8a1508ae35224ffc45308d627fab7cc033035606a45b552dd9a82359431a92dcaddb10848f856e9889634f2b5eccf1183a3424acf8cbead6b5ad4b5e84d709ca2a92b5ecaaf09b233eab5acd03154e13c467a569789e22922564c70715915a5659b8b48ad170754b4b56879b7a1022b3bcd551ad159ce22c9672a49336442359248970f1db47c14a6d8a6229b42988b8705ce28eab24ce1709fd58461429483152d35c62b288009a9b28646b884551a994ce60189338aa2703e4a895039a4b20f4c7284cb585c632d2731ce63251929b617d8a6c9d735844b244eb19d623ae420a842720714e7e5c58dc1172d4b367a885ad1b7903f607e80f9259a0a02547c62707fd0b5e16b8a8e85b35b7c16c8baa9d4f1e4c9cf46278c4e3a9ab32c10d02cd11f628a847c93735994231844b137159964e1844d18d9598eb4a846108be2662ae7c1fd2665565e0b381f52b9d45667da91592b2e575617c95d4ab2f565c5e64d9192d636444b04a6d85ca29b27f4c421080e3fa2b08c5ff2c22344ab24d61117954fae3a993ea9fa33f447634f1186923c428a7d14f1fea0654828564785ea0b745485567aace3552b13d2ed120d552e2598560aa6715640da4cad85f60b8c6564f159e2a328245bd665161622daa98c1db2d251a263448d16a3cf1b5409c954a83b716a40ed448d891a479a5b1c325176d2d8651f832514a52cce5998b61064a2cfa5abc1d1035926065ab898108aa2d8a9e3d533278e54cca9896b4ac33383c221524ba496)))) (q (q (ReplayFast.packedGroup 6 0x2d049ac8b4693d700e44f554f3a9e62fdc26c8a50a9e7135cb4b54d7813e281aa6ad57f12953a561c784c682371d4c08d4d0b9a163a545a554cf82fa025a061c44108f2030a685c53d0aa6342a74ac53b168527be74a89eea3bf477cb8051d18a8638e2264c0f70991123e8e891d7091e472a749c0171cd339a42d48e928d331a6426354c5a7a6110aa4ec6d502725522a3ec34704fd51de69185fb1a494dde0e7924c9e3b1e449bb43a5874a3c72a30d03b20a60efc77e535f9a9a281c2268d3ea413135c4b240c780a6031a8efc19903363e028d7c013269145560929223259143ae63f83c6a0cb01ac9af48238ea6208a80fd01f22be419414890eaa12b42548ef82311ec9433e0ff80ec9d1b3a348189155052a433a868cc0b1806152c5825069a0d214c24f7d20908c6117c4f75033813e2bb274dce9b0af9407e80f829d052a434280fd01f052640ca873c7830ce5415e00a8212a03b1e1437b4f69960a027c4cd4d1d8b0e552a11dc30b0475336e6028bcf181636e45294c51a592409a58cccdb08be347221ecc5118ae0c8c58c40c3887e10f40618f689e8b29940358b7e9d1b3a3480e829d21cd3a36148829320ad27e674689f88f5f1ebc73743c783ae073c0d643bba65a39241ff43b59e8a0ed48d783bb078e3d028d7c3b5230a0ef47b04cc785860b1418b91af03cd2d4ea3e8cc72c462d4a663c333064e331a6c8c3831c092d4669d833316a12b066c88ac108ae2b82a1ec217135527e6b1d89f90896547a21cc43907c54006800877f0f1235ca32fc65f0ac14f4e05f971c96630c84598497b88a625ea9bdc6d51c453d261308306878751cc18243c1ade616fca1e43b587860ed41e08f48a59306ac0d481e6a543319c23189b6825b0054096527d9cbe410c728465f8122197a93dc78328ee401206fd27b01bd47ae5578aeb066228d2788d4cf060931d63d992a11e212cce53a8c5b1b7231d218bc1e7062e2cca8f1d3672dc946d64fa84631a71398e3b38e628e371c6c113519b9b46099a768ca7725e13356af4955e891b518460444878a9e15345834485890e121424684a31da11236242848d233532ee65d832f06423352763cec72cb92ace5598bd100d627b28d0d2591aa92d8e6028b631791122699681012369121e8f184892342121c8f551b5a68a0c6434c954ca31f17ec33851738bf649f288cc54129f9416e0358ddaa0870404996925489fb13f45c84fdf813e034a763d37b0ce12d569b2802e92ff26044bf845716a90a0e3b2876d0ee23b1a07ec0fd05053d5ea2187b317a53b46247918a9b6336c46ce44d388d6134c27589648d0b1a14a794d7d9a9a35f275ec2f714691c5e38b94c494e714c453982f918b138feab08cf105f6446264bd2c91e9610a4773421b8436463c82d849120851c467ab91b522e60ecc8d245298e2214a2518cb2d1c7e14c238ccebd1da2325c7ef427b993228c20c5c18b2d3e09ec38c526995ea027c4c5516d8f0a52743c286f2a18b02a49e94fc3a51a1d021ccc00f03ce0e6405f80229de342bcaa290c49cab1514a7e4ad195a22a941768a74965739747748429084e45b2460ce5511823bc41dd8ee691830ef41e38fda872f49a41cf8fb911822cac3ca927f1d220e5c7e1526991822cac3ca867d0c9e3b4c93f92691f72098c92552699f72230459583e909f60f8c1ce801300364f447e1c26311c53ef63bd9582995b09e47db48c184c63ee446088e3105614041e886090c0e19e42048b2b118224042c4915911c60cec3ca834910563dfc1328ee1051241d46568fc31b2e2d84a6b8d99035a0a9c16581dd08863ef4a6a9269019a5b82a6ac421084e180489c90af22fe1a0ca6a4fbd9f7a1244ac38ffe9f7b544c7de5587892210647f84fc385120acc15482cb03ba110c7e195872b1e3d2c0669186ab1f106c8e6849320a9561e21084270c0244e4857903b22fe1a2c18580e71db13f0e7e195131fc63ffc2498f86aa273f4c7738f8f1f363e8c226822d06162eca7f1c4191fe2124c7c04ee19fc63b82a6bd15911c60cec83a8cad041e04a4a6b8eff1dc244147e180cd2bdd53b625f851c974b080c5d282e717e1535e77f822d202d531e00e80c72a2544ae5e4832f180937463408dd08e5f1cbc899872d225532463bf962f2dd50b7616e82f505c6324216eca9305ba2a0a786cf75045e3c32a06c06d14813d1e2138f469a233444a6b54078a8e529a9e7c09307fd4d0622e8459132d2cae13188c116563ee26a4c78f1a914be60ee92f8a41f5124996920ea5a33f1c7de9143085244fa656c8e325a24562595c8e3105613fa2b8c5710eca5122536c1eb12d1252e0fc81ef12a10b6646e86f285af0b6416b8a6c918323044a58cac91832304595825b04462dc426a514784b611e2595c94b07d22cac656c3e904c6096c471924b069e13547a24b2b91822cac65692dc96e3252c1f44b61a51a422a54fcb611481252e9a08e0d153e1e549a893412be2021492681d1039a072c2c5867904c6096c1328fb911c641d41a78d3325e210246b484b309aa5ad48a382f505ee28d418f8e291296531c9938b711f794f165f48a4709ca2fc29a0d51526814e6e430801708e54d06131825b1f724d0423c83e10762492a9a0c263153e3ee483a825b11c60d3c3ca924d039a0b2c9a0916aa0eb569483a8aa505f6) (ReplayFast.packedGroup 6 0x18acb2783faa86338348f6908b0f1e50ec15785ad231a18243039283072e096cae2862aa31b38a470691ed2116098ca18825b275a5a44b3982ff23195a461ea918cad1f1e1c37a567783ee033a714ce291c1b37a47065673872e0abc1834e0d9c1a1e3c94195992c8f0fe42044e0d9c1a0f1c2e2865126c2110a706ce0d0b8a2194abe55df84c60c1aabec2652636548e0418396aa1b1e3c33e4de38b6617246f154e7936a54344ae528d8e8e1d142d985c92519382631f8e08985b18fc3208c2c998f4bb424240fd998e03f2160c5a50b420b029fec0310b7e4ff2a1fc035280544de02f8e2a8ebf1d7c89b5383951633aa6e1c4f51b854dde234888ea6e70994041535ba0fa569a903c3ed2709071e3bf9207038e4f7a99fc8a5038a4e0a730c68301ce39820e3c1c5037e071c0a846e58f320d1434688012d3619f41d486cb0c0e1cec2b096a10dc94a7e0f984e50da60be471144e38276138c94f51e38efa18d4ae1513789f60e24ada937708853b5e31f844b2e4522d67b284a91df9225e17c91e2911f07c403684f90f0e0be4aef957a83871b4c381846f28d6223c4488897116a070c9ad4e09815607c422582f92a42380e817884f0fa221e4a7380d4939f1e24229937325351d7e1c4875f0eda13ec4e746058c0a50fa6d8cd3129fa338a6d3cda70f1255f26d3cc010f06300a609c4f703ea4cfc0b246df9fba0ef477940b981720e4e1ea8ed71c120e4c6d340b981725264b178fb8898f42146099088829b099405882f52a4502e6b23949901ba036c4808409098e02e49d9814c84bb0b3434985b0829b170416a82650c26076c1a894b30c1a571cb0c8e0107fa36c42ec86df070e079c0a685611f6e1cf470140b98b82102448082d504ca0974a21900b06a2238cae3931701723eda263c2592932591c6b482d5098e59cc89b826111c559ce9d982d529324aaca3888e30eba0d3c166916ba2d641d2263d3b305aa591c26392ab28e2238c8ac875d054e0b32b35d68d1aa9131e26382650bb2599e2e2860c898f5264204826503b6240472396471ad2131c6aa564784ca0f74309563b8c3e08fab17c261005d480e0fa81630fc6228c2c096eb0f1230228e0d1c12549387e70f92029b6303ec6ef4d899b1236c2a0cc2952831576e0eb95daac5b07ac04f819eac47103c8444f8d884e3e327b5c5051ed5586e31a8aeaac2f17f46b9469f8eba1a7a9fbc64127ed55b60fe81b3024604940d151f18c6a47e439691f0a8ef1e447e152238722488aa2fc1fd2ded488e911956ca72313fcb0b8504a6fb06547ee5235a46a4df2977cc770c6a31ea7dfc1db2721068e0d192c89eb331ac31a8c669a233fbc7df829d1d6132de3a886f4889334fc2248d5a96631c3c3c88740887b3444977843d196e0cb45984f3f9eb23cfa72bce5716094a2e5d09004a37710548dd5123a516448ca3b4e179c2e49729b3c059004547ee88e85c79ec608cc8ee437d8b8e0df28d2c2650c2516ce2d085b2a33b0fdc2af51658506133a3e2c7c50231456e14a9164983330648ad91a50b76468a8adc5b50b6e469a782cf77053a3c128a5d14b208932de65b8b3a84fb491c13e514b853a469a238c02b08e1402e28d945e9f7f3efc8a547a98b7e1ea2214c4291fb6403c211900a885310a48d1842523f510a621484272339417eb39905ea0fb17e49b3427d84fa16c26eaceb91ba93cce8ad8f33046241f2b06cbd50c6a2f62afac76b0e8153d63f18891275653d4aaf4edf9a363b7aad2cd1b2b4a07c44f155ef980218d460255e9933218d44ce55db83ba040c9e954d5a9aa55fc5264a6d83d229b2093d6f9024d37d69d98df4aba347b4905439d8bc60e72a1ec67b0c4d272e4e5943d132d569668d8edf15551f960f8806b04721f940b455a388323bca7c6cf8d1f9153ce43187d6a8fb3fe482a819522a53db67b6909b046247d2a29d0b901163f7279fcf4b1e7e1054773518d878e4b62837c1f303ee258a76fc1f91dbd375ea3e8dd6a02b405414a906ea0270a4c14e90129f1b3b941188f8c9fa33bfc8c6821a9c6f38dc5134d7d93fe1aac6be469985061a647e853c5a9e64f12895c1dd1a6540fe3bd87309ba71dec8964d3da2562e5a294d26f1bde14a20b7c1f702de033a5b3c3191c92374a502d03f28a62d9a4fbc9f7140a113469e49f7889211844fb4cb183f232c26eec2551bba368aacbc38b2c31561e0499618aa270f8c23c8396a7770f1ca674ccd845e544a24bc4d1092d2c666668b1885470a8ca6f4fe983025aba20ec41d1fd13a5617c93ba8dbf1b7c74a50018af24002753c3451d4d55063c496d0a7cb1decaa04e2b86ca38aa336c7830cd944b6272912ca02f0cbc9f2437f852a0dfa35dc5bf0d753b6e16a8eda9caf2ff42998c02871b0e34a6249819cae086c117901692ff1e14acb497b930225fc235898112f625faac1d42903654ebe1a493aea3bf0e241f1514fa3be453aab0c0f1099d553692e84feaa9708040765549865e43e2aa2cc03174e0b9c526551f88c258b289ac15b02be3bf24a5c1f5129541a689a906914e9544e3758d8ea73f16a436e95d09393326c23089c885a707fc16942838eba0a0a71ace3508c257da98ac3df07d2013c98a535994722e0c17c8b7280eb08b403a4c93a2b2324c9cf4b418a925a420f2c1e507d12cbe5978b43167a)) (q (ReplayFast.packedGroup 6 0x2a4a1fac5e905aa238c1fa882b04ca22dc05c833f0cce1e0c2fd82fb05ee56fc75a8aa70e0a1b4c33590752d6a1aaca77466b85ee0bec31f86411c7e2f4c52c46678bd20fd4344825904ca22dc3be85e911c6456403d82d5067601e4011961d07ea20ac06e828b0cd6340c60e86410cce2cdc07692ff25e214ac83a96b50c6a0dac2d585571a1211bc47e90972ca22262333c265116e19ac60e864100f601e406e8667103214ac2a992ff1691199e16a88e31056340c2b6870504ca22dc3be91590676008c06e80db11f223bc453883729021b441668269256a49ac1898b491a1206e4333466b8e0a099445b877d0bd20b54471882b05ea56841928ad90c8215b433588ef11f620dca4088510da20d6416681b927b52ad62a688188ddf154c40c466b8bd20bd406e80790cd614ac97f8a350aa241d2335c265116e0c9440c45e991c6456403d82d5067601e4011961d07ea17a46058bbb04b22f3413288b70efa29440f9832506b2211c41b884f114e0b54471882b17ee15b406e80db26b21904a4086d1059a09a48e0926b160a2ff4333d4cf25fe155c1f9852b1a9616aa2f4c07b05aa238c8ac833b00f2008c1fa882b04ca22dc06e87830bd22f145e7856d0da60964b0e9359175e19043829481118e23bc31a86670cde441437592ff0a5640fa333c7050f06520446388ef0cde1bac39945e984ca22dc3c1807b05aa238c8ac833b00f2008c1fa882b05f229242b686d30a73294c8ac8265116e238c06e82592c3a4d6454f8a3f0c82520442388ef15e2287497f852b10310fd68ac88e305aa0fd42d685a519590fd68ac82d5003209940d480db04aa01ec471833b00f2008c6ff882b116e02e41088b8707d617a43688eab03c2505c1fa83f70a5648dc83a859d031214e4867844b0cce19ac2fd8bb317ba2f7c19f8fc28a73099445b85391c7e08bc2fd80e52b425af229cc265116e4d643208cc90dde2ad417c8b2f178a2ebc29c8bc6956b291451f8ab51495332698196bc8bd3456410882d50352238c16682a9054e1d1c2f49477233a16c22f4c2d511c60b3441585e907a64bcc8b5428b84f24e7a0a6c18900ba43740a6910319920a2c0fa94570af9440e6cb96e31de2440c24884272399440e86c918721db1cac56450dd84ca2a7c9018b62a12f08bc84b50cf84ca22dc2258e3f17c934964838d248c1f17143074dd78eba0b146eb502987da4e14947929a9f53119c7d44539867e14e47e1c7070ad657227d6c4691ec13ea63c284f300de4d54a364f9588c24a8a4c7c9fd1fb20bdc4c74b87a5f22e1c1684d858952361277fc4a9073e361277ed0272759393e2e293169c774c6c1cb46b5877a1ad2097c67929890386070812e9c1b46bc9d6460b8b8a182a292c0b90a4937760ac849f077a000a6ddc5c519a7176cb824c5ba1da18047d44b2996520ccc1988b8a96532bbc1978af495a3170437e96929593528c18583399026210c19c4859951e0084239469f9652569a2bac36909950e2e096909886d306a4b5d915884374e2c96241d995a2076442c8fac83b314c417c8c5a83535aeca8a93710e3a063c14481a90716156410d82b503b2132c4719075056e49749958d5506d244f48c590dd01de20944208339061642ca1b4c48b08325b3a0ecc38b0352086c15a873b0e7a016ca8a93710a0a13fc92e81d906d21ecc2ba83e283b306a40ec4369a6e20e2c27f81a904360ad439d873d041e1a7c1b48561097e377234fc05b2d764dc427f85050352083ca8a869f1c1a3524133469f872e099c0fe9099244603b210dc21b099754547dc438fad16132a10dc38b0ab204040d4805b2d7654549b888e30b5641d413a82110552078410d89070a0a13fcb24903910560e3c0a5963f1dfe11e47e1823304b21de476f8d970dd62ff45dd8be502f22b221c5c1b5035306a43a382ab282e485c16796bb2a2a238c20b41a9824a0e2c2d68cd3035606a4091805b2d7654549b88d490d3e141427f8e4f1b7638ec159826718fe346a727d0391ab91a7e2d38efd0d3e0f7c027802307ea393c92c8d5c871706ac0d485590246016ca8a93711f2a40a41c5869f89ce078ca808694871740a42ac951500b60f7c84583f907120e2c10882b3054e4fa42d8869f1f85422ea8a8408a0534dc402d95150ab23e5428283d3081215641ff83f90126110c15996249f2b3bf428284ff07c60e24b234efd87d23b562738d68876b0ed49254e0d83fa01ec03c80ec9a371d1c96492132be92d5e77e8eeb1eca22047b1462b81aa5b04ad243c39a360d6a0f0c75d2d8d016e2e295150c563834a9983c700b6445c1a881db2c32591a02dc62b0786078402d43c39c1a18ac9a4801703c20f0a0ecc1d916ad0f0eb4595332a2a18ac9b886130c1a076c2ec8481099e13fc0f2405b9c1a5a2ca9995150c564dc438e818f0512083c02d82a902020a84b5d83510c1a4c5c7c185d911c6133c27f8d552252440c89093fd2051016e3159317036a5a2c1e3862b00b6433c07681d11c520ad41e1860c9c531cf439d87770c19383695c862b26962194b1296bb024600e498b919b01724ae49a587470356048c01c8dba8dfb1cf439d868d1f2918aea8a8e291c1a47b484586090c0e098c31585b10dfa1a4c9a4938d00265a2c1838ed504520e5a315d18d0f1e38348f686090c0e4a0c13285ad2862) (q (ReplayFast.packedGroup 6 0x22741cf83a30102013c85f4a7f84e6328c150828914fe3f747d380e706164bac414885d1dfe2d5253fc11f21c2106c872411f832a00b4073868306164a5c08f42738542328c157828918b6039c6818a7f21924044185802d032a047c3ea880d104209cc9704a7f94fe42ec2138fa094ff389c073802d032a528c53f811e9a073f348a2842722cd332634180310f520e7c5aa43458b7e039c3418e40831b00d4150967f005e0d145aa826106ba0f64b2792fb16d610246cc83bb031a146c4804cb7806a013ca528cb580f201f2656cf3b1e5a227478c47a98f525bca4bcd36f12f10f162db83c4844b09041124ca3aa2a328c1568f87055a328c631d045083641521e2c72d0946318a1dbd461256e51841e283b69947328c21382ad194610647c04ca3855a328ca8a8f7c99470ab4a8a84212075201e40688210d06201a64cd6391159318e35e932911e12f7e94a81e4976711e49d683e2975b0beca2a4b37a9d2228c47084f70f0a501436a874323892cbe463891fa53220bc48f4b298c82093a56fc7832d912b6696983e28e971d2c65b4abbaac6218400a801725990476073868302392ade2ac810095270ef40ac8e9c94db06c4a0e476b8ed610847f5476ba3763fda35ac02b0d691b7636e9620862f1dac18b473f8f221cfa401c543100529663b68dd680a301449da436985aa0da20c1c18327cd28d6ad289eb8af23b7a47fc1ef14d923f605c808287574f141d548fb83f25502218d2d5086123be2689566919f53b47bf481d884e563a34dc4271fc50e36009838c8777491c1dd43178d360c5a0c5cca30315206e55d8c989033227c94c88ab06861fdc1278133283d1cfe386873e900707d427596ea886b02ac0b983ed2c5a1fac4398895086a1d4c46747fda67e5142397c3ff2b0e0fe2224c44908be5ba2394c7830efa34ea37fc1e903d607b44ae46e196522f3c5ce832d160d1a5e03c80808d13035c9719726876f3c0c1db8efa8cd72adc4af846b157118ae0fc93d90c55199ea1e83508cbf0a2418345e9a0da3aa47c4456f808a52a4a4b41af83ae073c0d7456da6e21b222b5d3ad072d14e60a382ca830b061418c450fa62e0d447db43f5ab962c121a4c34914a62eb41738c0a86930d2465a8aea86930bec1728a90868f43bc866828f22890b1e1a2834901d6238c6c941d58e5e43e4879872921ed06a611887fd1cdd06161a381cb03ae05fc4f5414d854e537a095d191234e125482240fd8b56117c45b40f38d0238aa076c5bf0d7903969be904480f358bc03c40dd8d2e03f206dcfaf223a4c947d8407980f2132a04ac54106d501ee03d959d15dd01ee08695e480f3098416a80dd01b601e403d82652966238c45b915905120fd410a80f3061204ac04a80e505f6061471f8259051630749d884790ad2179440e9467108a00840ea8d030276061c5a494290aea4bfc0f3926f1a2e14ac07690752d6a4bb4163877d020a5ac4a8a8d090aae05320c3c1e92ba503960958265116e025455780db07ea08548ac88e305aa09641458a5927621684acb8e3f0ad24a64463844b25350256095807b00f2036c06e83f5042a238ca5982f705ea025451a942903ce488404b83eb030e2b7c1f990cf1c7e039412c8a68830f141c1fa818504b257120c2c0db00f20fd47a1967d0885025609582f705ea01ec03c80db01ba0b54a5988e304ca22dc8ac83f501e6061c56c856d0f160cfc578884f108e211404a80232442519c63186d10eba1b8456f93b10e0e22cc31f8ac5288611041e983eb249a5c1c2d5409584ca22dc03d807901b603741fa80f315e22134466884f108a211c191812b05ee0bd416a94b311c645640c38ad90f16025456f818505ea099445b878b05ee025c1f988031c7e433c2d5863f0ce64c64b0d4095906e15b419f88e30e0e49ac134809525f20fac2879074812b238ca5982d503ce0b3c04a86d1018622cc31f8e3e830f1b8c92e814b28ce09a40f388ff02da50a456f81a9146904ae03d807901b60374079915904ca22dc47194b305aa04ac520818714921b8c92e814b28ce09a40f388ff02da50a45258a1d03531c1c1918af128660c4a0c3c25902562944369856d04ca22dc3c18a4100f601e406d80dd07ea03cc10a915911c60b541459359276216842f2959728ce291429c856903524a6450e884715e104ae03d807901b603741fa80f3067e08548ac8265116e238ca5982d5030e2f343c1825905164d649d884790b42169c2f2959728ce2f040598569103622440ea8bc509ca1b4c09d946b0ade11b437f87050e0e197c5e78bc703521e440c2812b15ea16ac29594ca83ab564c70b418780f601e406d80dd07ea03cc19f8265116e238c16a82f90f16061c0b681d5030a50a45fe8b050ad61c1c1918af11096211c4488837062609a492e82cf17ee1b44370813b11664ec431f8be528860e0c9e284ba830f07cc17c80db01ba52cc0f3813304ca22dc3c5807b00f2036c06e83f501e608548ac88e305aa0964145935927621684acb8be50ad2207494c93c3108e05c41ac8b05064a15d460540f381e6061c5dd8baf05f228fa0c3d15911c652cc0c381e72c3a4882079d15911c652cc33382750bd2008c07980fb030637222f4d1592c3a238a1fad15911c60b5403c807b0676008cb0e85e907ea199e33382f505f632fa333ca9d05ee) (ReplayFast.packedGroup 6 0x3e7c996823f0906185c7768fd4809f003496991431f96106c8a94029a00e06548ae400d85120abc651824701ce023c1a285cf03260c3c01481950656506441487db120a00346f58d02801b0d14014811d001a0ab40724029823a00340c985cf1946023c014824701ce0a24106951522e236ec8cc8159120a327c3eb82b70f6e1ecc7ee90890086013c8c380cd00e50836a8a808f008a0d9408e800d194600a412380e7041a3f74a29879d0f82461c06680a0861f545408e800d0b9e0d146518247055a0a240728198809f0e7c01e811d001a064c047804f230e3e141d68dbb22e1066632590b8823b0d142e781930b8a00341448ca3048e023c0148087074e0ee41cf86110bb646b2043c4a90b7e391203ec39f0c2500360c985c5048e173c3418345041a328c14485bb0e5601f4330808711aa545400683630e3e0e7c3178c98801b091c1a28ca30b9e064c2e2807d0cc200347cd8421215d021e1448ca3048e0d142e781930b8a01f4330800d011e16ec395811d005217ac34180e7041a0b5435e86b709521e0ca8a86130c1a0d4498b839f0b9a176c0cc8dad061e021c30c86650c7e42347159168861f16ec187861b06fd021e0cc85bb0d0608341808d4f104e167c30e90ab008a08341808d4f1052219c3d58385292a021c21786d307fa39b4a3c430186821b54a3c419986ca42aa006c5bb0616187ca0c8825245a58ec006860d0b9a0dfa03ec5cf068a091c144807d0c3e201c392407d8512328c12385cf068a1cac0c986832a2a01f4254871f01da0e7c46a88211aee0adc180830480fb03ac1448ca3048e023c01483450b9e06642dd82af216a3e6c4408415062a42c4856851500fa157c2b285872c4a078442c407d8a2a064c156968b078e01f40f3858900b61572219c265149d0c36395864a83331cac2dd84a7033239820c9c2470b9e0d14651808f055e0a24a8a8c1908fa064c258830d023e42e2186c47d0512328c123808f068a173ca8a82af183212c48d18e4123320ab473c812b061a45c40578408861b0a2460c81930962514c24a91a31c823a1474081950052039c1068365008a15bc3d587a10f4e20a443187d91aee506474b8117230e1b640a0830d08660554a6e44b18326065407384a926720f161df859c83271a0c01480e7201e3f7425483bf078a4ce41ba84b1032621543938b9b1d3911f615795151832091c2e78683068a023c0278ca305121cac23e831511821c7c7eb8e411fb50c563958195062a2b2473a84a1216511f61a285cf0e5654540478247009e328c144847d0a3e06545648e75216d147e39586831fb61c7c1dc957688fb0d142e7872b055e545460c82470d06023c651828908fa12c47cd830b0c3e201c71788bf024219a413944b1877e1c7a23ec72b0052039c0ca8881062a2b2473a84a7216242d423e8415215911f6341820d0a2a02bc28f87a9096211f423d80210b5a0ffa3d4c5d106ca15bca4b808710c622bc1ff40af897a02ba392c8bf0241173ea8a82af1b2d108e1188d8e868b54540c441d3a28605641de9162808312a41b186830052039c106889d03a636148d487a902aa056442a877b104201046bb941902e2352a150c4dd1fd9023e1508345009e023c01e922a868b0a84047803d1946091c02782af068a173c7a64345807a0a241a284a92986106478943458d06039c787830b1db23b9a150c04f1e2e0abc0278f771946023c01e8f4b0952091c79c8289023e3bca047c247009e328c157839f011e3ddc79c8f1706165064414885d1b0a54547a5408faa2a0abc02783451e7616ec12386831b060e7c65182a1055a0a2416a8f2d195a3be46c281d308461c7c0c7885510be216c42b81e91e6a1c7439288210fba23146bb808f056e17ac182925309a245da1a2c39f048e013c6518289068a1a0c395871f2a2a3b9c0ca8ac91e1d1c7e01884a90f51192e1858e2e868b013c15783448b9f10647b243459dea54542138f4c862b00b40ca8e60848f0a8412383152a2a438218ac2a1048e5454b8642478542091c872841b1f4d091e3008cc8815f11f40109680811f12a434180ed0e3e52843bd88211aee1b540e98139113a07a4a0c8171068a0d8c0478f371be602bc0b483150fbe375ca5a408f913a074c0f48821283205c46bb868301ce0834254803106c6241405783150c3e22b40208d4b0b9e53da020c041011e1e72057c6d5068204e4073820d00620d8c41d883d107220c447081c911865444aa980af0b9e198c30c82470c950476250815900520472717ce2f28313a764109418868b12a41a24e739ce606640ca900c9ce73f2c0cb91609c83039ca574e27a1aa06547d34dd78b9e5202246c48d17b113362668d549a07340c7e24dc98e32065489d90369b3339cc4834d9384aa099a0d6c1ff0359352e35488e92aa5340e804872b200d29fe0178261010615ee65b83de8a3f45c485590ed1f9d09ce7e98195227106360f68e1282f7126c7568497094a47ca027d515009d01f60bd851f28224852027c409031a00d465182af055a013cb17890704e600bc03e964f25f60d742bd851f28220ffa139c0eb093e078a027c18904e6328c1508289009e29fca6186011f46332620c8fa494ff1cac53f8f9b19923e6253fc72b0b7600b40ca8e610c01013e139818d006a328c1508a7f214a431c85c8f9f032a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213c45381f3075e5c8461c43af84b21e7413287b914be0bd461a96e5109e229c6e18c1f03e6006461b9733139e0ebc3db8c288f772b34b538b5a8f7309645bc47b790fa30c23d4c77d28d11e9e63b8e1d1ac10bbe03882ef2cc91e8619392de8f3b098412c8c1a8eef13eca3847758a6228ec5c5929f17251dce09981e68ee32f346e08c028ad7146c6268fb9189a15ac2ce822f0ed31da420d842721251da67cb84191f2518660eb900b1c0216b4b0c456b989a131c117859c8a3700bc130808307b22404017835d0a3600d430c451b805e020c1e9856b06be593c0eb843f0886146c3b6862e8ec70434b3281e90fc1046608c8de28dfb046437e472d82322b42393c1191c511c9608c939a8e3f0464ab640dd823203720d1c1190345049e08c81268dff0464a2546df8232455236cc1191da11af608c8c508d3b046468e469582324b22346c119119d199e08c9326873304641cc464d82323dfa325c1192df118be08c8a8e8c4f046431343a982320ea2312c1191e5d187608c8d9a8c37046470a400f8232003a30cc11916d5177e08c85de8a3b046428e4473823211ca2f0c11916710a1e08c82868b9f046456945cd823229da2cfc1190d19166608c87768b2f04643b940fb823203ea2b9c1190d29158608c856083cf04640f3456b823200bc1ae856b006a2daa2b5c08307b22404805840884a7094c64e451f88d6594a266ce4318e912ce9a492d3002615aa258c2690d42129e08282ae841b129410644838232520c53b447d8232584401094c6884b07c49f143cf83ee18fc0558e032b4d0f3630a93a516e50ee689a8f5e875b57f4471437f85220a4c2f4437b9baa3ae45df43678ae62c621a2c1e92ab10c5636086c30b610c3e3508e7c858f127424f85e8847f1a446f84001800208fa160c00d0582084a157c00d05690ab6006938c851f1944a219040848f40d481884211ef5083625185e88413170c43041e384c6306a0efc1f12a8e4db20e9ccfd0c6a33e20e8c53d10e906a62e981a8837b080c50e819b822a28ea08cc19b0231064e6da8e6a8233064c1bd8118833706f40cd90a8837b046401b8624833704640c98de88333326c4e4845f04ca06f20c9c1190eea1d8c0c983cd079e205a0c9c77502321d8c0cc819307ae205a0c9c19303be1dc426681e2833304641ed90a900f235fa0c9c7630232074492683d70eea19f41ec8624823f1bfc8788e36823b1b5480e41199b9e0b1a08bc0e7022d03ae39d873d012103363268653273e1782047c78b284101f614794a080e70034969404f9ce640d47c3819b20cd00a60068d8d002e39fa012ca2115de01ac4ba4009801a4b4c004802910ca013c0da8025233e450c8d3874722961cb45924025801a4b4c00490b910ca013c0da91431fba03ac9ba8f4b019a00a49a48025002617146bd8f4900e64224870804301ce0a44577892b12ea5adc03587d5022d013e004800d25a603ac1068009001a4b4c43291432296469c7ee80cd00524d24012801700264dd485c9453009e438408f93630331013e85c820b2286452c7a58e692112010c821919102560d9c0748dca80130334014800d2692005c00a886526ea00246ca8ef31e2e3ce42128f71009e3ddc78285bf0952047c7908f5b14b212cc33387731ea201f499d8f66809f002400693751de610947b88d95041900260048dbb001a4d2400b804f14b2523400a85c51e920394131825706be0d740ed9669152e037499695ff151e15da027c00d009e021c2e2860d001a4d240098d7b06a2076c00a92d3060651cc0ee959724790026006949b0012064c7df4009801a047404780cd25a621947fe811900120564874901f23f2047c863411983a64572004c8651ffa003408e80cd00524d2401285c5001216fc08c829d0bb23604001400998b643248fc83bd001104760478247001a526c06680292692009408e807323f23afc003411d801a4d2400b8a5902330334254808f048e0034432949b06c600a49a48025002a4b4c08c909b218e4574104804301160a746e58e1f1fce03a43338f5123c904662df86a11bba2a4c14e91571a2204747e3408f848e00349ba949b019a00a49a4802525a6401c36f8159093e3f2c7cf80091f4e01cc80885bf053a3772039c00d2692005c52c85c5011e39fca698f492caa2394974876903ae364a004c0e7052204646a287d50b2e1664b96400782b20ef424f82ad00e6001c00487c501410ab63dd87b90fb21f0cb3c8118848f00349a480130b8a35ea08ec6671ea103360068865019900a64328029001a03367c392d318c500a601480cc809f577c3094029801a171443280292692004c6bd804f1b76005c9699375010e189430680e506be1ddc7398f490d42063c181927d2e1e37246f0820300d601ea072c00d060d021e00695de809f00349ba811c805300349a4802525a621949ba8029009e09a406686a1010e074c08e4087852a065407286df010d0336066800d1ce6526c106c5c5041a38a499a420d801a526c0c9c6790cf6503a08ed3311e71013e0278e27001a526c9a480170b8a39cc04780cda2ce0654808408f94b21a4ca69873d0e761584326904a809f00a40069349002e004c96988650b8a4dd4250804f032a039414e8e271de61b7c45485bf1cd2056442a9311220220340058fff24ce495434e82c30612) (ReplayFast.packedGroup 6 0x580a60cc079255130562e285990c19120e26d8503224d1206241848081f7563407d4b5189ea119c0f1954292f7141489348f18f025a74b6642278b52169411390628e6b1decac887348487090c0e447f592f6043c56040498092020235ec73d1bdd1ad635a88a887372d442984053a92616a41cd8e0700a61af225ec03911e10e5644887f4831712f493393c12b6e36741ca83f103151ad642f87bf0d6923c60068df68f5f1ebc4784bdd8b8a4d82040ccb501011a5e01a804da60e013434b43b99ebe0ee478a4b9b8ce24b8c7ef4b938d924d8c2f44b8791f652225bcc299052e17a2560d24915812afe4b18acf154a532455f439b87a20e6a5b5c28906052d6eac08b39810a091a270c1f509c21e142c288a31122557c3f186d327560ecca5c4b238f0e1e046b94b19abba57e2587cc4d1bd61f5e565839f0fad286622e845b14312b4e2ff96f095a331dc6308a7d1d2a31f2566cf29180a15345f6498da6822632565c3cb00792a5e800858495275bec561844d12d52a3e006934894ef29f431a8a808db3294c31a8a4e8d1307e434446279f0240ec21390548c3740947bc84212059170e0ff8c6e8ae30a243648b2d010a17a22adc7ad29f50afe10b88eb0eaa0afa247c683052a46a2239c5e700b2186a1d8c2f319e10ea6adf8a5305f22f3a0a3c14704ca0ea4a4c857087530b540a383a90cf629dc6fd88e3072e083c1c08b868753099430485c32a45051e33d82d51bf6177412d9147276611cc0a3924b0c22170c1d841478cf60b5453b8dfb08e64d442d5825b11c60d3c2ee8227028e451c147805104ca3b8433c83690c12156c34a86d9075241d46aa8627091d156e16a825b1bf6238c13293510b560d3c113801d1dc2156c15a82c9036a1584b878d5520ea1254313c4551c7e012a24ad1cb23ae1254827455b86d20ea2239c67b05aa29dc6fd88e30bba096c1138147003a451c028867906d22a3c30483d7222a11cc1d488e305aa0ad41648627081111ce34a84730ab659b2547c5dd285929de131915894bf04ecab84a598e761cf42b0417782ee07224e4c2fb0daa517409c82172a7d175623f882b24cd011e2ea804680972f6c5e08be5148a3a545ee40498092012c35e49a78036444a34ccb8d17b20cbc5df419b80f628740cd8a468d1b0bf48ca4527873e139a290c5ad0d3111ce346864d08e6149c25f852092eb0b242b0492b82025c520a8c46b03f21e1403584f705f6432ca2893f50eae07140df8150920b24141318b98920b4dc45ce8261130a2414b94825716d924169b88b9d0c6a1df446488d725022e545c893631c9523962689470919f2bbc5b68b990af2117cb69898504c2324a048c091044d230e26891a0915f172445748c187fe3f9a2f2c4d11af2139a143c2c90bca08a400e82869167489ca4448af8d261b2c1528574904b4e44b444041904a010240cc82510310c064128300838720940e148ad904a2c8a44ec82527c921d641292448d53209435440e3904a038a433c825272d218e41294808feb20943fa41c9904a07223d6c8250f591fde41287f690b32094459483b8d821b0c707449b89ea370224bc6c926e214120bdc497093605ec1069060907317042cf85b0904b36dc75b84272a2a36b228bc5cd0db24c0425f85170ac1205e22f90ca8ae34e4c02585250106171416a96db0cf619e4303857111c62b2c40b44c78ed2131a40bc2d511c620ac97d93930a72542c389962720e91f8655e82f519cd1f767958f2708423b8a3eccd5108f51f5e01e8e908f73569caf08e048f6f07dc9b4479d9022099a302c5a92601078e03681f1114622943f1922502d2071421241af87a20f5c14783dd072d065e3dc81e30f3a1edc61b83af134e07dc3c381971866297c5bc835b00d6212c3f181af29ca30c43af844d185106be1d789a703ee30dc3c3879d06b6212c3f187b7032e30cc52f8b7900d65afcabd8c29038a1d7c0b484e51861065eb998a5f186e1e1c1d789a703ee1e743dc87b716f24b546dc860529fa55d4035905b109e1154618852b038a04143e88c29019e0e240cb92d9035e2c3a3cec7b90f3a078a3e1c6a1253d1e763ce8c368f7330d461b8a5f0f86297c3dc8c33075e269cb999489114a233445188e108d630dc5bc85fb15be1f163aa90048f870bec5bc47b9986e1edc1d789a70f7230a43af8c31274e2de23dcc3af134e30dc5458b788f6f30dc60f87b7186a098c60d83af134e11744478a5e8f6f307c1d789a70cc2184c61b85f908d2307c1d789a716f201bc0418f608f3b0bdc5bc43af84ca1e743dc825914be30d417a96e5109620241d78c1f0bfa01c411c43af84b20ebc60a879d04ca09643dc8a5f05ea30d4b72884b11c230dc2fd95b32e661edc61943af84b230dc12c83af08f21e7413287b914be0bd461a96e5109623843c585fb2b7230c4ab48c3308be36e21d7c3af0f3a0d3413282590f72297c17a8c352dca212c470878b186e0c1c2fd95b9105630c21d7c79d04ca09643dc8a5f05ea30d4b72884b11c21e2c1d78c330f6e30dc2fd95b92b6630c460a87c3183e13ec006834e8f8709643ce82650f72297c61a8c370bf60ebc61987b70f83116c44b47b784b230dc26887b90f3a096452f82f503e6099461a84f909ca307c618967b0ebe30e476b8c28875f1e7413282590f72297c17a8c352dca)) (q (ReplayFast.packedGroup 6 0x23e0478bcd033e301c3c5814318061e449b88b0503420c8c5dd82432cf61ddc2da8a5117e213445fb810f0276064a121c14318064dc45828bcd03420c8c5dd870f065a14c43c88205033e301c4cd8f6927fe2cc45fe82430fd61fbc9488873244a212490393052b4e2f945c1883b17a60c6c4ba88e28487050c6019371160a06845e693ff17fa05cc5f88323177650542958f69049506865e6814318064dc458281ed040a067c603878b06b2213c3f881a113364a142a78bf08343050c6019371160a29445f89319021e153c0d08bfc811f2f340cf8c070f16050c601840726e22c140f6808f06b2213c3f8824317e214ac2aa8bfd03520682121c08f0286300c2039371160a2f5c5f8854f06e644fc1bc8746811f050c601840726e22c145e6832317765054203814318064dc458282050a5615545f88bfd02e6023c7b48a5105764d7498f408f97e2050c601840726e22c145e6832317760cb429881ed17ae067c603878b04b216d45288b83011e043c2778641108e090c0c99299038a0932203cbd7033e301c5e681431806302c61c820114a2101caca832f02fe14c431a850d0aae2ff45f884ef186e266cae7961f04b215cc5c1865724ea2f92286c143180608049734407979a067c1e4ca5103e6302c1028c07079218d41ca43c9981615345f84395a7d64e6215dc99b217a3f7a102c19f180e081422d8bd6840b067c60381431806118c225899b17ca081460c419f979a050c60182650f2a266c0cf8b0526e2302c12d8b8305765654197817f0a6240ac43d8395089a11745f28bd70ca2307c33e4395833e2c140a18c0326e22f3412d8b8305765654605832f0a6221ec3ca817f205608049598bf117fa0e54ac58c1f17ee11ecb07846f17ca483c8db439584ca29445f88bd7010642f41b995151e810aee132899b03ee050c601937118161e041ac884f10f221143ca820125664fbc9268bf117fa14ac381932f05764e545f281891bd6583a15dc1431806113422e840717ca2f5c286875f08de2fda0cfc19f1816154c132818f1ed22f3419887811336347c42787f117e2069452841a9821e29420cfcbcd033e2f9419e8265133607dc0d4818f1ed2050c601825b17064c143e48873272a4ffc5fe419f867a09944cd81f70352063c7b4814318061e54b07825b0bd62e0c98287cd0f9621ac94882bb2c02162c0cf8a51070613445eb90bd07910aee0a18c030a5615545f88bfd02e6092e98f8a50835309944cd81431806113422e825b17ca2f5c5f88b830ebe583cae880a917ee4f14528859702761b440cf855517fa05cc1ca8a5e833f58041e89614828706a40a1819f0496266c13282611871092e5c181431816067c8628b048353050c0cf825704b630e20a1c19f160a15e44998c070352092c0a182bb179a4cb472b890327120cb43b885308577092c4cd8933180e067c58282572da62e0a125c261179a29440cf8b05049614c46d78bf0849729441308bcd1266301c0cf8b0503de15e40d485b50862213c4538dc317ae211c94c884b112209645c186410486092cb3a8304848709645c1884b1062213c2da8261179a0cf452892e9263a59d40b6826917560aec09c824284970064125940b042a2f946ff968310fa2eac1c18bf72ce24f222dac2610ee245620d4c19f160a2fc42a28bbb1266301c49d899b257622ac42881a9179a0c8c9c741a9833e2c140f78bf10a8a2eec4998c071276266c95d88a5119a489444f9299115615e40a181711b4e29445b48257170602a47448b29290a4d5c21286a90b6a06a249dcbf11776067c582826114a240f45e6493384ca067c582857914a2098c5e68bf116d240f46d78bbb0a620ac43b8d67511c50ac63c68933115621442bc83c2833f067c605893b180e0ac413082571336596c5c142b18562067c6058bcd0ee214c419793890a862fc23b8c93b127a266c5e68c070562067c6058bf10a864bd448187712b2924f65e681fb1276301c0cf8c0b04b2318a49dc26513360ac40cf8c0b04c62f34ac28e992b2a0cbc29887719862238a158c77104ca117c603419f8af2067c3b8826106d22da45e690a70aea09840da9211242e0ac468d477188c2266a0cfc57916d215e449e893b06d215d43b8819f04c21e4c12b8c0713364a0c5c18b8717fa1ec45dd419f85aa09944cd8263179a5c2c5f84165914622843f1929102ca06fc0cf4c39987231345284c3998a2301c6058bcd160a0cc40f68c3918de15445f84c6f979a0cc49528c6f109e1fc452881ed0f0254dc2988bf1021e575c99181a111c62eecae68bfc98df112c5f2875f278931466038c0b179a2c140f68c0318a2318eb958b8298a3301c5828bcd1816300c868833126164e24476967108a654a45f24c4d960a2f346058c0717ae0cc40f9845b1873154c31a93eb277930de3c580c9010611a403693d7175630dcaea8c3126e256547984c3788d201b4b6a81c503bd290e5278a510bf2290a61ad10b1f1530ce527899900da2f52538c07112d51d3e58c8a71171919de952833127f61d3a05dc0790176593433b4573aa0215ca618c17f04ea0c620dcd32f037236a23d4c6350f512b1e1c18e05158d1b5e36b92ba985307dc0f88aac843f16842d3821f1f6d0b7616e8b9e983f181ca204c1b9cf63ff482284a1234d194e33c88388c9f194c32786512b56) (ReplayFast.packedGroup 6 0x4360b284331332293c0f88bef06b20cc41958bcb1772043412b831d18022e045d488030152229445586a9244a0644b31857086b305945f78551149e10cc4cc8359021a300440188a12522027c0d24359949e2fbc0b28bcb06b22ee433b8173265a2fea1acc165149e2fbc5d28bca856313ec619416582ca2f2c5278bef1812144c581810f0866266404788b70f0e13c41588c01105a0c146ed8e950ec630cc5fa8d7927fe2f8c1ac8bfa905b293c5f78165116e023c27891270ec7293c2198bef02ca2f2c6048513160622dc04784f1056230043c3810f1bb63a5461981bd89f62fd20b2ca4f17de30242898b03021e10cc4cc81f1021a3004a9285450ec6072c416808f1b4e22c40b288a30fc606f45d4956517720cfc0b88257170202a48c1813b17ea1b8c1a7902324ba206423c86391d4e5922416cc090a2602145278bef1606043c04791ab02ca186a3b1cc090f264a24047816585aa30242898b0317de043460085452a4a293c0878433133207c4458809f02c9144e2198999149e07c45f7937106d23004a9287630f264a0c5fd852d105a15fc451889f114a1f8c4448895244a2e0c5cc811328ca07140df96c1011e1ac495184af0ea2144a5c1c763127b07fc0068360905b4dc421996628ec74dc4600836917de10cc4cc970b179515c6219899904ae5b0c5c04475860e449a086c4331332095c5c080a90686204416a808f021a2e64b508ba9149e04e45f784f12bce53fc60493ff17f50436144808f0866266412b8b8101520d0c40882d5031e293c416810d01fe027c5f784f127fe2fec1ac817329fe2f8c3b1813b18661d7c5fa410d973204340c78570886710cc1308bca88672fbc2198b831802023c23a9371181224f471e8b98927b24f45d48475177630c45dc4bbb97063004047847526e230243558433069a22dc0f98705064a03fca95493d97063004047847526e23024355843309e20d3445b81f326f511d62198b831802023c2788787069a22dc581893d021e1e4407f9537080a2e645dc870f2cea2ea4aec847497072e0c1a688b697072eec2a185450a5a2e0a5ddd70308652eae1929474974b05c433b4ba181522e025c1cc0916063fa45fd4b3383e633547094b2d90362e92594c4f11a4d2c8e2748d269613004c00d821d27a12c1631f8789191d0e861cf8e9101063a44b17826121f6238c74883a1073e5404129968304b2333c9d843a187420e7c91f45299d4614a42ae47278b821c9ca984aff88f20a3a578caf108ce11a45704af192d611944b44a899f76108488f47778eee00f46cb47778eee0f648d391e1083640423bbcd970d2e42841ed807323fe1ddc899822f011d29466aa9126926b45647dc48978dda3892076c68305261cac07647a9801a0b040098e928a9f3b9cad1927889030b9ca4e41bd85ce0d1207dc0fb090101ee03d81bc8a6b07ac04f87a8890f2c240cb424585ee17eca5f835b0eaa5a6207fc52b090e091429a81ff0f9e1c2c07f4535890e09140728574848b121c2958245159a14d452888970a9a294c4ce81810402153cb048bd901060dcc22e806d1e81153e7598c09179e023c1d583a90ebe153a44bca510a6a121c56682450a562fcc5238bc3132207cc047907515123acc5f7863508c60f3c817863b0c7a3a7c5e881f31c26212c44887e3126a134427d8be9112e4a7ca72955f0b6e1a8c89b4a8988ba223a528ca89159914d65288bf30a6a2ffa528c54d0a762faa3e0c88f1499153e1e78be6848b2b3413284870a562004122854f0a9a2fbc5238bc320ea448c0f98ed700f2195c5ed454f900209942468e9f09f60eaa122c08f0a56200413282450a9a0ebc5f78a47178641d432086351b410916295880104ca121c5f98c0914a62f3c29a8bff048a2fe42a7966117b1153e27887c0848b091408281b0890f153c2438afb0aa62fca2a7cd7514a2153c5f68a510a7a153c9ff8bea94bf21445784a519aea2c0457d853527fe2bfa512d2a52a764e8a50cc6c918b5269e369875a9337585c69d497591c60c14893493d84ca10cc5e58b032bda30221bbc07906ee59347c144dd992e137249dc4f1032d24ce298963d0a62336468b487b90023c4226eceef1e8e3dc2264c02109910a8626e945917420a82435c86b0bd2091c149902090d721ac869829d18b521ae148915a8fd71e4c94141fb83f607e44f347779f663b6c893477183f23ea238fc2e723cd136626c8a5e82a317ec0a842878eba0a1a37ec46b2d850f3e22583ce8b6b1e0c8b94149829241c21acc44d06b115ce3c58b228adf004c4d3438d803a0e32286c25708f113366fc8b32886b1394a7a436586ca15ba0e1c5370385071e23381c6886355f4309440788c232c21e4c34d08610d6629e8434857711a49ad424d8b821bf2125c71f285d090e50c91b4840b2894882419f899a2f4a0a1c953013e2872047c1431806023c0cf853103530034408419f94a2067c605808f17e22cb4089857104c6098412b8c0713362e0c3be81a917fa18d4b9492bf1c9506a60478143180606862ab9422833f050c6019371160a2fc40d4808f0286300c9b88b0504c2266c0f58263180e118c7b48257170602a406a87cb25222fc42a793ff2c5a05cc5fe408f83422f340cf808f079106860cf808f179a30e46038c0b0c6a0814aca832f0a6230c418288e32239))) (q (q (ReplayFast.packedGroup 6 0x358c27286d32a7a0cc4a8e884b0bd63c9204dc4d1159e007c6a98b5d03d2026c6b080bb1ac64c646ac810b0646332c3e18b30821700646b086d30f0e1344567813b00f20ebc1ab850b0cae34fa05dcacf0da607a400c953d0662212ca8e85eb2a2a10d204dc4ff003f2d7400f8d5b0a9258dc5ae801f1ab6152400c80bb0892240a00fcb5d003213ec0c6875f2cf614ac2b28d3f1ac60cc456781e91ac25b5c42787f10136211c94c884b10620ebc3248573069a253c2b482150262332c20287a12382061c431810b003d04c66b08acf2d3e09a46608cab2b5220aa00cc0191ac6098467c8781159e07cc1778d23075e033c1ad80711096211c3f188e1106e138c6a98d612ade448c0988169046e1bec6558133037e085436890a31cbe332c1348baa85df1204059c26119f10066567826119f210cc567956f1a46098467c80191ab611646e04019888e1e4417780191a46098467c849b16ba2b3c0f983af06863c7498c852b1ab205cc2c68d3f0c9202cc1f6959f089e332c09c813b0e1e32ac9d78d528b1b59ec00c858c888f0bbc00c8d2304c2111cb3d8d3f0b1b5a0c5658657005e3ee2177cd2304c233e424d8b5d18ee443c6ad82ef0f222392177c32d159e07cc1a9884b0fc60bbc067449b959e4dc46ad8459093515c60428f3d0c350fbe17d80ce831b13ecb54416f819e2b3c0b0ca070ae205846ad95192ae905862b8818d16ba281c03582f503ee4dc46b1878106b6212c42787e30fa221140b483ef09a234fc0b081c10152065c9b88d6304025ab42c684411ab214ac1f593a082c30bd450381f7031a2d749b88d630f020d6c42787d100d605840b74571831a2d74503806b05ea071409d8d530ae2356c9b88d632daa11749af875f1a450636503809f031915c6230919282c3281ca6b83ef02c234fa1f7c1f700d61134936416185ea07dc5ae93711ac61e041ad884b0fc6080403592811ab20fbc192832f199631dc999817f2c3e041409293d30ee605821f7c1f70f020d6c42788450a761c0ca268421082a51ecb6a418d85ea0fbc912884d031a35821f7ca0700d6034c1f7851388ba348a1f7ca0703ee13d40cb806b2cee02ac69f944307060fbc17a875f1aa62ccc6b043ef80d60bd46ad83ef0f1a05bc0e280a9015655d40cb8d3f2a52359a27ac0a92e1103462b884f501a233e227ac34d159e15d4b3a8b5d19960c8c289884b109e211c44888e1253233e4191819703d213d4144871d04ce00646b080cf05ea1e1c3018613224643d2301c39f00f23c8c03186031aa604ec27295b92abe51aca2c93c31ba1180e43e882b2db234fa068c571032e2b3c2ba8b5d04c220445038d5b0152033c0358d610f0a03422b8c57104ae33e22b8d67519962b3c2198241075e281c2ba8b5d159e0c8c0678d6100d64f547918d530d2e20aa289cacf03e610cc1a944f582da05c4ab28cca8903033c17a8ace88670bd4067440b83ea13d486543ef9ab636fc69142c7858e46021d2ca3100f617a21acc98d04ca417a19cc71d17250ac633d8652839318d419c963a837b2acc0c8c19100e201bc4b14191932201b4523417792062c020b2c165074a3c7a0b2c3a7077e438a0a9ca271d7a2872088c0b92c9e526420488fd07aa0f7408892ab0172099ca21835107f904461c980b9010652641ee8d691202102405c83512c9e3d44b3583fc821b3e9430090e481bb0d7406e40e3815618fc34440cf82ca293c5f780e31752033c5cc8433133207c4089942b011d038e21980cf149e2fbc5cc811302ca1acc38e86c90bd239c44cc81f1011e1decadd8bf509e20434071915f05623cea086c0e302ca2fbc0678b990d66293c089871d086626640f88333065e2c0c5e58201071620443cc808f0d921dec27895bb0bd22fd482392810c5e3fbc20584fb24a1038e15b816517de033c5cc86b3149e044c219899903e23004a9288030a861dfc45188ab23a21f8c44488e110a20dc4b15944f08da2f2c12b808f23565424add8e7718261be49ef86d117ea04cc2dc8603099e11e426340cf82ca293c5f7810d1606038c0678ba9011e1aac27886d502220b9c5fd80ff0e061cd20a7c4d126a1033e071816517de053c60095250a86033c5e588b7210d033e18e80cf1771053e07196a1029e2ee407f88b702ca5a845e584331332293c0f88bef11b6212446b95ad011d053e0868c311605038e0868b0302ca038c5e58325177230c40868b0301c6023ca968ba902ca2f2c3c084331332293c0f88bef0d5613c4a8b811112ea12046008bfb1866367c0de40e382ca10cc4cc8a4f03e22fbc04784f101c62ee419f8177019e2ea409c82e70daa5704473825717420722067c17702ca1c1419f8a4f17de0434581808f09e21aac3bd8433133207c41f782fd2d421d7412b8c011702200c2a18c910152228c44f88a5103223843d692250eaa57040a781531c72109c067417782ca1c145278bef021a2c0c04784f10d561dec219899903e207040b6817917f603fc0888ba92d423004b3194071d36109c8e88105035904460b284331332293c0f88bef28560b9ca8b810503623002071ca4f17de0434581808f09e20594355877b069a0a24219899903e224e449b830904ae0c7419a8b81175221041a180a9285604e417386d52a2e038c240810502225704600805f0362239c3d2817717f5) (ReplayFast.packedGroup 6 0x5bc8dc42098176184c10488e30412013c05c81670b8202ec98b818d06a20ac41bb82ee841302cc0b0804f2cf602e40c6912704123552027c34102c2059c05d818d01661704ae3860d06a20ac4133824d0bb6016ca21966f268627e41fe83b90822013c0a9434181760442189c6350a8e163a098c131278d0bbe05d818d0b820d4498b83ac809f453c20e804e859b3aec1dc84211c410ac605d80b30b823b12104c0bb01661704b268eed0c19059e00a8167050e02cc152820907c10a9605d8612850f006c00a808082cf02ec2ed92868177099405d80b3031a54545b8825b04c637d40b388e32a1614e49c94167aa2a06347dc40bb8cf6063405985c10c224c6c2ec816704c6162c143882b059a0aa405d428789ce25d213dc641015211ac344423794723a244a9420795ca01ac50a41fdabf6043c0898b1e83af03fc84e41c7ad1e3344709418d801a03941318fbe82df17046aa828302c20c5436085db0bae3a9c47741678b8218442eb9599049a49ba0b0c5c124de3844158860c829f590c3da85ca8283576cb0c413195820beca2240ef8156115431540b381de184c07793810b66175cacc85a90e5a177405982a510f603bc28240b381de4e042ee80b281df0f440b0816701de04c40a085670abe1cec39e85150caa166441c83150ca23efa0a0c16700b6384493782b10e4d04c61e880ef02ce05842e085290aee10fc34881d700b6148a077c16f02ce05840a780ef0e4e0f5c0438263131e3ee2077c167030e1c9c1c3900b02c204c40a08567063e1c7412d86070cc20f741eb839f24f2062491d92b9010e19e415885970c4e0e5c7dc861702ae0a5c1439243021a0adc073818d022e1f54410826d01de0c2c860418d8c4e51f4139869b0c6d05060b387270c0e15640a0413182ce0584098855c830f14546ef802107f505860b0816f87ae10220b0c16107ba0f441eb85c102ce162439386190c0e096c37f80e5072d059e1eb890082c313ec40087270cf21b920a7c26507ae1c9c48041419c220ac2098c05b0abd03de0f884f481a3331c24280f702f502ee8ac8482816714941bc83968137444446895c2803f1344103401981a2026c0598c77019e007c00c8a071ac20bc456780bb1e7a01ac38687cf27fe14ac6ad951912fd03460598c77019e3584178809b01a21e4c00f8b5d1ab205cc00c8a0703d62b3c79e80850ae201ac1818b5b064e332c3878e7d04ae50ec7df892b032e0d0c05488670276354c8238e5124b2158428d941315a6348a068c01f16ba02cc63b8d6306662d6c56740b3826202cc6a981411ac2033c17286d5068203446b1877b05120064503801f16ba07ac4a68acf00d6139492f891101f653942e885f719961f7c417888d112a31a425c826908265a7c3808d5910b218849d140b3959e02cc00c80cf02c233e40a792aa81670064067816119f2281c035813101a2358c6b0801f16ba356c05986a10e3d053e0678019140e01ac6b0813105ca03446b1877b003e2d740f584d109f6448c929413181a2358c6b080cf003e2d7400c8a07129a32ac567816119f20bf418e8ccb065605c438280fb1aa649741348313107a229c92b88111ab503ee0b8833f05f601ac3bd81eb0da604ec27294e512223b3c896855b0fbe17fc2f885f70d46029c055883710c638ac31193f081a335840678019140e2b3c0b0806b05f633e40688cab01f604c46ad89c904ae065a098ccab02720d0400c80cf02c233e4503806b003e2d740f5960525563564268935f02e63d5c2ad80a9032d03ee09c83410032033c6b082fb140e01ac00f8b5d03d62cdc6ad8fdf27fe1f343e48d590fc605cc0b494e50f5a55bc6a980ab0ebe34fa068c2fd01a1037e2a493b88177007c3d386c9010a3cf42f4401f959e02ec07d8d63003e1dec6b0401f8262356c567801f1a46006450380df18ee5a846b08cab22461d2206fc01f1a4604c46ad8acf0512037c00c8a071022095c16a8197015210943e688e101f6007c6b0956f0f4e448c37c41319ac203ec6b1801f1a4600645038acf00da0fbc0e340fb803e348c06f8019140e4dc46ad8d610f0a13cc07d8cf92d760b545a88ace81f735841a68dc105aa09ec17680d118ed007e5678019003e04c46ad8019140e07c406f80cf1022095c03582d5032e02a406b87cd0fc6053c0b480fb02725a84655414f8262356c3cc814e81f7006450381f10262356c3cc80cf00d6037c12b81970152035c3e687e310220b541008167275604146a981b109f61d7c82380fb071d007e00f8cf8826304c404dc09b19f104c600c8a0703e2037c12b8197019e02a403580d7244a2294a748d60821702a4a1b40df8032037c0b78cf881bf0064503851304ae042c6b18019140e065c06f8d5b2556591456784d11aa635840f8813b019e1dec17d881100d64eac89687df0f4e4a6441782fd057e32aa085d3711ab6037e00c8461140d02ee67c8019003d02ce5678d610032281c6ad95190e2a495c66588a3063a1f8c655883505ce0d1413484a6813700640b7401f82c2033a00cc26119f22b3c04d8c7705d6007c00c93710f4e1b247a48a892265006600c801f03fa306467c8acf013631dc1758d5b08924e1c6b18fe9295a356204dc01f03fa006403c80de803f0bbc0598b5d003e354c04d80bb1ab6359cb8c40bb803201e4567967b1ac2)) (q (ReplayFast.packedGroup 6 0x57c7f985250456057c7f9851b1fee06747fd822b06e23ec434b8f9304b2333413888bd1f4a21746c28f8101ea0a9c62a4259873e52941d0422b833a3bac015837104b23fec1d28ff9077a3fdcabb83c51f0212f47f896e30d0208ac1e043c5833a361424788571f4a1e8c21187a91f250ef61d2800d04b23fec4328f810a620eb614e8fc0874b09647758fb102ae3e041d2819d1ff616fc9a58289054e3f047d286831ff23e74395861f07590e96090808e84b33bac12c8fb102ae092a12cc19d02be3fcc0598ff706e255dc775800d1b1a0c1c047801304c2095c035823113e62ecc7c9415f82be3fec12c83579f6218b477581592a0e3e0212cc15f02b73fec0ad824ba5723e020afc24b1f62057c775815b1f021a5c7c98fb1033a127465b8fe11f820e8c14c97391f4a0a9c44b424b833a13441b8824b04b23bac038806b02b23e0443283e9000e27ca12cc19d06e22d5400693750af5092e268819d06e200341258eeb26ea29fa125cff9033a12740ac88a9077a3e0442d885710ca23143d18ff70b3608ae3958fc0833b54547e94173813e0d5a0b4c0f70456067207bc26113e234bc5ea81691a724dc45a7825702e614f404f8c2315724dc45a780f70f964a4498f801882d334dc5ea826113e21c7412b88111572308c16a8169194a0bf463386ad00321b2408985e924a2365a0b4c06b03e204e410b945b10661f9cab781688457098404f89f082e705c40b98cc3265a34ba0cec19d02e2092a0cecbd5045609844f880a9003209640f583a518ce04540ce87ef244a03dc55c43a584c227c40f596a11a6e2ae465284f1021e01ac4564259a7fe34e4195824ba65a330a115c257184504860908ff683472bc4335419589fe29420aac37104dd04de09a81370f5502e625484912099028628d88b4800f09940038613000e00f40c480b900ba00b40ca825904c2498400382650b3a240420483ed0142068c213822b0e12189ca3e8af7161a28a459d8b4f0b8e19040aa902e8457043418c843d061644340068cc3152a2eb466240a1ac9a4984050945e834702e402e826124c2001c0d1910d25d2441a0d1c05d046204843b4800d0f5210f20cac3c50059032617c808e817302e40168007007902e693b8371000e02be05c826116aa32dc020cfb90742492a003c12700f20964130964d24c20dc400389010812062431383ed2572010418c810d06160284042800d1f720b741d282cf03c24412050c0390d2a092c7529336808300e438480f50345001e12c810506e201e41cf89010812062493c83ed000e3fe4050885b118a02bc2f580bb1ff60a746c580411fe221fc08640af9ff201e41b892790812240406483e907c63fdc23c80af0ed21a6c118822a81433fe41b8927908122404018810507c20e7c1ba8d8522121a6c6cb84011fe5001e03c837124f210244808031020a0f841cf80c9084e06540458007014247543e3885f06ea361440e8d97080302bc05d83e287db430c2138f9c87c30dc495385bd0b7202ec8ee43b181763fea1d2c00d024e0dc403c8fb924f208cc116859d1dfa1da21c7cf8d20f50d169608730866f208ca53433587f20fec2d1905683fb021430d81fd0f750c3617597168237405c197811a85c318d468b42df8eaa2b7a160c2311e7d0a160878e3884fb34c42758db084e717e42fe808e84271dac8e340c1842644145b3827d268a03041a24129825235acab084fe84df494401641c99ec650947984127aa2a00b2090cfb104663baa026d073224a3c241178f60806f00dc026404f80660202016cfd3230e44e4090903b005a436402783a52311013e01690d9215e461c7e980bb05524614a488f41009e36343d48029002e421418492190ba608c4a4f82b72469013e01690d9055252447a080bb230a1a4c2e48121207609cc7e990af2272461c02790ff071e08cc06781270612522c142412781160722016c121207609cc7e9802d215e44e48c3829129460c2c18680e71592205440991891db21c743ed88271086172433f86cd022e09b419a800d05be43fa090d187215e187c89c8fd300724ae48c492a70e560484547934921fe0a2415390d929460c2c3418807102620fc46a8827066e1adc170826e82434ae48c48039230e42bc89c8fd3230a048487f800d255e169407090d905821b3c3899085056e0c24a4f880f247239bc7a089012c5e049a070c72b05260c2c3418ac91db2063c0704121a30a461c89c92b923121cac95390af0c3e0e3c375812121b20ebe34183ad900e3712090d2b9231246143759139071e0a9c298404f8cc23f4c8c39139215e187c04390ff071e013c8c48121117e2034403949f21b20c24389903b074b220420a917f22ea21fc480404fa272021c87f838f215e461c7e9826304ca013c95c85c9207645646a482a91bde436486d917f0d1654121c7c299052e462495c903a86f3262ca068bbe86ef4e1443b92ba86af11349a94345a416099a1a0c2ed15890bbe529832f14750b1e1d88a72856300cc8138080854b46041639189094240ea104ca71019d05be5ab8f5c82cf02141d24161a41225b205dc0b3031a08241308167224e058495580bb0b820d8430681cd1dda35520b3c2a502c208243c980b32556059c2e080bb262e06341b095c70c1a0d440e681cf049a17642cc8f830cb23a9c16b84010262) (q (ReplayFast.packedGroup 6 0x580cb1496ab0a2a199c97e8047920e41d2021c79524fe06bc1ea8593039e4b6201fc0b9239d00c612d8df5263500160008005005754540184005810e0014769920b04b609948ee911d04c6454c861802b0b8e3d8c01f82111a92083c0478edd05524ae4872934501825a2c18582cf05b900fe969802d2a260efc925402b800a021c8a9911d005652448f08edd1c4900ae0438005223a47740158edd011e08bc34b90928057001412d808724160994769911d04c6352401594492186454c8ee82a925724394b45830b059e521c5cf822f212500ae108803522a6477434b9093045e023c060950b1db900262138000800b1714002802b001200f471d400980120002015c0010056002600480730063109c016402b84b60014259801d01761714303825b000a2d841cb92430516307c1318fb90e2e051c1028188803b0dc4093400b82a6498c1fa400584b61714156937504c6545413293b3000a0a9c9c9853911c641ac88e40058a4a171415682630176545415290751f71000ea1d8118800300fc7fc8f9d0c3e3f040038fb10056067400e804700063e0495c8ffb1cb2530c39582990d723e9446a88d90e26203442e830900025bca001c007008e00747e08f9d1ff23ec40ce802b1fee16e40028031052e0dd488093110006215442d8ff10016203446280432c763fec72c832b0d71011e015819d06e20e7cabb943f0741010e7e08fb125723e0414b8f9d000e06740158ff70b7200141b8848900a63e9418580e718a62ed4988820f02420e7ca0183a0803b3f047ce8ff91f6206740218489008e4ae47c084a5093e3fd47f9801d1f4a014e1549042803b172435e8fc125723e0414b86911ff2187c18580e700a62034410823d044209b41208fe5056e0ae428a8dbd1f26007438d80eb0451014e0ce80311ff200143ea8117031e1a442e4819d081a3f9428a94c10aca061c25f8e0f14b1011e30f8fb1033a00ac7fb85b91ff63964254872b05323e0438983af1f4900fe0ce803f0086011c7fd84a9097a3e02023c23f008706741b88ff12dc6124c125403f801a00ac7fb819d1f3a3f0401f80471fca0eec02187a90b4616b43148f93055a470c77582b70f5d011e7fc840d0339010e9968007001a0eec3d4833507fe4f3c5e990591ca649fc3b380dd04cd00fe0ce802b1fee16e40028371007e3fec31692b9005255dc7c08fa501ce0a44988403f9ff2187c105800d033a00ac7fb85b906c6530c7d287a924aa1c4c7c98ff11f02174c34092b11b1500ae015818d1ff621947c083ad033a00ac4328f81031a3fec254800d000a29d2015c03f0bba00ac02393b080573bac05d8ffb00863fc47d8802b1f020a6c0ce84a90b7e00fc2ee85c5000a0dc402880472486383423c828b1fc258641d38003229e102428a95c4808f00fc2e2876e807f0ec47c9802b1f023ec42e2819d00a60adc02385251dd600fc6698fe0808f014c415819d000a3ec40158f811f26011c7d2829b0b7e00c47f986b50dda3bac59393751fe20cec13c92ec80a706747d8802b1f023e4c14d80531dd60e4c7f08fc10a4a3fcc37683a316ca1cac7fc4053833a00147d8802b1f02011c7d285c5045a1ad40218ff31fe2014c7f085db07a2062a029c4a90b7e0e9c23885ca808f0a6c6f240439f6200ac7c0829b033a16fc0029101073e011a01fc22d074e053a015cfb1033a0dc46d9803f1dd601f47f980b31ff600acb7184a31fea014c7f080431f2601d47d282a70ba9010e9a582a7005606747d8807d1fe602cc7fd84a31fea0dc4b7185c51c9e033433d851680573ec403e8ff301663fec0ce803f1dd600ac021934b1f820a9c7d2807711b22174b79839f074e183c8a38fe080ef06740768ff8808706747d8803f1dd600ac00283711f260e5c116804302ae217c3df808100ed055e7d8803f033a0dc41cb807d1fe602cc7fd8eeb00565bcc040c39f074e182c7f0407d80fa4ae47fd407d807e3bac0ce85bf11521274376885b118a4d2c03e82a71f4900fe0ce92b926ea0e4c2928ffb05120a9c7f08ff31f4a0e8c24e86ed0d765ce415b92f71f2500160af80051fe600fc7d886ed02b500fe01f8ff70b8a00147f98865055a3e040ac8eea807f057c0028ff30dd21bc41ab8ffa800b0204006803f2a0e06741b884bd2dc60c0c15b80071ff63fe443282a31ce23e94abb8fc105260012040c0811f6200fc01c815f033a0dc495c8ffb1cb25b8c355934b0b8a35ac1538369028e143c1a4408182be3ec417982e7007e06741b892b91ff639649a585c508620a9c1cf8fc11f4a3fe4002c00501d9011e5ee96c4807f3e040ce803f1dd6055c7d8800d060e0c0c15b80811ff612a410c8fa50f520b0c7c987af1fee4d246dd80071fc20e9c6c288550f3e48c4a758047085e0904aff835d06be098c18b8c14843306747fd84a91dd6055c7d8800d06060adc0188371052a35dc414885d2de60e7cabb91a51631020601f8eeb02ae3ec4006819d0b9208fc76580071fe23f047d28493052213f201fc525007e146c7d8403f806a020401f8cb71fee1a5c90d8f9302be0bec173957904321ffc1d24049806601220afc15f1fe608ac28d815f1fe609c40598ff7045606741b88fb10d2e09647c985d3045e196c45c8821074b1a5c7c994912a164ae41448fc11f4a3e047ce80e705720c2c13642718456) (ReplayFast.packedGroup 6 0x3bf2260c5151c8e4fa42d684c11ea24f3c34a95f08837153c20d92788c170bc42fd8adf0eaa536a1dbc0b3076d181e22e845b059d180e6b28353274e355a0b4c76b23e9001e003816882af001c0ab41a3800e068a2ebc0070fe90586003816081df001c0774379800e0de2103c007040d08260038208846f001c11b4131800e04c20a1c0070285031e00380c68bab001c3a74191800e06420fdc00703f5174e0038af08ba3001c3ce45cb800e2afa2e3c007152506f600381bc88fb001c23e411f800e047a2e0c007131d16f60038d92804b001c01245b9800e25e22d9c00729cd1696003919a899b001c26643c3800e0f0a2cdc0071af91666003906e8b1b001c51a458b800e27aa2bdc00711fd15de00389ca8ae3001caf44561800e27da2adc007262914e6003951e8a53001c71a4525800e5352291c00713dd145e00392a08a27001c3424243800e090a269c00709a5142e003894a8a13001c93444fd800e275227ac0072619138e0038d4c8987001c77044bd800e27fa253c00713f1129600389b88947001c97d449f800e3f6224dc0071ccd125e0038de0891f001cb31426b800e09aa244c0071a31121600395f68907001cabf4481800e26ca23cc00713f911c6003930e88ab001c9844267800e099a228c00712c5113e003896a8893001c4dd4447800e271a21ec007136910d600389b68867001c4de4431800e2702211c00712ad107600389928827001c4c14411800e2612202c007130d1006003897087eb001c4c543ef800e275a1f6c00713a10f86003898887b7001c4ad43c5800e25ca1e0c00713410efe003899e877b001c4d843b3800e26aa1d8c00713490ebe00389fa875b001c4b043a7800e276a1d2c00712dd0e8e0038a128743001c4f6439d800e27621c9c00713e90df6003895e86eb001c4d14367800e283a1abc00712f90d56003899086a7001c505433b800e282219ac00714050cb600389dc8643001c4e94317800e2802185c00714190c260038a1085d3001c4f242cf800e270a163c007132d0ae60038952855b001c4f942a3800e26a214cc00712a90a5e00389ae852b001c4b44291800e2592145c00712b109f6003896c84f3001c4ce4271800e286a136c00712ed0996003895084c3001c50b4259800e2732125c007135908f6003890a845f001c484422b800e2572114c00713bd088600389e28433001c4f34205800e27a20f6c007137d062e003899481fb001c4b340cd93c2001e003826101c902de53982eb058d02d69068dfa80f301f4119815a800f09842658079000e099407e4079816a00f403c80b51022062c7dc407980f2195a05ac07904ca545432b9321016a02dc1a8923c816f01e499080b7232e54545d9826517be593432b881107c603341688d5c834b08a43719466833b11e470b418b800e099492588b708a2061e71f929282d322dc2318ee082cb18d419b408380f2020a0afd0f7084e3eaa0adcf391e621084772415980d604820abcce108c227620a9c2e905da023a0a7c16521be435c1d98f1a82431ff4a744119813e2d3207bc0a3038a361a075c1f1154101fe69b80f719c61e1c0758b4f00fe006455c924b2ade043c74a85710326186c6958139194a562492e8cc32cae53c41918405007643bc25190f881ef03dc69b83ef157103de0758b4f02d234dc00c807f1a6213a44bd40eb9a6e2ae41f78d37003201fc55c956f01d634e435591270a0214144088ce303e6388c07b86d5064a0cbc6528cc32b12319a07bc0190d562ae41aa81f31c4621243a888d70a9a1422075c36926e225ea03fc00d00fe04645a78ab9092e03dc6718119169e03ac63340f782322d3c03f8505250203da03fc119169e319c55c814f00fe338c075c12101d634e2090c2d500324dc43a3852b04f903ae0f980190d660cbca2381211a6101fe0a7801918ce2ae408c8b4f04c2054ca5e807f02ae34e4359826113e255bc0758f6e82af4dc4928950f1ad1054e00c951b1a6d053e55c814f19c6098404189f10032319c08981532ade03ac780415382322d3c55c814f19c607fc1c5835f06fa50ec36493712506543c460414f98ce04645a7814f06420cbc6618d39115e50020a7c1f30d42006408c8b4f05aa0d4c42788a7024234c4275878d195e190a090c01925024dc46978d390a6e23c208ccc6702320cb4671812102d21412090cc6702320cb467180cf04c227c400c8115031e0484b2f8ab926ca01acab78f008243319c08c83331a720c9c98e8cc2823300646338115031e2ce208bd401115e1d1a076c3070ae903ae03580ce81cf07b46948a250662105499740db8aa20692066c4c30739030631384a91b2d02be22d80ce80f301e40578079257902e65d18ca7150d020661a8a4280fb3f24a8a91410836454203bc07d26e6098c1ec893500ee0994983407780fa01dc02184fe80fb01f49b98cb72a2a0f7a03ed37307b6051c7dc407790565b6c9b983d907ba0f4c9058ed31a92238c03e944900ed01f6132864b082d01deb4584cf1b3a08446f782ae80eb0d9c0024053800a49fc1b3404380864af402194990f2a19f41298ed307b2164c0e682d104c60994b2788e32c52036a021c00504c61e5413293730086014c1ee84fb0cfa094c2b5964f009658a42268ee121f9014eb0a879526a24dcc021826304ca593c7dc840907f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1464345c1800a34322cbc005197914760028ad68a1b00145464503800a28ca26fc0051a0d12fe0028c4684c300141304259800a0962125c005049511de0028c8c88b300146214429800a2b7220ec0051241105e0028d6c877300144914397800a35ba1b7c005196508f6002823c845f00141174341800a2ab2166c0051a010b260028ae88557001468a429b800a3122147c0051ae50a1e0028c82836f17240068d8d036e00543174267800a099a131cd970c4e0a6c7dc425b800a107455840c38b924b5c36285c901860aa498e4187800a22da01fc02d272200fa0bbc40d237d030e96b86ca810f2c044818af4808711dc25f851c8083010c4768040808701c4037825f052a45ec1154041811e0de46e087c1058d00f696e808f09f213b45234033a106588c8474005810e0012018cf911f2e10347c7400584c600f4019800500623ebc261844d030d00f6002803104c600f42018faf161e492a01ec031081200c401e80c30106098c002925100863eba01ec083007a0e5a018c0310066020c043804102ee451c020828f0061075e1ac81d6808300c4019803d006249fc04380310066020c1cb91470f2e0102111c3f500e208aa0f1c1e31d91055e0ab845908ba08820bbcde9072d051e07f82ab0a12027c0bb4031810e00c203ac28707f9010e00284c3059a113471f8a44806354540218031072e193c8a383e300e903c620b842880eb088c03a4043aa2a010c13180f1000900c613180050062010ca8a80f18b823ee2018c25b01e21714a8a80bb04b60e5c2ee92431bb2165c01882c9028e0ad2155c3f512060b1a137c0a701ad097e038806f04f9094e358837f18b5088e3ca867c82fb2a04223806b173902de05b8a7306822a8a049c2ab2a99014e04187dc803b024c0634009801220442824009902205f40028613003a00b402982230106002447642238c26020c111401d902205f400e4223877202048e9417d84c6148a029c81100a620ac12b85050445014e13188110a4609bc1b884db0a062c548ea403784c65454029817d204600dc128c50d07c500de17e925d2046052c37180372072094c08089011d4e09420bece4f2045014617e925d04ee408c0a586e303fe049402881e702fa06049b3964906dd014e81180530c26408c0298523024e020c17e8009801247ea029c79704be01d457f8052882f1374119841684a3159c75181ff03ce18741288697176503d63bd85fb01ea1d543a9868f0de903d63bd86751196232447088d701e913665ec8af7274a2efa156c4630d620ab216cc60708b61174358826083871dec36984d903861d6c725888d0cc60b6209bc6a90f5a39bc09b8804887b29bc26f860918c210f45c58a8b0a61137e3048c61087a118c30b416389be058ca6684b88c2f456430b461f8bf6186230bc5310c2e29bc62f843d0c1231840a88b8a8c2f3164298861714de1824630843d0ebe31749d38b8a8c333a0caad87552515185e298860918c210f462b8a6f084b17e43c184f9084a234c47495eb0eb110963e987e9084a07149b64609887a185c3048c568c2f10f40198c59089a00120e8c0ab03a118463aa937e8c131174002420980de08222f2c2eb12050e361c680cc8b9b48940b945938f12027c0d745638012049a294c42314fa29ec12b96d314a90a863c282a08a4340cc20944c99e8a0eca073c53d01cd05ce0f5817289670be459940eb83ee03aa251c00504cd112e3bb8f76844f16b411341d1889607420bdcd9902f5115e22b9028830b05340c241c38ef6070a12eceab04b908ee783922f047511d61d2806f14a5107631a8aac87ab11ac45996c0846f08dc526438d88de08a217fc46307390b9e66b8469092d0b463c1866e859720448ac42af88d65b74a4441dd88fe4bc415741af924a07049dc4199ad16133a097d4e91146238441884f70f0a0b9c09c8cc1023a12c49a740f58e964b92078d375096503660428497067102fe22583a6809f510c5a24047807e00b2019c005009e00ccb0790772dfe011c019907701c901de15c83f516661072019c08704c6013c01996150c12194403b8d550bca5a941c495b511c61734b208c1f07e21c9420b4077809e00ccb0a80050076449a019c04f000a00cc17f92d92c82098c0e78abb0b265a34023c03b14a100ce328838d009e182403b83d52c8202ec33d8043094600cc05f8263008d02feb4685211b79011e6aa864d008e449a03bcd7b072d013e0278087035d013ea8a90772c1e3b4c328950d09fe5a241c493912c8200bc03b8563120100ee2d58461098500ce02787950eba19441c68033017e03c40a3968901b235ac01d939081e300cc027878f0f2a159c50280052b6a3554b769002817f57c4019c04f0f2e1e3c3ca875d0ca200140198015004202fca62968507120fcc0968d5509fe157490b800d224e06648a382d08067013c3cb87950eba19441c6800526f214a40788033007603d40a3882481eb19441c69379009e1e5c3ca95b501e903c6328838d26f2013c3cb87950eba008c6fb80f12c7e5a2407acd5508e9013e09786510cfa0e343048d7b04c6051c0278b7105fe00ec07a412f8ca2219433e40f5a5b204bc0e781dd01ea13242c982cb1aaa25d22a7c4092982240220dc41b0a9e10847a5460f97b201ac1c94147992a2404024825b04c603947dc8397028e) (ReplayFast.packedGroup 6 0xab663982a5a74e2e42123c6690cca2272012c08506721c74408825705aa059c24385fb0c8218d49b1844b05a20094465855111c21d2c75741d98d060ce423b419f8baa0ccc2dc4119820249742e7912b08f500ae2ff802a800b54549b8819f000a4aac08c8085048e07641838fb8848f365c6b48c1b054a127425084211ef9046600281b72cdd0016a8a800481830b3c3588260800b0304002819f26e2021408c82470e7e0fcc6cb84fb00fe0ab428b424781822404001840283d3118c06740c1aa2a0304204800312010306a8a819f26e2021408c80c10059001608c8387033e4dc41cf8373000a00b46f487d6800b02140028b0f05ce0edc2f44119870e067c9b881190032116c1cf808503d20cec24b85f90c4e37a482941e98032116c000839f013e28b45af806d0bf249e46f48f6082330064268819f26e24ffc08c846308920e8419a833b06ae13ec29e8783010a125c22883172a6e091c0f482f3065a0c9c9fc830f064104660cf93710002046427d808507f6125ca8a862687f7000400c809f16b228b45af93a715f5046608c83a087e7240420485890256153c2e785ad279d04ae38c881d005a1084095438787a6020a0dbc0030811067e0db908b0f221d04385962507e64ffc1c393cf08860844006819f0ba106de1f993ff036e422a1f9d5151201010e10c85dd08ca345c0218b49265a14d465f40438bba0fec10c84651a2e343c0fd9721114a2334b948c1d1142235c2a382e10c9e1e242358cfb091a33c4062865d08820fac1f98407265a32fc3828ab5294e24cc35084a9093a124428384ff008647a436f905c8a0f47c428a91ee891b17741fd821908ca345c68781fb2e42229446682e10f12570a232c3fb0bba343c0fd8cfb0a823214451888908ca2d2490f855908da4ea43a386a12c6a04140da446599f64cb465f83fb1a1e150410c809f0bba07ec64288a1252205c498f8aae87f74cb465f85dd04320fec5a4853527fe345a1fdc2190bba4dc41708d1708c633ec2a683df8aae47621eec6c926c647f213dc50d051609ec52b43d985f60b94286828b27e6295a1b7d54505f61afa171c36f05c618a21e9ccb700ea545408883de84c71e4c001874080eb01d41ee826280eb146c03a83d9091e3ee4408800680eb146c00083d9005a01d4213911c80eb0f7403a82638d2e15aa03ac3fb07a6098c251944307b20f740478001005a102421380751dba000c70843fb87b22402131c3d907ba0e7c1fd89010e3a0004016805d00923ee420484270c4e000c2258edd04c62d92226c7932d762044a7143fb87b2240402488110ace3a8c0d643f18c5a11341744393a886128a18ac18d0ab50c262eb856085b301ac184424d8b3611e2121c053091a17fc34541a586a6006467e94c91a85014e55e8053049a069469a94d100a7014c5948d3a80a7183c0298243062a01fc39482d8862b349c635860f00fe2f643a68d3a85b30e4c0f8807f05fa2f6469d8ca90bf655aa121c60f072601fc673878b04860502029c60f00a509363f08bd8834b34ec591839300fe11ac69d8ec9115621443c481f917b24fcc94e8c2704ae339a0a0c1f306b6212c3f1971b2af501661648113003100d62348465074500ae13980ce80071cf402c802b01760694a1d83fd2a2a000ca4884390a0a3b52015c6c10d861cf40db92830a2a141c02c82b32a2a0aa40158523094e20ec1f88a59049a0c542f183e3006a0502015d515005a0004154800d051200ac82a947d239a439488e849311062d7c1728afa836f01640db855f001a15d20dbd43b0b9238041ff83f900b21cf42af86cb0b3e04b432e81ad04cd01662aa805928760ffc0d2c015291d01662aa873b0e7a1b0c3608059062a177c39740598b4e1b040db88110aaa4dc413395150566083c02c80211bbe0b6202cd51507f6510c5e98059034a530416ccfb9000e41d4005802d0d3651f20dbc5550e7a06da002c00505b114a60028528841300141044607800a181a173c00505cd013e002804e8d230014b33407f800a01fa003c005000d068e00281a28baf00142eb468f800a29da098c0050261006600280188223001408840cf800a033a2e9c0050ba51a2e002899a810300140404689800a5832342c005185115ce00285728ba300142e84683800a3cf233fc0051eb119f60028a968cf700145684679800a1b622e5c0050b9519de00288ce8b8f00142e341d3800a074a33ac0051c9d11f6002847c891b0014246466b800a2f7a2dec0050b79199e00292ee8a1f001428745a5800a1692330c0051b4d133600284cc8b3700142cd437b800a0dea32dc0052bdd15c600285708a73001429c41e5800a0792291c0050a45145e00285168a27001428940b1800a02c2121c005048502be00280ae879300141e444bd800a12f2253c005094d129600284a483b700140ed4659800a2c2a32bc00523550d460028350891f00142474489800a122232ac0052a31194e00296688ca30014732460d800a1832309c0050c25193e002879a889f0014227464d800a2c821f7c00507dd192e0028a9a8c9300145334637800a31b2316c00519dd18ae0028ac2875f00141d74629800a2b9a311c00515c118860028c3a861700141854309800a0c22174c00505d10b3e00282ce8c3b00145a34617800a29f2304c00518f917760028d128b8b)) (q (ReplayFast.packedGroup 6 0xab40fc82870d62147415082e785e2033a167d2590dc6052c72885050d2a58fc06342ad8d6213a414381f91162228c47080f50f0a38e41b1846b055a1a1c167891702cf2a0c5c38166859f0a1c156846b0d6213a40fc88b111462224256846d114a233444f887311c20a240b986c90af2475c28284ff0dc6052c728963f070638143058a44855b1ac4274828703f222c44518889095a11b447080f5113e21cc14481730af22a441528adb05420bc48a442a5a4b21b8c0a58e510a0a58fc56342878d6205cc2748543074a0b24a9382458bf6294a0f7c2ed24e105ce2a0817283bf1fac07e84292a4e17ec525417389d21e14358828902e615f44518889095e12b423681de83db1d542868adf1479077e1b88d972876077c90f8627025a0ffc8de41df810a414482a8003081a41220b9c4e90f0a05f471c817306e2365a0bec1f908be113a0b9c579034602c42748785116238e44518371111212b423681d902e610642454173810a0da418a9126822b13a43c285790d620a240c7811503de1514ad880850bd238e445188a10d920dc44449291095a4b1c23681730162068c0be906103b313fc03a80b323bd05f60c785790006157c230845f27960fba0b9c37105121b2408a818f010a41440018ad482cf095c52b40f585b6047206dc00502cd02de19992850c6a23e439c40a182e64b8c94d40278d5a03d2012c025004e02dc21e800503da11dc00c9363100214ac95584d10a621e6430384a500fe1d7c30481d90da64acc143870308de1d6c81f82e7083222142554025816e10f40138531059e009405080db154a00640ef96450559036e0138005016e10f429886ab15022414013800508ee14c4167812715164e9c1b98c7119021d7c02940a1804e02dc21e800525561b2416791e10d1e2044482851b00d63d92012c027000a036c12281d9004e001405b843d0d9214c4012812706e2009c00280b7087a4aac3648a81010a05f4b6f80a12aa909160138005016e10f40b3c6c902cd036e53a80db03bf14c41678c650032109417d8b9081b70b3c01380b7087a14c4b228c73054a006205bc1df01b61e2c1678245016e0d3401380051a3e5b2c37041df81b609141678531064e38240ef4327909e1f4419a8027000a02dc16780db03da2c940be8fde83bf0914aea853101b61e2c16780b703be0e7c0138045064d0cd606d93a5059d036e12280b7059e009c00284770c9a0cc419a884f0fe2027c06d8018866b009c0028477016e193419887811a3e0b3a122c027000a2a041228616864f2c743af8b1a85e71b4c26b95c0848b02dc16793a5144102de0ef82cf03ee0d340138005016e1d7c298857305e60c9c30b959b03da09143ba4327804e077c05b95d505e600142b985310ebe10bc0c7839f059e07dc1a6867b06b6212c470804518e64d8c2788c0f0ee901160fb835b1096238444887e309ca04eca7295b9253e12cca3596f5008a01942f6838529e6496a179c02703be02dc298875f000a2a046408e9518f502de013800505e618dc6388635059e18dc0f681f7069a14c405b8ec70bf62e3a179c027000a0bcc5408027000a11dc1678e090a610bce16782f3079e14c401395d52b365c449408a7885e71e0416780ab0c2e1294a5580ce83bf14c40ef8027000a2e74179878b059e07b41938d1f1096213447088cd066a17e43ac875506724d8c27686f28673077c5c8433583be2e32193c1df171a0b3c17981ed111e077c013800505dd0c3e355801885e7033c0efc2cf004e00140ef847700fe1e0403786070c2e0bd40a084ef0031077e17981ed059e1e2c2ea957b038a009c002830f0d1e19fc33384ef03bd0c3e04185d503da3d8a179c2f503da009c00285d501061a3c7b142cf804e0b3c0f68005088e112436493630c6a4782013c02708920c9c0138197004e2e4417981f9061e1e240f693f320d25222193c2570a621334013c2f3004e10f4193830f03da4564481402784ae009c1df8a5516da0bcc18781510a610c9e2a082f2804f0bcc2a0824104ce0c3c0f6853105e613a4aab88a5119a16d41938aef061e07b429882f309d2555c45288cd0b6a227c94c88ab0c820d0c0ff841103f202a470597251d124b14475808b004e082c4968a3b026e23ec0b68b892e521ec40d98b9d0ab22e52193c3270a6109be030826e864f0bcc2748327087a39548ac8327864e0bcc27481ef061e07b42a29535114623840c7879304ae538c29486770d42303a193c2f309d20cd419c832708790ce672a82f2866b0c9c21e93cd05e60c3c5ce86ab06623a82193c18f05e615142b381ef061e07b4a9a88a5119a095c1938b9d0b6a3042193c6c9061e07b48be43218daa0b94190407b8bf601ea190c5fb20090c3e28982f30a620b3c187861681bf027c06f431789d20062187c0cf03f2195c0ac41d9810a0762179ca7b05e65b7c5cb42f38b8a10c45cb81ed024e0c5c21e83210b8a07b42188b97061e0bcc7b1432194f601ac213869e862f171421881ed14f6095c18b430f8b8a07b42188b9714f60c3c18bcc0d015250e43e888d10b6a14c2187c257005e132a179c06b14f507b6298846305e610cc2898005088e18d40f6844926c6135caf141ed800a111c31a84d10892108c2a6936307ba070c2c381ed25660362179c51308c6181c252875f08690b9e44688952391) (q (ReplayFast.packedGroup 6 0x18d4115800f00361aacaa883db11ea23dcade88e1119a0a5401f805906fa1d7c2e3915280b3113c31a829100360f6c382800f089e1df413e86ab0e6623d447084c305e5006e007822b089e006c99680fd0a6e016414a9389261602c40d1952909a5016638e8055004a18d435986c922cd006e007822b089e0a64320801b0c6a153499680fd24ea4b0c02c83ad08b611bc1be875f0521006e22782990c820a542c6954e801f08ac19e844f0efa003c14a858d0a86006c05883ad0b06240c31f936b113e424439188590dce09f200dc22b064a0f6c197802504ce30c47ab400f84560c941ed832f004a113c100863500aa0a6400793332502587c09280fd27a649d41d6400f865e009419283db00aa0a64100832507b6113c31a817f20560cbc012928101fa49d41d6807b0036003c1ff843e80f708049999379054e392202ac20102fe4cb418c831f186204043b2876721d61d8412a80550f66207c153819880b3113c3be81b9045500fe276866c802f1ac427480b5002e00fc02c846d08fe03d403d80f90a3a522445188e1018903e63588017007e016423680b508fe03d403d86d31f2901ee03d829081eb0a241468369143101ee227845f27d9016601f84e90f0a016403d81f9050e52242c0921f0a5a10a203dc0170d620a4403d8e1b045501ee00b8291089e016401f857909fe13a43c286b1051201eca2c88e71126518c0ef86c903760e9203dc2f10571016601f8579002e13fc05a84e90d620a24451889f11c203d402c82910da637b416a8369090a1b241d2807b23f23b3412340f5802e1ac428e82e71bd901660fc803f0af2005c27f80b5020a13a414481ef08d603d455386d302ce016207ac03f002e02d427485790d6201ec16a8ec1018b5a8c37c407b89fe041414496bb00b31b2424a403f802e02d408a86b1051209942858503145e11ac76082f10335005e08a84e90af21ac403d801704ca140ca4488a3113e238443980f514461b8c0a58e5124b20e0c2828e052c7e28aa00bc07b00b202d408285790512045c00b803f1ca249640b9925d0a0a0f2c07c802d060e124c062403f851215e405a810500b201ec08b8017007e03e40a2416786d24a8a0a2d5150002207401640f98162068cb52951503b100fe27486b10512316c135846106d23b2445188a511c2233407a81ed2039005e4578173050209fc36d8017004203e40a294d90a0a01d4b1f803e822f01641b4807b016a04142bc84e9022e500429588af29fa39f40b9822b1f2a1b54542407b80b201ec0b38117156e50020b3c05900f60da423680b509d21ac414480c502ce05dc88c85b282ef07bca9385fb1481059e1b4844f2e160d02062c7eb02ce07e406284290c9614b4ad7889b1161059e274878507b603f40bc852d0e0e144444a889f116205f42be40c586d213a43c286b108d65224451889f114a22244708895119a40740ef87510eaa14b428886730956070421393b880f7016405a811509d21ac414482650a0652240f788a3162e238407a8a23018a495492e82d500f61be2062ce7d265a24aa02cc0b5022a13a414482a1053e0a1c4558851048a495402c8a370a0624344878853162e095c5c38a1e80b30a8412281010512495414f82871146222423686c9016a041427485790d62031402c85c30a56059c2554059818a1ac427480b505121b24150829f050e228c1228101111211b40bb84ab0a860ab402c41778af2041410681678162476c8f0851502ed0316358857909d202d414486c905420a7c14388a311c203d40b382a5048a49540a588ab10a222240fc846d020a0e2415e818108c215042558363018a214c02b834104b60cda062c059124e07bc55881ff03ce2e1c0628a6a848b1ac4274829f050e228c47082890d9202d40828c5b04a60a3412242bd8d6213a414f82871146238407a816705420a2436480b5020a040470b825305aa091647986f9048a0162152c5050346475a14fc115074a099414f88ab10a2214c11581ff022a099422780b5020a13a422f868726660f6a14fc3a50a86113c2748785053d0a8614486c9016a041427487850af21ac40b9816705b6047447388a7050e113c1d28543053f117c2be428789d207e4a4495730591059e274828b0a1a245c48c8a9108d607bc3438167150905ce72892590a0a01d41c4803f87960f44058803e816b13a43588173050e02d42c588b11146227c455888911c221cc42884ad01ea11b414f82a1074a214c11542a18af20a844298a8506821b8c0a58e5124b20e0c2828e052c7e2a8a150c2c9054a2a4214fc0b502e613a414f82a105920ab60f78ab0854305cc05a829f09d215e427f86b105121b24143858b116222ac4288853068211ac8eb429f85120e9411584852a720a4205ac2890d6205cc364857909d20a8422783a5016a13fc0ddc63523f102d60b982a1074a0a1c14486b10d9217a404284e90f0a0ab41458481053e1b5408e951707b623740dd882f057a09a418180b4855b113c144808503fe04b42bc814b08be15f434388a307b622243b084ad08da496472882570a0a0e2406342a1850e13a42bc86b103f222c4451888911c212b407a846d055a143416780b1034658c415042cf8d6213a414381f91162228c47080f5055a14340b98889095a11b414486c90bd204b4042857923b60a8412b82ce8543) (ReplayFast.packedGroup 6 0x1640028089017e0234174862d09be1a141a0818700d6132c182830705560ba493687c9112a30c49db8596811b01640028089011a026c0b98ab08137001402c808d017e022431a918f11a2026c1d391110199026e0028059011a022404d93831551026e05f800500b202340448635231e232446b84570e0614ec81f86ab19d1023668b82e11a120864678877d0135007e02c839f000a022468580e701f2007c06a8d171a1208640468cf081ab02fc2fd81350c6a463c46888c90fe21f44422887111ae1ce407e809f014207ac5cd80d5085a33ac03581c10e06592cb168631220103f61d39273019903e6174861d055618b426f92730b9a2262073c75f000a0164685856512020dc43ec812701ce118c08b85dc81cf039c19640bf817e0fc200fc26d0c3a2d2c59e801f1685039e1748205071a18d48f44059800a4a0408a80e70ebe047c044804302ce322492c838308da01640b082fb020e05cc07e810f01f105ce1558205151633ca083c26d0c3a419459e40f98a9a1aac44384ad0bf6222c174861d0fa61fa4035809f2031016607c81070ef6003c1a0825b00b1059e0448975020e05860078341144e171c0508aa2817f118c05f4135840a028467940e7a502045400280e681f70224174818706820aac166806b1ba5039e02180892d6a045c4ba85fb01ea18d48fa81db2d26039c8fc95cd0d5632e41968949167e2a9407d8cf4822b010c0448005250213ec08b85fb04ce0454a8a859c822f047c00c8187068218741558fbd0599045604485eb03b60d441eb80b307a2153c204944307fa57c40958019065a41d42e593a719e9041e27880fd80320cb45458ce881f32ac42788cfc81eb2ac410293a71a09039e0128fb5060e1ab489986c7225d022606783f501122f240028bcf01fe039c07a8bc708c618d41ef40f59482023c07a84f1178503d65e18089179229040028bcf01ea023c06786ab03865c445e2875f1781039e0448bc9000a2f3c067808f0f060fd457a81eb0a1218d429a83cd175e4cb45e387030fe607443708bc108823d5c13a83ba811b1c0c0e8408981fe02340448a40811b033c1fa92bb1146224423580f5011e039c1f5837717822904046839281cf2f3c07c8bc7019e0fd495d88a5119a227c43992072e52039c5e040f9979e033c1fa846b03f2023c31a932d175e1c1496594a681cf11045b94089811e13dc0738af5019e0fd495d889f10e611ac0fc836901121862073c18f0a12033c1fa846b000102361c1838922dd022613380cf07ea11ac0fc80f5073e023c52083690aea13dc090808900ca071409a813b07aa2f14046863f01cd03d61fa80cf177e11a41bd861306f2020c7b040ef81063d8a00fc01f23c5039e1fa846b1782032e1c4839281132f0c04483f508d60b543c484eb0c86228c45288e1244a1bf45b9808f29762f141fa83790f1215e407780e681130fd4036846b03ea0b545e184eb0112186404740898196017c032892f126211ac0fc82d50f1213ac321934f1146227c455810711c221cc04794bb0be617b40448267011b2f140658bbf08d603d40468b0501cd03d65e2892f177e0d9421b80e7aa522f02044c7550eae18ec91987f70d4a022498940dd88d6162c520861f155d036610d9488818b0d7c06e40b595f62d7c516835700324e9c5ac4095870e3c2a01ac035072e119c130404d870e013203dc0752555007621d801c80b336ac5514027800a1b2200fd11111a1006e575800515c5003e0078265003615ec00f844f052a321445288cd08be0ae4013822b04fa16d403d4027889e006c14a845f069a009a00dc01b001e00141d28d71003603f4007826501ce08aa013c22b003e130c481401f803603f400782650a6614fc14a80050749006e0078059074a006c06c84508037006c14c844f004e007c95596a104fa0ae4268828b123e2374190401f803e113c22f8294804f02d402c83a5001e099411592a51092235c19886ef089d007e2278059074a006c14c800f04ca025414a801f004a03141158331004d0316227827d2d420ae42da8b2f0515007e007826500b20e941998095052a113c00d82990572007c11580278c6a4efa00fc00f04ca0ccc227827d0b6a17ec35682f11196009c470852b003e1be204ac059074a113c00782650a16025405ad32d07b5025692088a111ae4a4444f88370a961c1419587ed256a4c8c96d84b10049016600d8299001e09942278005052a15ec22f8549190a2294466827d0b6a0ae200dc059074a4cb41ed801b001e0994002857b052a15242278c8514be22aa02cc00f04ca113c31a855304ae003c08f822b05720994227827d098617ec6458cf68037095c115400f801e009400d829504fa005c228401b80b2001400786c908a200941d2827d0d5a006c227877d0c6a153439891fd0aae03f4b8883ad0ebe0a440b089a680b3001400786c9004a0e9413e86ad089e0df431a845b23c1006e00283a50e0a0f6c38180fd0342006a007c44f001e0a543c4845f00b20e941b4827d08a21504b7784e9045615f412b88a505720a6446685b480b3113c007829508be1e2431a854704fa0164228407b84ae0a6200dc01b08a1003e2278005074a18d4007844f2d42095c13e828b05720a642fd8641123e231c16840598d5613a404a857d0ea6228401fc8d7207d003e13e8451089e)))) (q (q (ReplayFast.packedGroup 6 0x20404d8005001e02cc12b8a6b24ca232c066c809047102ce0388024815f1b247ba409b804a001452980718d5a01360138f74809700d40128021000a01d40378273011e012c00f804d001e11d40fb84690d5a026a026c4f900da4d3413c404b80de023c03a8035004a00840028257009613e4036841304f21ab405793f6809701bc0478075000a003c23a8a3908d21ab48a693f6806b008416a82ca80430e7c30980210056020c025803500e20084015839f00ea01bc12b852511da08dc03682c71a5a104a01ac39f00e2008401580b30b5600d41cf804c8167007c27980b31b7245ecb29915911c60bdc00583310646336cb3a8a3e81670e7c291409b8c22071a03bc257170901c6020802100560e7c12b804d00ea01bc1ac88ed046e01b416384130c82102a037c06f00e2003a03ac209019d013630980830097139c7b5404180420e7c00f865101560f0c020800f0ba64e7431184e720f901061cf8613005602ac041803509f23daa01ac0410ba601c41ac40218a4e023c0108267006a09cc1cf86130106097c7b54035806a0e5c25f8261015201bc0fc80d7244a229433e857f0f2614ac3a2870d0a5e105a010c03500420e5c12b801f030e3702010c39f0096023c01a861300420b5412b804d011e007c17a80350b560854139808f2ab6228c404800f00de08d2025c257003e07ec716402184e6023c0108257003d008601a878b06b637047a7884b0746351c404806f138a2f4a003c4fb00ea1344002802104ae007c2b9951507c60e0c003802d009601dc00784c306ce0cec0f9835b0276212c0c98891096d01de12b83e30706012c0478005003e15cc03b82f500d6050203bc25707c60e0c025808f000a007c31480770f722b142b1809a80ef023c02391eb00f1012e0168001000a007c2b9804b00ee02cc023809f001502ce0fb835b109622440598e4d096a124400c9633148d02ce52496330a3901de0fb800505f20504259835b00d62fe45f4884b109a033c35588e1119a1bdc3aa94b68097007c00784c300ee07cc259835b2c660c2a003d51504ae001c0728fb880430f44a2185eb09f613440028257004241d40d2801f0b3241d400c965d1dae138c02596331a8100861e8944306a2076c1eb80b309f610241fc83fd00424bb448085572be204aa05ecbb7153201ac27e40ab8156011c30982d5017a061c47184c3249611a413980cd24ba49640809281036a139c43f8168819b184c26a91d2817b02ac00f8153004a011c16a88e30a0a140410081b11056426470b96b3041e11ca055c047003e054c01282d50246049447180ab0a0a140410092810dc620ac0a58e170ade179ca1483988157061c023924b098611a40aa80470c26020c1da4047819a007c0a98025015641d4471804705aa02f490b8d332572545406840bd819a007c0a980250156238c16a804904ce049409180bd0d2a4884a67814d0422087c306838107d1033600f8153004a02ac26188e3056e41d402382d509fe08049408119000e128c000824101320534a8a92b9021a3bc46cb823b031102ae00f8153004a41d4471804705aa5a2c69980ab09fe29b400381448157007c0a98025041e099c47182d5078e02acaa5821d16121db42de40ab803e054c01288e305aa5a2c6998187098641d41b480470b56355423582110d8a077424a404785aa0da483a818711c6130c371882b0296497405584fb0b5611ac7a9814d019a133c1e58046819b01d427d8675041e0844065c861272102ae92e827724b232241c8814d041e06d4011887f2775023603584dc8113003401240599eaa01d48d84043917638ac3cf86a7083d007e00f80431556007c0218d0f04420224066808d00b24e9c05580cb19fd010e066808d003e02243c480d303ea4ea4aad88a3114a238446680430bf60bec16f86fa8087023406680d303ea007c044821900d6010a069c0cd0f12023400f80890b1a4ea4557800f12362474552948901ba17ec4528e832a4e489431d863d0d4a1aac357826f0ff62ac42a08369144e037c5a0809f014a019c0d78109002102ae1108aab151633b2021c0431a12343c3c482191bfa14bc5a0889f27e64d5c5a48895183a07040558cf108820fac9d094271a2e506c65f40cd803e17742e0808d01120ba40fc865902b20d02046c01f011a14e42e0408d8a72007c1108d0f0112127c02c8aab274e33fca94826680b3007c0ab801f27c2022402c82e90b8201fc2ee865903c60d0202cc01f01064f841bd86130112016410c8ce500de3daa02cc01f00b208842d58ce1084a2aaa02cc01f0ca2163404193e106f6184c2c290cb11461d544709005249602347b5401f80b2007c044808d073a01ac550408d811201bc1114059800a007c0448059019a17f40298635011a03ba066c01f00b20234066800501aa0e7402980eb0c6a039c3388b3b11a21f444228cdd01a6035c2a6840f03824e841ef8cde81ab03341b9801f00b2023400280d50222074c7b140d5803e020c00f80d481cf023431a8b9a81ab01640468f60819b016400f8127011b116c17f40598032007c03f82e908ba0dcc093401f800a022402c801f0ebe023406680f51a2d0336b5a80890c6a026c2318219019a003c114832d017f1aac0e1409b89464754a21807507a203948fd408d85d20aac2ee868500321aac07d401f803e) (ReplayFast.packedGroup 6 0x1e0c2fd806f001e0dd417d8093099200141de8635007e19bc46588e12b725914151403f800a0ef43c187530c7e0ec43af8801054614acadc819711be1aac01f40938096117ca7484f71146205c47087c4807300e404d801b0125026e05887830bf600e413380af14ca0bec265809b05fa00943a681968137299449d809a815f5ccc05880af02a2244c235804b073e02ec21785fb0072099ca4495271d060abc30c88a3114a1d5431d863d038a029c17880b31122233401286710b7600dc530943501e612e2057c0b10f0617ec133800f05f631e426580af078102ee05885fb007202ec02580bf09ee05444e783b0817f02fc00780e314b902fe229846b076102ee53283b3151630aa059c36f05f60b9413d40b18072092c324845903f20bec2308120815f0bf4012816b032d00e61338005015e00e401282f101621ab4059824b0c9207c489686212c8a02de00d807e816700e401280b10d5a00143648635089502c60028a6b000a0a6c1de93a7151630fc617875f0036309a057c7830ef60a6a04dc3b3182e07c4ab5409394b630941ba807f02a23082046c07307d1020e61285fb00fd02067868233045a427a038c24b00d61922028c3bd00d629aa027c3c500d6287a025c1f903ea003a015c26700562dfc0258aed147200145c280cf011e006c0d08b7516fa065c27886ab017e5c445bd875f16ed012e0158b7f000a2e14027804b0aa2065a027c1e90825012e0158b7f0096007c0478413000a2e1406780b7004a5a8451c8b6f2bce065a025c02b16fe00145c2841300934e94067402b84ce065c51c8413019e11ac3c4802b15da15140878521035d00ae20981f9019e1e2423581ff1472065c32180491146227c5c288e110e60d843c9805b2a2a0da4941808f00360484a5d8b7d16ea01745bd920716ee0e241f2802b025e0bf45b7402ba5065454012838b0056411c089862f1d61012620981f9019e11ac2a1808f0d56059201dc04f01620c2417a861a806b00646af8e8906a500b600e807105aa00ec01682b3089900b601d803500e20b5401e802d009214ac26885671d4606ac6fd84ff0ef2012c1a482570c4a01d431a80511e165512028c45f00a101d6067806d85c60bec172850c80a315f445088d70c6a3c2c1b59659011e1d4c3758730807700d403882d5007a14ac2688105003e00ec2ae932d00a201b464d4051806a01c416a803d020a0074295803b0ace06ac751826718fe079c092855d2442533c95c814d042213041fb85190dba087c2d8403b86d2130c00585ab030e00ec2c9404b806a00f40168049003a024c2268567024a014402585a1019501c600e800d099501b616e96e719410136098824d226610847dd404b905639442f38050805b01b401640398352099a016c675006a00f40ed814d003a08442878039006a0f4405d8c950bd614ac268810506a2194c27f82830252048c2ba85a51b465314b4384cf026600b409880b108f2123c1268c130fca15dc83c402d805a00047dc84271b2e538459640358a0a006c0028053009a012400e806d1022099c92594430fba122401a86ab0566012a036c00d0039013600e800d000a006c0298613009213444088267003e492c3ee81bd009a0cc4aeb808100f9013600d801d0a0216e42628c7f0d29012e408801b249601fc309911f226219a489940278bf613d200ec025004e0014364801d00362044133801f22b2001c029955d2a9100760158027060e095c0268589009600e42f0801d0811009e026802b010a009c34a84c509fd009e0268085025a14ac025802b004a134403680c704ae007c0c292b9029a0c1c8ac94fd004d01b621d8408809b2404025cacb005500f600385d0806b13d4047402b80724b4c95685a3005600d404281ab0bc214142c392b3279e102201ad2b90e8e00ac969934b070e009401a92d11656014c1978329007a502400f403d87da2a540468bb0806b0e1c9a592d3257200ac3a38039243a1c245b3803516a64b4201acee90e2239740a78e5b01c2379a015c38726962b62013c5751976057c1a340218566009200dc021000a0e7c309801b004e01d40378273011e00ac00f8035001e130c13c84f903e6481435581bc806b008400d8027073e184c037807504e6023c0158035003e00149bb846908ea446c055800b066201f201ac01f00de023c03a8273073e0b5401a803d057500d60378005001e09e427c81f3240a1aac0c8402b80ea1e0c037800504ae204403e96a105aa00ac0078279080a104c27c86d50c820c04391927a805701d43c1806f00da11a423a8a39147a0d0c93286410daa232c43a88e10e41009e013801b03520082013c39f0106009c047801f00560bd43ee800d003500ae1cf80830c2602040078fad0c51009e1cf80830042001401382d51022056c00f80ab07520cc4005402780360e7c041800d0fb9006e1cf80830042001430980250096006c01580af02b60a741498f03029a3c7a00dc01b00960e7c04180350fba0c1c0108005011e009c147824304e211a412b8c4b015250e406687cc804f0e7c041815b009a09cc130802708ba0722026c39f000a020c3098f730e5602ba00dc04b073e020c0ad80210af2184c0408f7300e2006c395804c80e30e7c040804b0106009401080050c26026c03882c881370e7c30980210106012c01a87dd060e)) (q (ReplayFast.packedGroup 6 0x132c000800d0bd6001c2ff807f0072146c020807307c5010628d85ff00fe17ac1e585792c26129a01cc38700e619aa006c26708c2001c006802f8a820062006c4f700020bec003804b0af23fb492788a30daa1b4c470825906161be401b80c10031001e22f804b0056190400085fb219652fc27b8da4800300040208039001a120c0038043019d0006003802f001a2c04020800100722fb404780452036095c3558048809f0bf40274049819e00ac320877d091e2b3432d8344808b023c35584f10cb6030c0228acd23fa00b402b4045818647e2020c0390002001c0068c05005e2c1c07f804904f2033c95d889f253222ac23589411286120c0228bbd067e010401586410152382cb9292c511d642440458065026d012606782791282250c0228bbd007e05b495d88a5119a227c94c846b0f12382c9629485062206b43898600808b1b5c01f402f800200bc0068279019e301400396d300ed010612b8006805f033c3be8635000e003401c8483005e2c4c01f402f819e010c163400d800e204400680070002036c2b68a31005e01042f4801d2555010601280010072033c089863517e500be00380db04ae06844088303000228c4017856d004a00e40678041005a47842f4811308c60d52020d1f92be64f12017c801000f099c003800104f200e400f808f05f200bc0f980cf2cba212446b80410ae203fc39b920107c201540124041803e09e420095ed06a9001e1338045000e0104295808f0072007c0679521109a233442488d71096238417c802f0f16118c31a8737023619cc012875500aa3a2c5da4007800e00bc74f8044800f033c0178039003e023c0249521109a2334003802b2e520102024c045011e033c01c801f26ee00045ec802f2a42213446681f30f161a2476180ff08c600ac1ca971300aa1a62022c0cf0072023c00f93770002136401c8001003e00bc0478045019e548442787d11096224417c878b009203fc2318e09013e4a145f393050f6e1d7c0158afd0cba139436980f6809300e4000801f005e023c0248045819e4ddc17c81f30f162c1c57b80ff08c6382431a8af924020e543af804515f901060478039003e033ca90884f10f24ddc017800117e6014c1d584f109f61d7c4ba8be71b2255a2017c039003e07cc01780c9019e03fc64288ab10a2597400f402f805e00942478039003e07cc00080cf0cb6301416380ff274a0e545808b6302fe30c418c8c9b174e09a481795a702721d54a3f402f891e00e400f81f30002033c14480ff005e196c6028d3d072900be2f2801e800300e4002848f0002009401780ed003e0bac067878b01fe021c0d3830d013e0b1a017c001000a00bc3c994e325a606dc946402f8002001424787eb03fe5454017804100a201661c588c11fce387c385826280a3001427f404184ae5aec1818041003a07fc3f596bb004a45e41e380512c4a03147464051915e54bc99e40418fd657ca017c00516d10006017893d005e023c0028661091e00e424180cf000213dca74812f113e228445288ab112a4a44912825700562cd407f80410802101418e83e102e2014498f835480a303fc04784f7000a19843c98483084e1054a13818b2c0e0d543508284808303fc067864106864a6406c80a90dfa3a24475820b0116037c157809d1cde24a402f88050dae04dc3d5817515e500060028b01000a0b1c04f848f000100be00f8039011e0be42658005091e00e4017830501fe007c04782f9000a099c6dc814710161c3c13a831a805f007c002848f0072033c1b48041011e545402d857503ae36e401782c71c12584c5f0404f833a408a01fc257005500e601c803e8087095cb95802a807f013c047801f0086293400780cf16d2291c0f79271007e009405588e314a62874b3a8323147d013e00f80cf001e010c526846b16d2594a021c0430073095c01c4043800a007c0278a9f05de294c067800f274a010a027c00f03ee294c067867901fe118c1ca4043943a01541334039807200ac00780a9019e29340218793011e080c5b4801707aa00940068dfb0285010e0678039149a012c01586412a9e294a01cc00f000a00ac067867914a6023c320846321ce18543be88c9143a235c0d08a4b2d72080a015c039005500fe19e846b03f21dfc27486ab2ae6150c6e0851f066e549c44f86e70e46198c42c4039807e00e413384bf14d201ac0218c45000a312c2318635009e006c612404f80f63d8a021c2670072010c6258793007e12fc235878914d201ac5a08b1125060da4620852f26ae0714b9993dc808700fc01c84bf08d629a40f8806b128e2514189954f2e42151c31a801b010617bc2fa87550c7218fc31d8c2d114622849149357066e1f8c448886f013a026405181c5014e058c61e8389088a0fac21580432e66016201fc297007300e403784c92e6600e401f806b04ce01c42fd846300de132418980510096024c84887550136298c95d88a311c2163c319863d0c761d4c489891500ce01843c19527200a0da4027809f01be0d2c0d780a52999026e3c9804b2c0e1a84b99916c812714ac29787cf0e1a298a037c03900de00fc0358a5b00e2118c3c185fb04ce001453586350ce2232c470809314ba1d7c9558a6109a21b4c37986ab032d024e01c8071007e118c03582670142115c50f81a114c500fe133803900e2) (q (ReplayFast.packedGroup 6 0x19d4a8a8011045a131a003c4cb01ca000c0c6951510ca0224a3786530d2219d400a85d90bb600e45b5803706ba0d7c27f85910d3a3442001c3870006001c00e8024800f002c00381ff0006003400c8811007e37ec3ae800f005a00ac27f92172b06508c90883910292133c3028224801f000c2ad8003004e4d1a003c0030562000ca8180030042002c00c88110006009c9a3844d0ace0112001c00300160064b5d881105a5000e1e980030032002c01f80130076003c2e480410b5216b412e80330c3600f40038e18801f000400c800f0995004e005803f1c62000c6e383e2801f2de403c400387a600640058811008e009c00f801700521ef4007951503ca13fc00983611cc6072c0e681cf0f9e0524001809700464e4408140138026132a00bc00b0002011c00c803f102200c46c495151302012400b802f118600d40ca84ff1e66010c7b640499036132a023c00b007e38c449f404581e20002021c72b0101004e00080950c6a0d22007c00100da132a005c00b008e0014265400b8016004c1c3800e804b371c1f4400b80160092020c2890d9500ae012824100550076144801c800f0904003403d851207f201dc2410ba100de144927c80670a2416b4031856a0092017d023004900a61548024804f0844012401f841e0092006c1250049002e1c38001003e0034055800a801b0014017803d0b1a134400f87dd079200a4108800f0aea00348d983e3004e00c4a7e852b036a0accb09804c8063000410383250179009e1078c31030651243d987670b490036002857504ce007c268803d0fba16341e4802906e20f2c013944309320134b45800c801f00140178fb9000a00f4133801f06e20f2c0139443001d00a60008dc108aa58cc16c86228017002c47182f505ee00a403c402faa2a0fa2014c32323d659d454e4027800a099c0169443257207543a384bd024d004e0a9801e801f0dc401d8126800b00645aa801b01ca0d7400c8089051201cc00780130fd6001428284e700b1004e072825701120a2400c800f00e60c0c01480130a0a009a009d48f25724b3c7a980132d16089a013c289000201fcaae84e71ede009c8fb4029851215b4aae8d96801f00a400280190a0a0224144808501ca095c000808905120d7c014830300e60064946802f291e1cec00180130122003a017c00505121d0473e868d09b605ec80f92551a4a001c69040298032014c03f8089000200a403e802702b500a6000807f05122d4c1cd819f0d5a17ec2d78f7480330e1c044828900320394046801d00ae5a2c01780310b9250ec0149063060500c6017801901120a24046801d01ca06b41ae805700e60d7c00080311d1e095c23e8439001d006604680890512039400c85c90d9208fc12b83031d96001499e84fe8033022401780e50512023400e8001006201cc1af835d06060b0c162801909fe095c8218fd12c7e080c019856108fa05bc84a8e7d08e201ac24d4019811200bc0728289011a0074000803100e6001427d847f1fa2080c00c80b500660ccc3014035803200d42fd8d64801f084c160800e80670e3c83f403190d600c41bf8c5b053a404c1188ef68063056c1189015210100be044865f00e60942015c26703fe204401684ff03660604027401786c20784b054011883649e2007c033006100367088def22c9001e015804b0af200043c28007001a010426885851146227c45288ab1062238494c922510a202dc008800f07721074054826f253a5b0406b801f00ce00bc00c8017004a00dc03a850d042e0afc0ae811d11d6092409e85f70be21a943228e32805f003c025878509a2161445292250152035c03396c104de10741dc839f113e4a6445188e11122147436987430ad223ac12487530c8a191c045804304661bcc0228681005e16fc09340458da612d425c8385027e52a2021c6d3083a0ee402587850b0a227c44a88a311223b04a5886a10b6e00bc3518681059212e43c987472c0e06fc2958511085100be3fc8e2b0f5604fc25d4011800e02dc1cf804b001a1e1402084d10b0a2294912889f2532228c47088910056000417d810b047a08bc017830b0da61654760836d29623a1caaf80e90d0216dc03480630e8617c42b483851c5621a432280ad002100be000800d166e001c015804b0f0a01042688585114a489408582591b72007c44f8873114622242bc8043006e394400c846d005d00de01b8000805f00940608113005e12b2021c38310da313c03f8389075d010600680070056012c000804105f62cdca7488a5244a042c12c8043075e01141858c891af20e0c436807e808b53a445188910f0a13841b694b12abe01fc02e85eb07cd010e59b825929d2227c43992991146238427b82fb0f0a15a4627838319120c2c369874306d9010600385790caa01040078001005602a4003800d0f0a012c7649127114622940c383d911c248941a796c101ae147411986d30de6027c28196bb061e0b22020c00f001a001c3c2802b0096000416a80410c56010c76494f9113e4a6443985691b9a313c118850d070652c4644851c8087001c18b4041800e15e432a82d5000e003c000802b01521dc403f800d0f0a012c76488a3113e22944709299244a035c02e8041049e1d5437d80730bd60fa2020c04b042e08c428694b11af21472006c00d08c2003a006c00105f6) (ReplayFast.packedGroup 1 0x30996000400d80032496002405c40038002184c00240018006044400380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33501 : (runProg 6 (evenMask 217) (s33501,get4 s33501 0) p33501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33501 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7026 u70 70),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R Z4883 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R Z5307 u84 84),Z1923,Z1923⟩,⟨Z2668,Z6272,Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3703,(R Z7352 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1283 u81 81),(R Z4978 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2134 u106 106),Z5576,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6561 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,Z7646,(R u65 Z452 65)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5069 u84 84),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5740,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3126 63),Z6743,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4765,(R Z7749 u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5219 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2477,Z5982,Z2477,Z2477⟩,⟨(R u63 Z3268 63),(R (R Z6894 u70 70) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,Z7104,(R u65 Z28 65)⟩,⟨Z962,(R Z4907 u76 76),Z962,Z962⟩,⟨(R u38 Z1940 38),Z5469,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2712 49),(R Z6348 u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3759,(R Z7397 u118 118),(R Z268 u22 22)⟩,⟨(R u82 Z1316 82),(R Z5002 u76 76),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2152,Z5607,Z2152,Z2152⟩,⟨Z2965,Z6616,Z2965,Z2965⟩⟩,⟨⟨Z485,(R Z4109 u76 76),Z7673,Z485⟩,⟨Z1501,Z5112,Z1501,Z1501⟩,⟨Z2340,(R Z5770 u106 106),Z2340,Z2340⟩,⟨Z3184,(R Z6816 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z694,Z4800,Z7765,Z694⟩,⟨Z1819,(R Z5236 u84 84),Z1819,Z1819⟩,⟨(R u113 Z2525 113),(R (R Z6044 u70 70) u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R (R Z6945 u70 70) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3601,Z7133,(R u1 Z89 1)⟩,⟨Z1129,(R (R Z4926 u76 76) u84 84),Z1129,Z1129⟩,⟨(R Z2027 u104 104),(R Z5501 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2815 63),Z6458,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3813,(R (R Z7468 u85 85) u104 104),(R u79 Z343 79)⟩,⟨Z1369,(R Z5032 u76 76),Z1369,Z1369⟩,⟨Z2219,Z5662,Z2219,Z2219⟩,⟨Z2998,(R Z6668 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z531 15),(R Z4249 u84 84),(R Z7694 u94 94),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5142,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2359 38),(R (R Z5821 u106 106) u124 124),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6841 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z732 15),Z4822,(R Z7810 u118 118),(R u15 Z732 15)⟩,⟨Z1835,(R Z5260 u84 84),Z1835,Z1835⟩,⟨(R u113 Z2569 113),(R Z6088 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z147,Z3642,Z7163,Z147⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4960 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u38 Z2045 38),Z5539,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2859,(R Z6516 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z406,Z3860,(R Z7595 u118 118),Z406⟩,⟨Z1401,(R Z5051 u76 76),Z1401,Z1401⟩,⟨Z2250,Z5713,Z2250,Z2250⟩,⟨(R u127 Z3062 127),(R Z6715 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,(R Z4743 u76 76),(R (R Z7728 u94 94) u118 118),Z586⟩,⟨(R Z1655 u94 94),(R Z5177 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2397 u106 106),(R (R Z5850 u106 106) u124 124),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),(R Z6866 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4854,(R (R Z7832 u104 104) u118 118),(R u79 Z753 79)⟩,⟨(R Z1866 u104 104),(R Z5288 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2633 113),Z6152,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3433,(R (R Z7002 u70 70) u104 104),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R Z7030 u70 70),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4887 u106 106) u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1928 38),(R Z5311 u84 84),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2685,(R Z6286 u118 118),Z2685,Z2685⟩⟩,⟨⟨(R u1 Z199 1),Z3710,(R Z7360 u118 118),(R u1 Z199 1)⟩,⟨Z1288,(R (R Z4984 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2139,(R Z5582 u124 124),Z2139,Z2139⟩,⟨(R u49 Z2930 49),Z6566,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z466,Z4037,(R Z7650 u118 118),Z466⟩,⟨Z1447,Z5088,Z1447,Z1447⟩,⟨Z2301,(R Z5745 u124 124),Z2301,Z2301⟩,⟨(R u127 Z3151 127),(R Z6772 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4772 u84 84),(R Z7753 u104 104),(R u79 Z659 79)⟩,⟨Z1796,(R Z5223 u84 84),Z1796,Z1796⟩,⟨Z2493,Z5992,Z2493,Z2493⟩,⟨(R u63 Z3272 63),(R Z6900 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,Z7113,(R u1 Z37 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4911 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 Z1944 38),(R Z5481 u106 106),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R (R (R Z7437 u85 85) u94 94) u104 104),(R u15 Z308 15)⟩,⟨(R u82 Z1323 82),(R Z5007 u76 76),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2156,Z5616,Z2156,Z2156⟩,⟨Z2976,Z6626,Z2976,Z2976⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4123 u84 84),Z7681,(R (R Z507 u76 76) u106 106)⟩,⟨Z1507,Z5116,Z1507,Z1507⟩,⟨Z2347,Z5775,Z2347,Z2347⟩,⟨Z3194,Z6824,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4807,(R Z7777 u104 104),Z704⟩,⟨Z1823,(R Z5244 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2531 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z6970 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7145 u104 104),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),(R (R Z4931 u76 76) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u38 Z2032 38),Z5507,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z2826 63),Z6470,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3827,(R (R Z7488 u85 85) u118 118),Z353⟩,⟨Z1382,(R (R Z5036 u76 76) u106 106),Z1382,Z1382⟩,⟨Z2237,(R Z5689 u106 106),Z2237,Z2237⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6682 u118 118),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4525 u106 106),(R Z7702 u94 94),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5146 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2363 38),Z5834,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6845,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4827,(R Z7817 u118 118),(R u15 Z741 15)⟩,⟨Z1843,(R Z5264 u84 84),Z1843,Z1843⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6096 u70 70) u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3392,(R (R Z6989 u70 70) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z155,Z3651,Z7169,Z155⟩,⟨Z1235,(R (R Z4964 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2049,(R Z5549 u124 124),Z2049,Z2049⟩,⟨Z2871,Z6534,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R Z7625 u118 118),(R u1 Z415 1)⟩,⟨Z1405,(R Z5055 u76 76),Z1405,Z1405⟩,⟨Z2254,(R Z5725 u106 106),Z2254,Z2254⟩,⟨Z3085,(R Z6722 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z590,(R Z4747 u76 76),(R Z7734 u104 104),Z590⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5191,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5858 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),Z6873,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4858,(R Z7838 u118 118),(R u15 Z759 15)⟩,⟨(R Z1870 u104 104),(R (R Z5292 u84 84) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2645,(R Z6234 u85 85),Z2645,Z2645⟩,⟨Z3439,(R Z7012 u70 70),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R (R Z7036 u70 70) u118 118),(R u1 Z18 1)⟩,⟨(R u86 (R u82 Z908 82) 86),Z4898,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u38 Z1932 38),Z5430,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6298 u85 85),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3719,(R Z7380 u104 104),(R u1 Z213 1)⟩,⟨Z1294,(R Z4990 u76 76),Z1294,Z1294⟩,⟨Z2144,Z5587,Z2144,Z2144⟩,⟨(R u113 Z2946 113),Z6584,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z474,(R (R Z4056 u76 76) u84 84),Z7657,Z474⟩,⟨Z1464,(R Z5100 u124 124),Z1464,Z1464⟩,⟨Z2318,Z5749,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z6784 u85 85),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z679,(R (R Z4777 u84 84) u106 106),(R Z7757 u118 118),Z679⟩,⟨Z1800,(R (R Z5228 u84 84) u106 106),Z1800,Z1800⟩,⟨(R Z2504 u104 104),Z6012,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),(R Z6924 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R (R Z7121 u94 94) u104 104),(R u1 Z44 1)⟩,⟨Z980,(R Z4917 u76 76),Z980,Z980⟩,⟨Z1978,(R Z5488 u106 106),Z1978,Z1978⟩,⟨Z2764,Z6426,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z318 15),Z3769,(R Z7447 u85 85),(R u15 Z318 15)⟩,⟨Z1330,(R Z5011 u76 76),Z1330,Z1330⟩,⟨Z2189,(R Z5648 u124 124),Z2189,Z2189⟩,⟨Z2981,(R Z6636 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4211 u84 84),Z7686,(R (R Z511 u76 76) u106 106)⟩,⟨Z1516,Z5128,Z1516,Z1516⟩,⟨Z2351,Z5783,Z2351,Z2351⟩,⟨Z3198,(R (R Z6832 u94 94) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z720 u94 94),Z4812,(R Z7789 u118 118),(R Z720 u94 94)⟩,⟨Z1827,(R Z5248 u84 84),Z1827,Z1827⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6068 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3335,(R (R Z6975 u70 70) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R Z7154 u104 104),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2036,Z5522,Z2036,Z2036⟩,⟨(R u127 Z2840 127),(R Z6486 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z375,Z3831,(R Z7583 u94 94),Z375⟩,⟨Z1392,(R (R (R Z5040 u76 76) u106 106) u124 124),Z1392,Z1392⟩,⟨Z2242,Z5701,Z2242,Z2242⟩,⟨Z3018,Z6688,Z3018,Z3018⟩⟩,⟨⟨Z569,(R Z4733 u76 76),(R (R Z7715 u94 94) u104 104),Z569⟩,⟨Z1619,(R Z5155 u124 124),Z1619,Z1619⟩,⟨Z2367,(R Z5839 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z6851,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4839,(R Z7823 u104 104),(R u79 Z745 79)⟩,⟨Z1852,(R (R Z5270 u84 84) u106 106),Z1852,Z1852⟩,⟨(R u49 Z2597 49),Z6118,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z6993 u70 70),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3677,Z7333,Z161⟩,⟨Z1259,(R Z4969 u76 76),Z1259,Z1259⟩,⟨Z2099,Z5565,Z2099,Z2099⟩,⟨(R Z2882 u24 24),Z6540,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R (R Z7636 u94 94) u104 104),(R u65 Z434 65)⟩,⟨Z1409,(R Z5060 u84 84),Z1409,Z1409⟩,⟨Z2258,(R Z5730 u124 124),Z2258,Z2258⟩,⟨Z3091,(R Z6728 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),(R Z4751 u84 84),(R Z7739 u118 118),(R u15 Z621 15)⟩,⟨Z1712,(R Z5210 u84 84),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5870,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6879 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4865,(R Z7844 u118 118),(R u15 Z763 15)⟩,⟨Z1911,(R (R (R Z5296 u84 84) u106 106) u124 124),Z1911,Z1911⟩,⟨Z2656,Z6248,Z2656,Z2656⟩,⟨Z3456,(R (R Z7016 u70 70) u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,Z7062,(R u65 Z23 65)⟩,⟨Z941,Z4902,Z941,Z941⟩,⟨(R u38 Z1936 38),Z5443,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2701 49),(R Z6312 u85 85),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3738,Z7387,(R u38 Z251 38)⟩,⟨Z1301,(R Z4998 u76 76),Z1301,Z1301⟩,⟨Z2148,(R Z5601 u106 106),Z2148,Z2148⟩,⟨(R u113 Z2955 113),Z6600,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z481,(R Z4071 u76 76),(R Z7669 u104 104),Z481⟩,⟨(R (R Z1494 u85 85) u94 94),Z5105,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2329,(R Z5761 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z6807 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,(R Z4781 u84 84),(R Z7761 u118 118),Z690⟩,⟨Z1814,(R Z5232 u84 84),Z1814,Z1814⟩,⟨(R u49 Z2511 49),Z6028,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),(R (R Z6933 u70 70) u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3591,Z7129,(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4922 u76 76) u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2015,(R Z5493 u106 106),Z2015,Z2015⟩,⟨Z2806,Z6446,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3793,(R (R Z7451 u85 85) u118 118),(R u79 Z334 79)⟩,⟨Z1343,(R Z5018 u76 76),Z1343,Z1343⟩,⟨Z2212,(R Z5656 u106 106),Z2212,Z2212⟩,⟨Z2988,(R (R Z6648 u104 104) u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z518 15),(R Z4243 u84 84),(R (R Z7690 u94 94) u104 104),(R u15 Z518 15)⟩,⟨(R Z1525 u22 22),Z5137,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2355,Z5787,Z2355,Z2355⟩,⟨Z3203,(R (R Z6837 u94 94) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),Z4818,(R Z7798 u104 104),(R u15 Z726 15)⟩,⟨Z1831,(R Z5255 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2544 49),(R (R Z6076 u70 70) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R (R Z6980 u70 70) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,Z7158,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4955 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u38 Z2041 38),Z5534,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2849 127),(R Z6496 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3848,(R Z7590 u104 104),(R Z379 u24 24)⟩,⟨Z1397,(R (R Z5045 u76 76) u124 124),Z1397,Z1397⟩,⟨Z2246,(R Z5707 u124 124),Z2246,Z2246⟩,⟨(R u63 Z3037 63),(R Z6702 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z580,(R Z4738 u76 76),(R Z7722 u94 94),Z580⟩,⟨(R Z1630 u24 24),(R Z5172 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2384,(R Z5844 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R Z6856 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4849,(R (R Z7828 u104 104) u118 118),(R u79 Z749 79)⟩,⟨Z1859,(R Z5276 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2622 113),(R Z6128 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z6997 u70 70),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z174,Z3686,Z7342,Z174⟩,⟨Z1265,(R Z4974 u76 76),Z1265,Z1265⟩,⟨Z2125,(R (R Z5570 u106 106) u124 124),Z2125,Z2125⟩,⟨(R u88 Z2892 88),Z6548,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R Z7642 u94 94),(R u65 Z446 65)⟩,⟨Z1413,(R Z5065 u84 84),Z1413,Z1413⟩,⟨Z2262,(R Z5735 u106 106),Z2262,Z2262⟩,⟨Z3095,(R Z6737 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z634 15),Z4758,Z7744,(R u15 Z634 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5215 u84 84) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2454,Z5958,Z2454,Z2454⟩,⟨Z3264,(R Z6889 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),Z4879,(R Z7848 u118 118),(R u15 Z767 15)⟩,⟨(R Z1918 u102 102),(R Z5302 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2664,Z6256,Z2664,Z2664⟩,⟨Z3465,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7027 u70 70),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R Z4884 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1925 38),(R (R Z5308 u84 84) u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2670,Z6276,Z2670,Z2670⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3704,Z7354,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1285 u81 81),(R Z4979 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2135,Z5578,Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z6562 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3883,Z7647,Z455⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5070 u84 84),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5741 u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3127 63),Z6745,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4769 u84 84),(R Z7750 u104 104),(R u79 Z656 79)⟩,⟨Z1765,(R (R Z5220 u84 84) u124 124),Z1765,Z1765⟩,⟨Z2478,(R Z5987 u94 94),Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R Z6895 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3555,Z7108,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4908 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1941 38),Z5470,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2713 49),Z6402,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z300,Z3760,(R (R Z7416 u85 85) u104 104),Z300⟩,⟨Z1317,(R Z5004 u76 76),Z1317,Z1317⟩,⟨Z2153,Z5613,Z2153,Z2153⟩,⟨Z2966,Z6618,Z2966,Z2966⟩⟩,⟨⟨Z491,(R Z4111 u76 76),Z7677,Z491⟩,⟨Z1503,(R Z5113 u124 124),Z1503,Z1503⟩,⟨Z2343,(R Z5771 u106 106),Z2343,Z2343⟩,⟨Z3186,(R Z6818 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z695,Z4803,(R Z7766 u118 118),Z695⟩,⟨Z1820,(R Z5237 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2526 113),(R Z6052 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z6961 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,Z7134,(R u1 Z91 1)⟩,⟨Z1141,(R (R Z4927 u76 76) u84 84),Z1141,Z1141⟩,⟨(R Z2028 u104 104),Z5503,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2820 63),Z6460,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3820,(R (R (R Z7472 u85 85) u104 104) u118 118),(R u79 Z344 79)⟩,⟨Z1370,(R Z5033 u76 76),Z1370,Z1370⟩,⟨Z2223,Z5669,Z2223,Z2223⟩,⟨Z3009,Z6670,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z550 79),(R Z4251 u84 84),(R (R Z7695 u94 94) u118 118),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5143,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2360,(R Z5822 u106 106),Z2360,Z2360⟩,⟨(R Z3226 u94 94),Z6842,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z733 15),Z4823,Z7811,(R u15 Z733 15)⟩,⟨Z1836,(R (R Z5261 u84 84) u106 106),Z1836,Z1836⟩,⟨(R u113 Z2570 113),(R Z6092 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R (R Z6986 u70 70) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z149,Z3644,(R Z7165 u118 118),Z149⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4961 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u38 Z2046 38),(R Z5540 u124 124),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2860,(R (R Z6528 u94 94) u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7602,(R u1 Z408 1)⟩,⟨Z1402,(R (R Z5052 u76 76) u124 124),Z1402,Z1402⟩,⟨Z2251,Z5714,Z2251,Z2251⟩,⟨(R u127 Z3063 127),(R Z6719 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z587,(R (R Z4744 u76 76) u106 106),(R (R Z7730 u94 94) u118 118),Z587⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5187,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2398 u102 102),(R Z5851 u106 106),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3252 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4855,Z7833,(R u79 Z754 79)⟩,⟨(R Z1867 u104 104),(R Z5289 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2634 113),(R Z6164 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,(R Z7006 u70 70),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R Z7031 u70 70),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4888 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1929 38),(R (R Z5312 u84 84) u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2694 u124 124),(R Z6288 u118 118),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3715,Z7361,(R u1 Z200 1)⟩,⟨Z1289,(R Z4987 u76 76),Z1289,Z1289⟩,⟨Z2140,(R Z5584 u124 124),Z2140,Z2140⟩,⟨(R u49 Z2932 49),Z6568,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z470,Z4039,Z7651,Z470⟩,⟨Z1452,Z5090,Z1452,Z1452⟩,⟨Z2314,Z5746,Z2314,Z2314⟩,⟨(R u127 Z3152 127),(R Z6777 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4773 u84 84),Z7754,(R u79 Z660 79)⟩,⟨Z1797,(R Z5224 u84 84),Z1797,Z1797⟩,⟨(R Z2501 u104 104),Z5994,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3273 63),(R Z6920 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,Z7114,(R u1 Z39 1)⟩,⟨(R Z969 u81 81),(R Z4913 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1945 38),Z5484,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6414,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R Z7444 u85 85),(R u15 Z309 15)⟩,⟨Z1324,(R Z5008 u76 76),Z1324,Z1324⟩,⟨Z2157,(R Z5635 u106 106),Z2157,Z2157⟩,⟨Z2977,Z6628,Z2977,Z2977⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4135,(R Z7683 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨Z1510,Z5123,Z1510,Z1510⟩,⟨Z2348,Z5776,Z2348,Z2348⟩,⟨Z3195,(R Z6827 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z710,Z4809,(R Z7779 u104 104),Z710⟩,⟨Z1824,(R (R Z5245 u84 84) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2532 113),(R Z6062 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3325,(R (R Z6971 u70 70) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7150 u118 118),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R (R Z4932 u76 76) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u38 Z2033 38),(R Z5508 u124 124),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2829,Z6474,Z2829,Z2829⟩⟩,⟨⟨Z354,Z3828,(R Z7571 u104 104),Z354⟩,⟨Z1388,(R (R Z5037 u76 76) u106 106),Z1388,Z1388⟩,⟨Z2238,(R Z5690 u106 106),Z2238,Z2238⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6684 u118 118),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4548 u124 124),(R (R Z7710 u94 94) u118 118),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5147,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2364,(R Z5835 u124 124),Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z6846 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4834,(R Z7818 u104 104),(R u79 Z742 79)⟩,⟨Z1846,(R Z5265 u84 84),Z1846,Z1846⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6098 u70 70),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3393,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3654,Z7171,Z158⟩,⟨Z1236,(R Z4965 u76 76),Z1236,Z1236⟩,⟨Z2050,Z5550,Z2050,Z2050⟩,⟨Z2876,Z6536,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z420 1),Z3866,Z7626,(R u1 Z420 1)⟩,⟨Z1406,(R (R Z5056 u76 76) u124 124),Z1406,Z1406⟩,⟨Z2255,Z5727,Z2255,Z2255⟩,⟨Z3086,(R (R Z6724 u70 70) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z591,(R Z4748 u76 76),Z7736,Z591⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5192 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5860 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z6875,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4860,Z7839,(R u15 Z760 15)⟩,⟨Z1871,(R (R Z5293 u84 84) u106 106),Z1871,Z1871⟩,⟨Z2647,Z6242,Z2647,Z2647⟩,⟨Z3451,(R Z7013 u70 70),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,Z7055,(R u65 Z19 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4899 u124 124),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u38 Z1933 38),Z5431,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6302 u85 85),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R (R Z7381 u104 104) u118 118),(R u65 Z233 65)⟩,⟨Z1295,(R Z4991 u76 76),Z1295,Z1295⟩,⟨Z2145,Z5594,Z2145,Z2145⟩,⟨(R u113 Z2947 113),Z6590,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z475,(R Z4061 u76 76),(R Z7660 u104 104),Z475⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨Z2319,(R Z5750 u124 124),Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R (R Z6786 u85 85) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z683,(R Z4778 u84 84),Z7758,Z683⟩,⟨Z1809,(R Z5229 u84 84),Z1809,Z1809⟩,⟨(R Z2505 u104 104),Z6018,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3294 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,(R Z7123 u94 94),(R u65 Z63 65)⟩,⟨Z990,(R Z4918 u76 76),Z990,Z990⟩,⟨Z1984,(R Z5490 u106 106),Z1984,Z1984⟩,⟨(R u38 Z2765 38),Z6430,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3771,(R Z7448 u85 85),(R u15 Z320 15)⟩,⟨(R u82 Z1334 82),(R (R Z5014 u76 76) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2191,(R Z5650 u124 124),Z2191,Z2191⟩,⟨Z2984,(R Z6640 u104 104),Z2984,Z2984⟩⟩,⟨⟨Z512,(R Z4212 u84 84),(R Z7687 u118 118),Z512⟩,⟨Z1519,(R Z5131 u106 106),Z1519,Z1519⟩,⟨Z2352,(R Z5784 u124 124),Z2352,Z2352⟩,⟨Z3199,(R Z6834 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4813,(R Z7794 u118 118),(R (R Z721 u70 70) u94 94)⟩,⟨Z1828,(R Z5250 u84 84),Z1828,Z1828⟩,⟨Z2541,(R (R Z6073 u70 70) u104 104),Z2541,Z2541⟩,⟨Z3341,(R Z6977 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7155 u104 104),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z4936 u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2038,(R Z5525 u106 106),Z2038,Z2038⟩,⟨(R u127 Z2841 127),Z6490,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3832,(R Z7585 u94 94),(R Z376 u24 24)⟩,⟨Z1393,(R (R Z5041 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2243,(R Z5703 u124 124),Z2243,Z2243⟩,⟨(R u63 Z3024 63),Z6690,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z573,(R (R Z4734 u76 76) u84 84),(R (R (R Z7716 u94 94) u104 104) u118 118),Z573⟩,⟨(R Z1627 u24 24),Z5156,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u38 Z2368 38),(R Z5840 u106 106),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3238 63),Z6853,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4842 u106 106),(R Z7824 u104 104),(R u79 Z746 79)⟩,⟨Z1853,(R Z5273 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2598 49),Z6120,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R (R Z6994 u70 70) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z163,Z3680,(R Z7336 u104 104),Z163⟩,⟨Z1260,(R Z4971 u76 76),Z1260,Z1260⟩,⟨Z2107,(R Z5566 u106 106),Z2107,Z2107⟩,⟨(R Z2883 u24 24),(R Z6543 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R Z7639 u94 94),(R u65 Z437 65)⟩,⟨Z1410,(R Z5061 u84 84),Z1410,Z1410⟩,⟨Z2259,Z5731,Z2259,Z2259⟩,⟨Z3092,(R (R Z6729 u70 70) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),Z4753,Z7740,(R u15 Z622 15)⟩,⟨(R u38 Z1723 38),(R Z5211 u84 84),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5872 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6881 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4866 u124 124),Z7845,(R u15 Z764 15)⟩,⟨Z1912,(R (R Z5297 u84 84) u106 106),Z1912,Z1912⟩,⟨Z2658,(R Z6250 u94 94),Z2658,Z2658⟩,⟨Z3458,(R (R Z7017 u70 70) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,Z7067,(R u65 Z24 65)⟩,⟨Z943,(R Z4903 u124 124),Z943,Z943⟩,⟨(R u38 Z1937 38),(R Z5457 u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2705 49),(R Z6338 u85 85),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3739,(R Z7390 u118 118),(R u38 Z256 38)⟩,⟨Z1304,(R Z4999 u76 76),Z1304,Z1304⟩,⟨Z2149,Z5604,Z2149,Z2149⟩,⟨(R u113 Z2956 113),(R Z6604 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z482,(R Z4077 u76 76),(R Z7670 u104 104),Z482⟩,⟨(R (R Z1495 u85 85) u94 94),Z5107,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2330,Z5764,Z2330,Z2330⟩,⟨Z3175,Z6808,Z3175,Z3175⟩⟩,⟨⟨Z691,(R (R Z4782 u84 84) u124 124),Z7762,Z691⟩,⟨Z1815,(R (R Z5233 u84 84) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2515 49),(R Z6032 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3316 u124 124),(R (R Z6936 u70 70) u85 85),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R Z7130 u104 104),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R (R Z4923 u76 76) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2016,Z5496,Z2016,Z2016⟩,⟨(R u63 Z2808 63),Z6448,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3794,(R Z7452 u85 85),(R u79 Z335 79)⟩,⟨Z1362,(R (R Z5019 u76 76) u124 124),Z1362,Z1362⟩,⟨Z2214,Z5659,Z2214,Z2214⟩,⟨Z2989,(R Z6652 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4245 u84 84) u124 124),(R Z7691 u94 94),(R u15 Z519 15)⟩,⟨Z1553,Z5138,Z1553,Z1553⟩,⟨(R u38 Z2356 38),(R Z5788 u124 124),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,(R Z6838 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z727 15),(R Z4819 u106 106),(R Z7800 u104 104),(R u15 Z727 15)⟩,⟨Z1832,(R (R Z5256 u84 84) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2546 49),(R Z6080 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,(R Z6981 u70 70),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z139,Z3637,Z7160,Z139⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4956 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u38 Z2042 38),(R Z5535 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2850 127),(R Z6500 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3854,Z7591,(R u88 Z385 88)⟩,⟨Z1398,(R Z5046 u76 76),Z1398,Z1398⟩,⟨Z2247,Z5709,Z2247,Z2247⟩,⟨(R u127 Z3056 127),(R Z6704 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z581,(R Z4739 u76 76),(R Z7724 u94 94),Z581⟩,⟨(R Z1631 u24 24),(R Z5174 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2390,(R Z5847 u106 106),Z2390,Z2390⟩,⟨(R u127 Z3248 127),(R Z6861 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4851,(R Z7829 u104 104),(R u79 Z750 79)⟩,⟨Z1860,(R (R Z5285 u84 84) u106 106),Z1860,Z1860⟩,⟨(R u113 Z2623 113),Z6130,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3418,(R Z6998 u70 70),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z180,Z3688,(R Z7343 u94 94),Z180⟩,⟨Z1267,(R Z4975 u76 76),Z1267,Z1267⟩,⟨(R Z2130 u106 106),(R Z5571 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2903 88),Z6552,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,Z7643,(R u65 Z447 65)⟩,⟨Z1414,(R (R Z5066 u84 84) u106 106),Z1414,Z1414⟩,⟨Z2273,(R (R Z5736 u106 106) u124 124),Z2273,Z2273⟩,⟨Z3096,Z6738,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),Z4760,(R Z7746 u118 118),(R u79 Z645 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5216 u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2465,Z5960,Z2465,Z2465⟩,⟨(R u63 Z3265 63),(R (R Z6890 u70 70) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4880,(R Z7849 u118 118),(R u15 Z768 15)⟩,⟨(R Z1919 u102 102),(R Z5304 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2665,Z6260,Z2665,Z2665⟩,⟨Z3467,(R (R Z7021 u70 70) u104 104),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7028 u70 70),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R Z4885 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1926 38),(R Z5309 u84 84),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2671,Z6280,Z2671,Z2671⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3707,(R Z7355 u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1286 u81 81),(R Z4980 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2137,(R Z5579 u124 124),Z2137,Z2137⟩,⟨(R u49 Z2927 49),(R Z6563 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3885,Z7648,Z459⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5071 u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5742,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3128 63),(R Z6746 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4770 u84 84),(R Z7751 u104 104),(R u79 Z657 79)⟩,⟨Z1788,(R Z5221 u84 84),Z1788,Z1788⟩,⟨Z2479,(R Z5988 u94 94),Z2479,Z2479⟩,⟨(R u63 Z3270 63),(R Z6896 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R Z7111 u104 104),Z35⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4909 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 Z1942 38),(R Z5471 u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2719 49),(R Z6408 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3761,(R (R Z7421 u85 85) u118 118),(R u15 Z302 15)⟩,⟨Z1318,(R (R Z5005 u76 76) u106 106),Z1318,Z1318⟩,⟨Z2154,Z5614,Z2154,Z2154⟩,⟨Z2968,Z6620,Z2968,Z2968⟩⟩,⟨⟨Z502,(R (R Z4116 u76 76) u124 124),Z7679,Z502⟩,⟨Z1504,Z5114,Z1504,Z1504⟩,⟨Z2344,(R (R Z5772 u106 106) u124 124),Z2344,Z2344⟩,⟨Z3188,Z6819,Z3188,Z3188⟩⟩,⟨⟨Z696,Z4805,Z7767,Z696⟩,⟨Z1821,(R (R Z5240 u84 84) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2527 113),(R Z6054 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R Z6964 u70 70) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R Z7135 u118 118),(R u1 Z92 1)⟩,⟨Z1142,(R (R Z4929 u76 76) u84 84),Z1142,Z1142⟩,⟨Z2029,(R Z5504 u124 124),Z2029,Z2029⟩,⟨(R u63 Z2821 63),Z6462,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R (R Z7473 u85 85) u104 104),(R u79 Z346 79)⟩,⟨Z1371,(R (R Z5034 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2224,(R Z5670 u124 124),Z2224,Z2224⟩,⟨(R (R Z3012 u106 106) u124 124),Z6672,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4361 u124 124),(R Z7696 u94 94),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5144,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2361,Z5832,Z2361,Z2361⟩,⟨(R (R Z3227 u94 94) u118 118),Z6843,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4824 u124 124),(R Z7813 u118 118),(R u15 Z735 15)⟩,⟨Z1837,(R Z5262 u84 84),Z1837,Z1837⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6094 u70 70) u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3376,(R (R Z6987 u70 70) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z152,Z3647,Z7166,Z152⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4962 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2047,(R Z5544 u106 106),Z2047,Z2047⟩,⟨Z2862,(R Z6530 u94 94),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z411 1),Z3862,(R (R Z7616 u104 104) u118 118),(R u1 Z411 1)⟩,⟨Z1403,(R Z5053 u76 76),Z1403,Z1403⟩,⟨Z2252,(R Z5715 u124 124),Z2252,Z2252⟩,⟨(R Z3068 u124 124),(R (R Z6720 u70 70) u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z588,(R Z4745 u76 76),(R Z7731 u94 94),Z588⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5188 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z5852 u106 106) u124 124),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R Z6868 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4856,(R Z7835 u118 118),(R u79 Z755 79)⟩,⟨Z1868,(R (R Z5290 u84 84) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2635 113),Z6166,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,(R (R Z7009 u70 70) u104 104),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R (R Z7032 u70 70) u118 118),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4891,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1930 38),Z5427,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6290,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3716,(R Z7363 u104 104),(R u1 Z201 1)⟩,⟨Z1291,(R Z4988 u76 76),Z1291,Z1291⟩,⟨Z2141,Z5585,Z2141,Z2141⟩,⟨(R u113 Z2940 113),(R Z6576 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,(R Z4049 u76 76),(R Z7653 u104 104),Z471⟩,⟨Z1453,Z5092,Z1453,Z1453⟩,⟨Z2316,Z5747,Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6778,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R Z4774 u84 84),Z7755,Z669⟩,⟨Z1798,(R Z5225 u84 84),Z1798,Z1798⟩,⟨(R Z2502 u104 104),Z5996,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3274 63),(R (R Z6921 u70 70) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z7116 u118 118),(R u1 Z40 1)⟩,⟨Z978,(R (R Z4914 u76 76) u106 106),Z978,Z978⟩,⟨(R u38 Z1950 38),(R Z5486 u124 124),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2755,Z6416,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z314 15),Z3765,(R Z7445 u85 85),(R u15 Z314 15)⟩,⟨(R u82 Z1328 82),(R Z5009 u76 76),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2159,(R (R Z5636 u106 106) u124 124),Z2159,Z2159⟩,⟨Z2978,(R Z6632 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4199 u84 84),Z7684,(R (R Z509 u76 76) u106 106)⟩,⟨Z1512,Z5126,Z1512,Z1512⟩,⟨Z2349,(R Z5777 u124 124),Z2349,Z2349⟩,⟨Z3196,(R Z6829 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4810,(R (R Z7780 u104 104) u118 118),(R (R Z718 u70 70) u94 94)⟩,⟨Z1825,(R Z5246 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2534 113),(R Z6063 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3327,(R Z6972 u70 70),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R Z7152 u104 104),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R Z4933 u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z2034 38),Z5509,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2834 127),Z6476,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3829,(R Z7578 u94 94),Z366⟩,⟨Z1389,(R (R Z5038 u76 76) u106 106),Z1389,Z1389⟩,⟨Z2240,(R (R Z5691 u106 106) u124 124),Z2240,Z2240⟩,⟨(R Z3016 u106 106),Z6685,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4661 u106 106),(R (R Z7713 u94 94) u104 104),(R Z562 u76 76)⟩,⟨Z1606,(R Z5150 u106 106),Z1606,Z1606⟩,⟨(R u38 Z2365 38),Z5836,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3233 63),Z6847,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4835,(R (R Z7821 u104 104) u118 118),(R u79 Z743 79)⟩,⟨Z1847,(R (R Z5266 u84 84) u124 124),Z1847,Z1847⟩,⟨Z2594,(R Z6100 u70 70),Z2594,Z2594⟩,⟨Z3394,(R (R Z6991 u70 70) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3656,(R Z7172 u118 118),Z159⟩,⟨Z1256,(R Z4966 u76 76),Z1256,Z1256⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨Z2880,Z6537,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z423 1),Z3868,(R Z7632 u118 118),(R u1 Z423 1)⟩,⟨Z1407,(R Z5058 u84 84),Z1407,Z1407⟩,⟨Z2256,Z5728,Z2256,Z2256⟩,⟨Z3087,(R Z6726 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z618,(R (R Z4749 u76 76) u124 124),Z7737,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5208 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5866 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6876 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4861 u106 106),Z7841,(R u15 Z761 15)⟩,⟨(R u38 Z1873 38),(R (R Z5294 u84 84) u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2652,Z6244,Z2652,Z2652⟩,⟨Z3452,(R (R Z7014 u70 70) u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7057 u94 94),(R u65 Z20 65)⟩,⟨Z917,Z4900,Z917,Z917⟩,⟨(R u38 Z1934 38),(R Z5436 u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6308 u85 85) u94 94),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z3733,(R Z7382 u104 104),(R u65 Z238 65)⟩,⟨Z1298,(R Z4992 u76 76),Z1298,Z1298⟩,⟨Z2146,Z5597,Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R Z6596 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z478,(R Z4063 u76 76),(R Z7665 u118 118),Z478⟩,⟨Z1471,Z5103,Z1471,Z1471⟩,⟨Z2326,Z5751,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z6790 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,(R Z4779 u84 84),Z7759,Z688⟩,⟨Z1812,(R Z5230 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2509 49),(R Z6022 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3298 127),(R Z6929 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3579,(R (R Z7126 u94 94) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z4919 u76 76) u124 124),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2001,(R Z5491 u106 106),Z2001,Z2001⟩,⟨(R u38 Z2767 38),Z6438,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3773,(R Z7449 u85 85),(R u79 Z328 79)⟩,⟨(R Z1337 u94 94),(R Z5015 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2210,(R Z5652 u124 124),Z2210,Z2210⟩,⟨Z2986,(R Z6643 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4225 u84 84) u106 106),(R Z7688 u94 94),(R u15 Z513 15)⟩,⟨(R Z1521 u22 22),Z5135,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u38 Z2353 38),Z5785,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3200,(R Z6835 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4815,Z7795,(R (R Z722 u70 70) u94 94)⟩,⟨Z1829,(R (R Z5251 u84 84) u106 106),Z1829,Z1829⟩,⟨(R u49 Z2542 49),(R (R Z6074 u70 70) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z6978 u70 70),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R (R Z7156 u104 104) u118 118),(R u65 Z128 65)⟩,⟨(R Z1181 u85 85),(R Z4952 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2039,(R Z5530 u124 124),Z2039,Z2039⟩,⟨(R u127 Z2846 127),Z6492,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3842,(R (R Z7586 u94 94) u118 118),(R Z377 u24 24)⟩,⟨Z1394,(R Z5043 u76 76),Z1394,Z1394⟩,⟨Z2244,Z5704,Z2244,Z2244⟩,⟨(R u63 Z3025 63),(R Z6696 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z576,(R Z4736 u76 76),(R (R Z7717 u94 94) u104 104),Z576⟩,⟨(R Z1628 u24 24),Z5168,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2377,(R (R Z5841 u106 106) u124 124),Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R Z6854 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4845,(R (R Z7825 u104 104) u118 118),(R u79 Z747 79)⟩,⟨Z1854,(R Z5274 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2610 49),Z6122,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z6995 u70 70),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z164,Z3682,Z7338,Z164⟩,⟨Z1262,(R (R Z4972 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2108,(R Z5568 u106 106),Z2108,Z2108⟩,⟨(R Z2884 u24 24),(R Z6544 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7640 u94 94),(R u65 Z440 65)⟩,⟨Z1411,(R Z5062 u84 84),Z1411,Z1411⟩,⟨Z2260,(R Z5732 u106 106),Z2260,Z2260⟩,⟨Z3093,(R Z6730 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z630 15),Z4754,(R Z7741 u104 104),(R u15 Z630 15)⟩,⟨Z1736,(R Z5212 u84 84),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5915,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z6882,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4867,(R Z7846 u118 118),(R u15 Z765 15)⟩,⟨Z1913,(R Z5300 u84 84),Z1913,Z1913⟩,⟨Z2660,(R Z6252 u94 94),Z2660,Z2660⟩,⟨Z3460,(R (R Z7018 u70 70) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7100 u104 104),(R u65 Z25 65)⟩,⟨Z960,(R (R Z4904 u76 76) u84 84),Z960,Z960⟩,⟨(R u38 Z1938 38),(R Z5462 u124 124),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2706 49),(R (R Z6344 u85 85) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3756,(R Z7395 u118 118),(R u38 Z260 38)⟩,⟨Z1307,(R (R Z5000 u76 76) u124 124),Z1307,Z1307⟩,⟨Z2150,Z5605,Z2150,Z2150⟩,⟨(R u113 Z2958 113),Z6608,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z483,(R Z4079 u76 76),(R (R Z7671 u104 104) u118 118),Z483⟩,⟨(R Z1496 u94 94),Z5109,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2338,Z5765,Z2338,Z2338⟩,⟨Z3177,Z6809,Z3177,Z3177⟩⟩,⟨⟨Z692,(R Z4783 u84 84),Z7763,Z692⟩,⟨Z1817,(R Z5234 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2518 49),(R Z6038 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3595,Z7131,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1045 u22 22),(R (R Z4924 u76 76) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2024 u104 104),(R Z5497 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6450 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7458 u85 85),(R u79 Z340 79)⟩,⟨Z1364,(R Z5020 u76 76),Z1364,Z1364⟩,⟨Z2217,Z5660,Z2217,Z2217⟩,⟨Z2990,Z6656,Z2990,Z2990⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4247 u84 84) u124 124),(R Z7692 u94 94),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5140,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u38 Z2357 38),(R Z5819 u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3215,Z6839,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),Z4820,(R (R Z7801 u104 104) u118 118),(R u15 Z728 15)⟩,⟨Z1833,(R Z5257 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2547 49),(R Z6082 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R (R Z6982 u70 70) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7161 u118 118),Z141⟩,⟨(R u88 Z1216 88),(R Z4958 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u38 Z2043 38),Z5536,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2852 127),(R Z6512 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3858,Z7592,(R u88 Z396 88)⟩,⟨Z1399,(R Z5048 u76 76),Z1399,Z1399⟩,⟨Z2248,(R Z5710 u106 106),Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R Z6712 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z582,(R Z4740 u76 76),(R (R Z7725 u94 94) u118 118),Z582⟩,⟨(R u88 Z1649 88),(R Z5175 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5848 u106 106) u124 124),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R Z6863 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4852 u106 106),(R (R Z7830 u104 104) u118 118),(R u79 Z751 79)⟩,⟨Z1864,(R Z5286 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2624 113),Z6132,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3420,(R (R Z6999 u70 70) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3697,(R Z7348 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨Z1268,(R Z4976 u76 76),Z1268,Z1268⟩,⟨(R Z2131 u106 106),Z5574,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6558,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,Z7644,(R u65 Z449 65)⟩,⟨Z1421,(R Z5067 u84 84),Z1421,Z1421⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5737 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3097,(R Z6741 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z646 79),(R Z4761 u106 106),Z7747,(R u79 Z646 79)⟩,⟨(R Z1761 u102 102),(R Z5217 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2475,Z5968,Z2475,Z2475⟩,⟨(R u63 Z3266 63),(R Z6891 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4881 u124 124),(R Z7851 u118 118),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),(R (R Z5305 u84 84) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2666,Z6264,Z2666,Z2666⟩,⟨Z3498,(R Z7022 u70 70),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R (R Z7029 u70 70) u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R Z4886 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1927 38),(R (R Z5310 u84 84) u124 124),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2679,Z6282,Z2679,Z2679⟩⟩,⟨⟨Z194,Z3708,Z7356,Z194⟩,⟨(R Z1287 u81 81),(R Z4981 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2138,Z5581,Z2138,Z2138⟩,⟨(R u49 Z2929 49),(R Z6564 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z463,Z3886,Z7649,Z463⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5072 u84 84),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2295,Z5744,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6747,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4771 u84 84),(R (R Z7752 u104 104) u118 118),(R u79 Z658 79)⟩,⟨Z1789,(R Z5222 u84 84),Z1789,Z1789⟩,⟨Z2492,Z5990,Z2492,Z2492⟩,⟨(R u63 Z3271 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,Z7112,(R u1 Z36 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4910 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 Z1943 38),Z5472,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2738 113),Z6410,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3762,(R (R Z7427 u85 85) u104 104),(R u15 Z305 15)⟩,⟨(R u82 Z1322 82),(R Z5006 u76 76),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2155,(R Z5615 u124 124),Z2155,Z2155⟩,⟨Z2971,(R Z6624 u118 118),Z2971,Z2971⟩⟩,⟨⟨(R Z506 u76 76),(R Z4117 u76 76),(R Z7680 u118 118),(R Z506 u76 76)⟩,⟨Z1506,Z5115,Z1506,Z1506⟩,⟨Z2345,(R Z5773 u106 106),Z2345,Z2345⟩,⟨Z3190,(R Z6822 u104 104),Z3190,Z3190⟩⟩,⟨⟨Z697,(R Z4806 u106 106),(R Z7768 u118 118),Z697⟩,⟨Z1822,(R Z5243 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2530 113),(R Z6056 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3323,(R (R Z6969 u70 70) u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7136,(R u1 Z104 1)⟩,⟨Z1148,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1148,Z1148⟩,⟨(R u38 Z2031 38),(R Z5506 u124 124),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u63 Z2824 63),(R Z6466 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3826,(R (R Z7481 u85 85) u118 118),Z349⟩,⟨Z1381,(R Z5035 u76 76),Z1381,Z1381⟩,⟨Z2236,Z5671,Z2236,Z2236⟩,⟨(R Z3013 u124 124),Z6676,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4363 u124 124),(R (R Z7698 u94 94) u104 104),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5145,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2362 38),(R Z5833 u124 124),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6844,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z736 15),Z4825,(R Z7815 u118 118),(R u15 Z736 15)⟩,⟨Z1838,(R Z5263 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2575 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R (R Z6988 u70 70) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z153,Z3649,(R Z7168 u118 118),Z153⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4963 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2048,Z5548,Z2048,Z2048⟩,⟨Z2865,(R Z6532 u94 94),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R Z7617 u104 104),(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5054 u76 76) u124 124),Z1404,Z1404⟩,⟨Z2253,Z5716,Z2253,Z2253⟩,⟨Z3080,(R Z6721 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z589,(R Z4746 u76 76),(R (R Z7732 u94 94) u118 118),Z589⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5189,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5857,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),(R Z6872 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4857 u124 124),Z7836,(R u79 Z757 79)⟩,⟨(R Z1869 u104 104),(R Z5291 u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2636 113),Z6168,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3437,(R Z7011 u70 70),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R (R Z7034 u70 70) u118 118),(R u1 Z15 1)⟩,⟨(R u86 (R u82 Z907 82) 86),(R Z4892 u124 124),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u38 Z1931 38),(R Z5429 u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2696 u84 84),Z6292,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3718,(R Z7375 u118 118),(R u1 Z206 1)⟩,⟨Z1292,(R (R Z4989 u76 76) u124 124),Z1292,Z1292⟩,⟨Z2142,(R Z5586 u124 124),Z2142,Z2142⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,(R Z4051 u76 76),Z7655,Z472⟩,⟨Z1454,(R Z5095 u106 106),Z1454,Z1454⟩,⟨Z2317,(R Z5748 u124 124),Z2317,Z2317⟩,⟨(R u127 Z3154 127),(R Z6783 u85 85),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,(R Z4776 u84 84),Z7756,Z671⟩,⟨Z1799,(R Z5227 u84 84),Z1799,Z1799⟩,⟨Z2503,Z6000,Z2503,Z2503⟩,⟨(R u127 Z3292 127),(R Z6922 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7117,(R u1 Z42 1)⟩,⟨Z979,(R Z4915 u76 76),Z979,Z979⟩,⟨Z1977,Z5487,Z1977,Z1977⟩,⟨(R u38 Z2756 38),Z6418,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3767,(R (R Z7446 u85 85) u104 104),(R u15 Z315 15)⟩,⟨(R u82 Z1329 82),(R (R Z5010 u76 76) u124 124),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2162,Z5647,Z2162,Z2162⟩,⟨Z2979,(R Z6634 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z510 u106 106),(R Z4209 u84 84),(R Z7685 u118 118),(R Z510 u106 106)⟩,⟨Z1513,Z5127,Z1513,Z1513⟩,⟨(R u38 Z2350 38),Z5780,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3197,(R Z6830 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R Z719 u70 70),(R Z4811 u124 124),Z7788,(R Z719 u70 70)⟩,⟨Z1826,(R Z5247 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2535 113),(R Z6064 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3328,(R Z6974 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R Z7153 u104 104),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R (R Z4934 u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2035,Z5510,Z2035,Z2035⟩,⟨(R u127 Z2837 127),Z6478,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3830,(R (R Z7581 u94 94) u104 104),(R Z374 u24 24)⟩,⟨Z1390,(R (R Z5039 u76 76) u106 106),Z1390,Z1390⟩,⟨Z2241,(R Z5692 u106 106),Z2241,Z2241⟩,⟨(R (R Z3017 u106 106) u124 124),Z6686,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z568,(R Z4663 u106 106),(R (R Z7714 u94 94) u104 104),Z568⟩,⟨Z1618,Z5154,Z1618,Z1618⟩,⟨(R u38 Z2366 38),(R Z5838 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3234 63),(R Z6849 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4836 u124 124),(R Z7822 u104 104),(R u79 Z744 79)⟩,⟨Z1848,(R Z5267 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2595 49),Z6106,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z6992 u70 70),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3672,(R Z7321 u94 94),Z160⟩,⟨Z1257,(R Z4968 u76 76),Z1257,Z1257⟩,⟨Z2084,(R Z5564 u124 124),Z2084,Z2084⟩,⟨(R Z2881 u24 24),Z6538,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R Z7633 u94 94),(R u1 Z426 1)⟩,⟨Z1408,(R Z5059 u84 84),Z1408,Z1408⟩,⟨Z2257,Z5729,Z2257,Z2257⟩,⟨Z3089,(R Z6727 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z620 15),(R Z4750 u76 76),Z7738,(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5209 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5869 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),Z6877,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4864,(R Z7842 u118 118),(R u15 Z762 15)⟩,⟨(R u38 Z1874 38),(R (R Z5295 u84 84) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2654,Z6246,Z2654,Z2654⟩,⟨Z3455,(R Z7015 u70 70),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7058,(R u65 Z21 65)⟩,⟨Z922,(R Z4901 u124 124),Z922,Z922⟩,⟨(R u38 Z1935 38),Z5439,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2700,(R Z6310 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3735,(R Z7386 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1300,(R (R Z4995 u76 76) u106 106),Z1300,Z1300⟩,⟨Z2147,Z5600,Z2147,Z2147⟩,⟨(R u113 Z2953 113),Z6598,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z480,(R Z4069 u76 76),(R Z7668 u104 104),Z480⟩,⟨Z1492,Z5104,Z1492,Z1492⟩,⟨Z2327,(R Z5752 u124 124),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R (R Z6791 u85 85) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R Z4780 u84 84),Z7760,Z689⟩,⟨Z1813,(R Z5231 u84 84),Z1813,Z1813⟩,⟨(R u49 Z2510 49),Z6026,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R Z7127 u94 94),(R u65 Z65 65)⟩,⟨(R Z995 u24 24),(R Z4920 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2002,(R (R Z5492 u106 106) u124 124),Z2002,Z2002⟩,⟨(R Z2775 u22 22),(R Z6444 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,(R Z7450 u85 85),(R u79 Z331 79)⟩,⟨Z1341,(R Z5017 u76 76),Z1341,Z1341⟩,⟨Z2211,Z5653,Z2211,Z2211⟩,⟨Z2987,(R (R Z6647 u104 104) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z517 15),(R Z4241 u84 84),(R Z7689 u94 94),(R u15 Z517 15)⟩,⟨(R Z1522 u22 22),(R Z5136 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2354,(R Z5786 u124 124),Z2354,Z2354⟩,⟨Z3201,(R Z6836 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4816,(R Z7797 u104 104),(R (R Z723 u70 70) u94 94)⟩,⟨Z1830,(R Z5254 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2543 49),(R (R Z6075 u70 70) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R Z6979 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R Z7157 u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4953 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2040,Z5532,Z2040,Z2040⟩,⟨(R u127 Z2847 127),(R Z6494 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3847,Z7588,(R Z378 u24 24)⟩,⟨Z1396,(R Z5044 u76 76),Z1396,Z1396⟩,⟨Z2245,Z5706,Z2245,Z2245⟩,⟨(R u63 Z3031 63),Z6698,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z579,(R Z4737 u76 76),(R (R Z7721 u94 94) u118 118),Z579⟩,⟨Z1629,Z5169,Z1629,Z1629⟩,⟨Z2378,(R Z5842 u106 106),Z2378,Z2378⟩,⟨(R u63 Z3245 63),Z6855,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4846,(R Z7826 u104 104),(R u79 Z748 79)⟩,⟨Z1858,(R (R Z5275 u84 84) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2621 113),Z6124,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,(R Z6996 u70 70),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z165,Z3684,(R Z7341 u118 118),Z165⟩,⟨Z1264,(R Z4973 u76 76),Z1264,Z1264⟩,⟨Z2122,(R Z5569 u106 106),Z2122,Z2122⟩,⟨(R Z2885 u24 24),Z6546,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R (R Z7641 u94 94) u118 118),(R u65 Z441 65)⟩,⟨Z1412,(R Z5063 u84 84),Z1412,Z1412⟩,⟨Z2261,(R Z5734 u106 106),Z2261,Z2261⟩,⟨Z3094,Z6735,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z633 15),Z4757,Z7743,(R u15 Z633 15)⟩,⟨Z1754,(R Z5214 u84 84),Z1754,Z1754⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5956 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6883 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4876 u106 106),Z7847,(R u15 Z766 15)⟩,⟨Z1917,(R (R Z5301 u84 84) u124 124),Z1917,Z1917⟩,⟨Z2662,Z6254,Z2662,Z2662⟩,⟨Z3463,(R (R Z7019 u70 70) u104 104),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,Z7102,(R u65 Z27 65)⟩,⟨Z961,(R Z4906 u76 76),Z961,Z961⟩,⟨(R u38 Z1939 38),(R Z5466 u106 106),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2707 49),(R Z6346 u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3758,Z7396,(R u38 Z262 38)⟩,⟨(R Z1310 u18 18),(R Z5001 u76 76),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2151,(R Z5606 u124 124),Z2151,Z2151⟩,⟨Z2961,Z6612,Z2961,Z2961⟩⟩,⟨⟨Z484,(R Z4080 u76 76),(R Z7672 u104 104),Z484⟩,⟨(R (R Z1497 u85 85) u94 94),Z5111,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2339,(R Z5768 u106 106),Z2339,Z2339⟩,⟨Z3182,Z6815,Z3182,Z3182⟩⟩,⟨⟨Z693,Z4799,(R Z7764 u118 118),Z693⟩,⟨Z1818,(R Z5235 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2524 49),(R Z6040 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z7132,Z88⟩,⟨(R Z1048 u22 22),(R (R Z4925 u76 76) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2025 u104 104),Z5498,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2814 63),Z6454,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,(R (R Z7459 u85 85) u118 118),(R u79 Z341 79)⟩,⟨Z1366,(R (R Z5029 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2218,(R Z5661 u124 124),Z2218,Z2218⟩,⟨Z2991,Z6662,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4248 u84 84) u124 124),(R Z7693 u94 94),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,(R Z5820 u106 106),Z2358,Z2358⟩,⟨(R Z3224 u118 118),Z6840,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4821,(R Z7802 u104 104),(R u15 Z731 15)⟩,⟨Z1834,(R Z5258 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2549 49),(R Z6084 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R (R Z6984 u70 70) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3641,Z7162,Z146⟩,⟨(R u88 Z1217 88),(R (R Z4959 u76 76) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u38 Z2044 38),Z5538,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2855,(R Z6514 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3859,Z7594,(R (R Z401 u70 70) u104 104)⟩,⟨Z1400,(R (R Z5049 u76 76) u124 124),Z1400,Z1400⟩,⟨Z2249,Z5712,Z2249,Z2249⟩,⟨(R u127 Z3061 127),(R Z6713 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,(R Z4741 u76 76),(R Z7726 u94 94),Z585⟩,⟨(R u88 Z1650 88),(R (R Z5176 u106 106) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5849 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),(R Z6864 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4853,(R Z7831 u104 104),(R u79 Z752 79)⟩,⟨(R Z1865 u104 104),(R Z5287 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2632 113),Z6150,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3432,(R Z7000 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3699,(R (R Z7351 u94 94) u118 118),(R Z189 u76 76)⟩,⟨(R Z1282 u81 81),(R (R Z4977 u76 76) u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2133 u106 106),(R Z5575 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2912,Z6560,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R Z7645 u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5068 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5739,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3124,Z6742,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4764,(R Z7748 u104 104),(R u79 Z647 79)⟩,⟨(R Z1762 u106 106),(R Z5218 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2476,Z5978,Z2476,Z2476⟩,⟨(R u63 Z3267 63),(R Z6893 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4882,(R Z7852 u118 118),(R u79 Z787 79)⟩,⟨(R Z1922 u102 102),(R Z5306 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2667,(R Z6268 u104 104),Z2667,Z2667⟩,⟨Z3500,(R (R Z7025 u70 70) u118 118),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33501 ok33501)
