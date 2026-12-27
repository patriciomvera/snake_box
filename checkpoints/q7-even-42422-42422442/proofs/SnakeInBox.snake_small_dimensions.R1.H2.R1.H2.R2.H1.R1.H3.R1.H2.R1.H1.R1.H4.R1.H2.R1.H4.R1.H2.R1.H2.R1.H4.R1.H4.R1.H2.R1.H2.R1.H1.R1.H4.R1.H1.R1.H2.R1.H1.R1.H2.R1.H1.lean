import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s32669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 90170020102166) (lf 57349)) (node (lf 1351717) (lf 1135030259721961539) (lf 1351717) (lf 1351717)) (node (lf 1548349) (lf 864790088797028392) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130534358420930582) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869320014209030) (lf 3490139) (lf 8560226090190170095654) (lf 79791760605869320014209030)) (node (lf 59926672416805) (lf 9297978747454954586128) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747322053) (lf 112161863598126) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986864231) (lf 936849887965347896) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316511015049) (lf 954842291477438480) (lf 130857453863016) (lf 97316511015049)) (node (lf 11215908654132681342992) (lf 9298077831044803428376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 59928551661581) (lf 123159664394326) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 1130538761970434152) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 95668450738216) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 139646432772126) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 130852286480396) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9335178535360133824700) (lf 1044916484389896204) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3309873) (lf 8781695096670051434518) (lf 1335435)) (node (lf 30239724216359) (lf 702640709391581200) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058205) (lf 954873077803057192) (lf 12685058205) (lf 12685058205)) (node (lf 15101321425) (lf 1130533259848810532) (lf 15101321425) (lf 15101321425))) (node (node (lf 2885787659) (lf 3457387) (lf 8707755012281399296048) (lf 2885787659)) (node (lf 846773498580123812) (lf 702645106767003672) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 118210990497927) (lf 138550545711156) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 1130531062973005892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 774704900767809564) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 1130494775062216712) (lf 7449698375) (lf 7449698375)) (node (lf 16980549845) (lf 78074452492296) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165338640532) (lf 918841537910636588) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953558581) (lf 12080021534) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 828747553117241358) (lf 135804116164759) (lf 135804116164759)) (node (lf 1843393) (lf 13288128524) (lf 1843393) (lf 1843393)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 8707691955289546227748) (lf 10000343173)) (node (lf 26940786663433) (lf 774698303698042896) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575607) (lf 7084360466799689891884) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 11141341222) (lf 1892547) (lf 1892547))) (node (node (lf 2080514063) (lf 3375485) (lf 9076734934150581715000) (lf 2080514063)) (node (lf 91277957943850287122137102) (lf 864774695634059288) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1071965573368102982) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 783715955829489692) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 8264952078723155656732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556937) (lf 1130531058946473992) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783959) (lf 7674593206973476683784) (lf 17114783959) (lf 17114783959))) (node (node (lf 86441664369572064459407374) (lf 864791194952532022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416639157) (lf 954875276826345502) (lf 12416639157) (lf 12416639157)) (node (lf 2056413) (lf 1130485979774369812) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 8560081961807954444302) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3539277) (lf 7231916401692590342182) (lf 4765048839)) (node (lf 1400875) (lf 9371720687753653223440) (lf 1400875) (lf 1400875)) (node (lf 1597507) (lf 112161729380396) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1130512369932877872) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140973577) (lf 734172510832263184) (lf 134153572876356) (lf 1140973577)) (node (lf 8781505959783715651726) (lf 8264916047727113371672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1044945627757707400) (lf 116561655005256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1135037413527748780) (lf 15570526312) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447000599) (lf 105564055535646) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759956) (lf 9298077833243826683932) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 96767425511436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1908921) (lf 8560117987306438590472) (lf 1908921) (lf 1908921))) (node (node (lf 6510092317) (lf 954875276826345539) (lf 6510092317) (lf 6510092317)) (node (lf 1564861) (lf 819749693805658152) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 1130537656821645332) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 6494001592850987663380) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 8707655918795945803798) (lf 155659)) (node (lf 88253503491431971867082756) (lf 17046986878) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389140541) (lf 12080021544) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 792723704772952100) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370119) (lf 3490145) (lf 135251071254566) (lf 110511187370119)) (node (lf 90673421238059478307651620) (lf 105562780467216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 117111747289221) (lf 7084369478396991160372) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 1130531062167699512) (lf 7986798631) (lf 7986798631))) (node (node (lf 96766755192968) (lf 9664225296) (lf 9076870068527682142312) (lf 96766755192968)) (node (lf 97318524526737) (lf 138548666662936) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082885) (lf 139653010145376) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056519836713138) (lf 1099009161364930670) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410071) (lf 109964249595944) (lf 3825410071) (lf 3825410071)) (node (lf 135802102669479) (lf 918828887084204062) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 135250333057036) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884496544365527102) (lf 1062939679260966924) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 8264843985735028801552) (lf 100617059360903) (lf 100617059360903)) (node (lf 9298023808193998979228) (lf 1008918473160097832) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 827459) (lf 1107975678689460260) (lf 827459) (lf 827459))) (node (node (lf 24740957888523) (lf 3260781) (lf 127555160834096) (lf 24740957888523)) (node (lf 1062952877763674276) (lf 6641530511643681980440) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 963880284776317062) (lf 7822284278442500816950) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282128667113555558440) (lf 1130534361507938372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190509587) (lf 918817891968114712) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929043885775664726162) (lf 864776894657396764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423588385046542) (lf 1130504670667014152) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443416757) (lf 8559955857719852957704) (lf 16443416757) (lf 16443416757))) (node (node (lf 253979) (lf 13087637548) (lf 253979) (lf 253979)) (node (lf 35737953558553) (lf 963870381587218462) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 891797947900542990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 15570108428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 8560181053094384680996) (lf 13221666949)) (node (lf 57727112241161) (lf 900799095143464976) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325175) (lf 7084369473998944649260) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1062940781927301158) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387275) (lf 3473789) (lf 134152767569976) (lf 96216999387275)) (node (lf 97318524477583) (lf 1008889885857398808) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 112163071557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 1107994370387132486) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 954870333855924252) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 7379562406379015110684) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 1130534357481406472) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577650871) (lf 9002758780282980319240) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509813789) (lf 918841539252813888) (lf 6509813789) (lf 6509813789)) (node (lf 106115288703129) (lf 14227767326) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056415) (lf 792718756500865044) (lf 2056415) (lf 2056415)) (node (lf 3178765) (lf 9076626824669780443150) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 8707655927592038826022) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 7527055287578597376016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680003) (lf 8265105209906579554348) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 16845766704) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435957263) (lf 107212047630352) (lf 129755660517446) (lf 5435957263)) (node (lf 26941189365801) (lf 7084360455804573614104) (lf 26941189365801) (lf 26941189365801)) (node (lf 630859) (lf 139651399532616) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 15973179502) (lf 8523735087) (lf 8523735087))) (node (node (lf 84022336846697872777953286) (lf 112163272884254) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 9371909845535072895004) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 107762541953036) (lf 64327672045637) (lf 64327672045637)) (node (lf 1040507) (lf 114358336749576) (lf 1040507) (lf 1040507))) (node (node (lf 6510092305) (lf 13690830915) (lf 6510092305) (lf 6510092305)) (node (lf 2056381) (lf 954857684640038952) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 792718756635082774) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 8560081965106489327636) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 108861718052886) (lf 1204357)) (node (lf 99517413499013) (lf 5756068777307456864272) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094009373) (lf 1008906378532012072) (lf 4094009373) (lf 4094009373)) (node (lf 1040479) (lf 882795697320525860) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3228003) (lf 7674674293757002055728) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 7822338300747308433424) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 9298023803242437673012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1130537659237564472) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248256136) (lf 878287699444989976) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318457409680) (lf 783712100156686364) (lf 97318457409680) (lf 97318457409680)) (node (lf 1062963875027697860) (lf 138004682096667) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727329300533) (lf 666607512983797768) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 31337759285257) (lf 1335336) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 819750793317302302) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 698140415144149006) (lf 65426781003799) (lf 65426781003799)) (node (lf 9408965512754617893054) (lf 891809487940616204) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 7305703376888051138596) (lf 2483101701)) (node (lf 1035923583015338118) (lf 783705503086919696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362592287) (lf 14362001448) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 828753601303609382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 3482023) (lf 8707908134668730171440) (lf 42334217707533)) (node (lf 26941189316623) (lf 7822122132363240767512) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 936857584546742342) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801187861) (lf 10201096216) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412517) (lf 6420241642551826022428) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436448841) (lf 1130512367248523272) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 6789140484234552836104) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 918839882200645662) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 10403037198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 82472901722126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 129753378816036) (lf 1543577607)) (node (lf 31338833158153) (lf 1134986279256391696) (lf 31338833158153) (lf 31338833158153)) (node (lf 4362543153) (lf 7822284272944942678060) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 1098969578946330662) (lf 7315726437) (lf 7315726437))) (node (node (lf 783705509597364358) (lf 3383707) (lf 108864805060676) (lf 783705509597364358)) (node (lf 131403519221903) (lf 783709901133512728) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147913) (lf 9298113881832055013440) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 1044949473161969744) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822122132367603810436) (lf 10940022812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916265447573) (lf 8265006121918684200988) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229187940496) (lf 137998238859276) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896681) (lf 96766150443016) (lf 16577896681) (lf 16577896681))) (node (node (lf 4362330129) (lf 12885426211) (lf 4362330129) (lf 4362330129)) (node (lf 864792845495992472) (lf 1144031961552699422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 891797948303196180) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 127552879132686) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 7674674288259443916838) (lf 11208417415)) (node (lf 11745452171) (lf 6715425569931664982032) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 138550008840236) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 1130533260654116912) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361882121) (lf 810727102260609040) (lf 8781695123058330501190) (lf 44531361882121)) (node (lf 26941189333009) (lf 7379562404179991855128) (lf 26941189333009) (lf 26941189333009)) (node (lf 1053954476615417994) (lf 117661435084876) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 16510050422) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879239) (lf 123158389325854) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 94560953106462) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879316) (lf 114359611817996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056435) (lf 130851011411976) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 14227767363) (lf 303139) (lf 303139)) (node (lf 2056383) (lf 810743593928343592) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 891797948437413910) (lf 16980386013) (lf 16980386013)) (node (lf 3211553) (lf 108861583835156) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 129752439291926) (lf 1204359)) (node (lf 1026915284114751620) (lf 7084234350616960499728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559213) (lf 12885426216) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 16845668388) (lf 17114603743) (lf 17114603743))) (node (node (lf 900803498022609030) (lf 3228009) (lf 8781478938181588418608) (lf 900803498022609030)) (node (lf 103915728511141) (lf 123154966773776) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839069255) (lf 112162266251316) (lf 5839069255) (lf 5839069255)) (node (lf 16040911015) (lf 1130517868833275972) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 89620398538776) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 954848888546902044) (lf 1466419) (lf 1466419)) (node (lf 5436432455) (lf 1130484879457419272) (lf 5436432455) (lf 5436432455)) (node (lf 16980549875) (lf 1044909887320064008) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715094462601) (lf 783720897659125804) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 11677319198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12617996332616565440534) (lf 747682759824424974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2089153) (lf 12348489740) (lf 2089153) (lf 2089153)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 9002803831672416895012) (lf 4630618117)) (node (lf 31338833174565) (lf 1008885487810887696) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341879) (lf 17046683688) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 891803996086911014) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 108863999754296) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 9371648634557661675544) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 117659958689846) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742763) (lf 1044943975603830854) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235091) (lf 89620666974236) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436416017) (lf 10402988040) (lf 5436416017) (lf 5436416017)) (node (lf 69826975031351) (lf 9002749773083725561864) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120956816408724) (lf 954862082686738484) (lf 120956816408724) (lf 120956816408724)) (node (lf 11511056563710617518104) (lf 12885426206) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 104576584825608356753915930) (lf 1062934733740933134) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3514795) (lf 6494001589552452780046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 8707908128071660404772) (lf 2617368583)) (node (lf 57728186064937) (lf 7084324422609508073488) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953559225) (lf 109962706092076) (lf 12953559225) (lf 12953559225)) (node (lf 7315693637) (lf 1130504673351368752) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3506559) (lf 114362363281476) (lf 1187857)) (node (lf 131404458745999) (lf 900803493189976088) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107132035209) (lf 138551351017536) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 1071971070926241872) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230220957885309060) (lf 13086556190) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702859460757) (lf 7527172387765978988572) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916691) (lf 90170355646476) (lf 14295916691) (lf 14295916691)) (node (lf 16577798329) (lf 7231952413996934955016) (lf 16577798329) (lf 16577798329))) (node (node (lf 4362313753) (lf 1135012667535679552) (lf 4362313753) (lf 4362313753)) (node (lf 516123) (lf 17046683678) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 16845537300) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 6493992585651732906004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 8781478932684030279718) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 7084369458605781860368) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115943860034904130) (lf 100067235512366) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 882806692436803640) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288473609) (lf 878307490117713936) (lf 129756331606096) (lf 3288473609)) (node (lf 35737416605713) (lf 105563317338136) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928551710733) (lf 117661971955796) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144045712696983726) (lf 1071984265065775208) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386017198226) (lf 1597470) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93696104730989123407855654) (lf 109955994943518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 127553751547916) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675216444) (lf 9003056017858387312648) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351843) (lf 14362894422) (lf 1351843) (lf 1351843)) (node (lf 1400987) (lf 918829986595848232) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 16845553686) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 135249863294996) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 8781388851895389683734) (lf 155653)) (node (lf 29140078370853) (lf 16912769148) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575925) (lf 900818886352863272) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1130537656955863062) (lf 6510338135) (lf 6510338135))) (node (node (lf 79791760605869320014209028) (lf 3318163) (lf 127554489745446) (lf 79791760605869320014209028)) (node (lf 59926672416781) (lf 7527136352371890192400) (lf 59926672416781) (lf 59926672416781)) (node (lf 125907840344261) (lf 117659421818926) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 12349300792) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697059465) (lf 1008895936393117712) (lf 134155988795496) (lf 114908697059465)) (node (lf 11215908654132681310224) (lf 116558433779736) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 100344827939109294114947140) (lf 138552827412566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577880275) (lf 1071986464089030764) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910037) (lf 107214061027368) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 783720896249823262) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 138004682096652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089087) (lf 828752495148040204) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3326257) (lf 6494001601647080685604) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 6346382602065745772560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091061) (lf 963880277192015912) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 1071946881670430756) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476787339) (lf 3178861) (lf 114361021104176) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 702645107438092312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127007083520135) (lf 139650057355316) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 1062957274601717828) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 783712100156768284) (lf 12282388627) (lf 12282388627)) (node (lf 7449698319) (lf 792718755695558664) (lf 7449698319) (lf 7449698319)) (node (lf 16980549813) (lf 8559928836122088685576) (lf 16980549813) (lf 16980549813))) (node (node (lf 101165338640520) (lf 954857684640227372) (lf 101165338640520) (lf 101165338640520)) (node (lf 31339772813353) (lf 1135006070465789982) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 1130504671069667342) (lf 135804653068487) (lf 135804653068487)) (node (lf 139654889996480) (lf 1062958370958917644) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 57727649128487) (lf 783705503087001616) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575599) (lf 7527082324569524437036) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 16845684774) (lf 1892515) (lf 1892515))) (node (node (lf 3154255887) (lf 3391869) (lf 127555697705016) (lf 3154255887)) (node (lf 97318524510375) (lf 900803493189894168) (lf 97318524510375) (lf 97318524510375)) (node (lf 57729259970569) (lf 109964048269376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 864780749122306076) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 98966515908636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912724066449) (lf 1062934733338279944) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783927) (lf 91268592222216) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080612377) (lf 954863182198366262) (lf 2080612377) (lf 2080612377)) (node (lf 106115288719513) (lf 1008918473160097822) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810587) (lf 738675560972320788) (lf 1810587) (lf 1810587)) (node (lf 3260681) (lf 8707655914397899292686) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 7674638259462424887334) (lf 9597689991)) (node (lf 3154485291) (lf 6715398548333900709904) (lf 3154485291) (lf 3154485291)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 936845489918836784) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 878287698908119056) (lf 135253084520516) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 94568200896536) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044949476249747592) (lf 117661166649416) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 16846225512) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 105557613084702) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002839869819446395028) (lf 116558702215196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 138000520839180) (lf 1744981) (lf 1744981)) (node (lf 135256306679992) (lf 8707691939896383438856) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 4362280977) (lf 1008918473160097859) (lf 4362280977) (lf 4362280977)) (node (lf 1548467) (lf 864785690750451752) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1130538756333289492) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 8781442895090918227990) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 17046683715) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094074925) (lf 864791188308672552) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 1130500274499485732) (lf 778327) (lf 778327))) (node (node (lf 84122371432581) (lf 3514795) (lf 8707908129171172032550) (lf 84122371432581)) (node (lf 90673421184014633310388236) (lf 9298023783451228373008) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 125908377182341) (lf 100067638165556) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 1130533261190987832) (lf 6912794663) (lf 6912794663))) (node (node (lf 114358941237384) (lf 13087408144) (lf 114358941237384) (lf 114358941237384)) (node (lf 106114751783057) (lf 139648178307096) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323589) (lf 139654889193596) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 1130537662861443182) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 112161125400616) (lf 31337759301641) (lf 31337759301641)) (node (lf 100617327796375) (lf 1008900880973791262) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 138005219033100) (lf 1761367) (lf 1761367)) (node (lf 115457101795695841518534718) (lf 1044926379994693644) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3408183) (lf 8707610890496253411364) (lf 1089541)) (node (lf 127005875364007) (lf 85771570872336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 13690830888) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1130538757407031332) (lf 827427) (lf 827427))) (node (node (lf 42333143932939) (lf 3309933) (lf 129754184122416) (lf 42333143932939)) (node (lf 1062952877965025444) (lf 6715317487938654404632) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1035937878814244998) (lf 105565330604086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 1098986071620747332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 918841536568459288) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 918820090991149084) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054862) (lf 882790748243132424) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104664461493) (lf 82472499068936) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286299) (lf 900815593925050414) (lf 1286299) (lf 1286299)) (node (lf 31339772715033) (lf 12214255646) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553951382) (lf 1130512367651176462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 15838576652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 8707755005684329529380) (lf 13221798021)) (node (lf 31339370061861) (lf 918813493921382416) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325167) (lf 8264961094718503436332) (lf 17114325167) (lf 17114325167)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819))) (node (node (lf 96216999387271) (lf 3506557) (lf 135252279214136) (lf 96216999387271)) (node (lf 131403519221927) (lf 10200793112) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 9298077853035035983936) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429720636300764741676) (lf 1130538759688732742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525670533) (lf 1008895937198424092) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573477) (lf 7527136358968959959068) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912656949392) (lf 1130537656016338952) (lf 114912656949392) (lf 114912656949392)) (node (lf 140204310323415) (lf 6789194527430081380360) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 2080579601) (lf 954868679756505152) (lf 2080579601) (lf 2080579601)) (node (lf 12953526453) (lf 1135023662652096542) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 828747553519894548) (lf 1826971) (lf 1826971)) (node (lf 3195149) (lf 107761669537806) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 9002803832771928522790) (lf 10134610055)) (node (lf 11745468587) (lf 7822203192758487072784) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 117659287601196) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1044931880975925296) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398543) (lf 89619861667856) (lf 130855172161606) (lf 44533509398543)) (node (lf 35737416622125) (lf 98966247473176) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 9372081006510169096264) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 16846274670) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834835) (lf 116553870237726) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508531) (lf 123155772080156) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 138001863180300) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007723) (lf 8560226073697495678984) (lf 1007723) (lf 1007723))) (node (node (lf 10625612833327407104016) (lf 13691805772) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1564851) (lf 963864884028997672) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 828747553654112278) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 7674674278363839266836) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 8560181045397803286550) (lf 1335429)) (node (lf 125906229502117) (lf 684626310210977808) (lf 125906229502117) (lf 125906229502117)) (node (lf 8389107757) (lf 12214255656) (lf 8389107757) (lf 8389107757)) (node (lf 778271) (lf 891802896575283236) (lf 778271) (lf 778271))) (node (node (lf 684626317392527492) (lf 3309923) (lf 101166881374256) (lf 684626317392527492)) (node (lf 97318390292645) (lf 112159850332176) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 9371810779537410097204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 891820488761327684) (lf 15638257831) (lf 15638257831))) (node (node (lf 114361021636744) (lf 89620398456856) (lf 114361021636744) (lf 114361021636744)) (node (lf 864788446912544912) (lf 864776894657314844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1062970472298815690) (lf 85221278056456) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727329169461) (lf 747672307484426248) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3825410057) (lf 548904) (lf 3825410057) (lf 3825410057)) (node (lf 7010591510958326464662) (lf 864786790262095902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317907527) (lf 1130485979371716622) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089213) (lf 936845484885409804) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 96768029491236) (lf 4630585349)) (node (lf 1035927981061849222) (lf 819734300642754576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523358271) (lf 15033172008) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1130504672680280102) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3195253) (lf 9003056039848619868208) (lf 42334217805837)) (node (lf 61026184060967) (lf 8264843990133075312664) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 1130517868967493702) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980840614172431630340) (lf 13087473688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412501) (lf 6641602571436743295004) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223437) (lf 936833943771676680) (lf 6510223437) (lf 6510223437)) (node (lf 69826975260759) (lf 90169080578056) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1946329101) (lf 864790095440904244) (lf 1946329101) (lf 1946329101)) (node (lf 35737953443865) (lf 954868679756480542) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 16845488142) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 6493992582353198022670) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 130852890460196) (lf 2617319431)) (node (lf 57728185999397) (lf 1143993478645350416) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806208975238779568176) (lf 105564659515436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852597349) (lf 1130537658029604902) (lf 7852597349) (lf 7852597349))) (node (node (lf 95667176464522) (lf 3408255) (lf 8560181070686570725444) (lf 95667176464522)) (node (lf 96218744414351) (lf 810731499300388888) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 9371900858127027437632) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497500845) (lf 1130531063778312272) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957885309074) (lf 10469531676) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 105563585773596) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 85222083428364) (lf 1728595) (lf 1728595)) (node (lf 16577896633) (lf 8560081958509419560968) (lf 16577896633) (lf 16577896633))) (node (node (lf 6509813777) (lf 12886237248) (lf 6509813777) (lf 6509813777)) (node (lf 499755) (lf 15033171998) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 130851414065166) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 101166210285606) (lf 13355901063)) (node (lf 15772016811) (lf 7084360451406527102992) (lf 15772016811) (lf 15772016811)) (node (lf 1613893) (lf 139649520484396) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1071953478740197424) (lf 16443547813) (lf 16443547813))) (node (node (lf 3288473613) (lf 819744752043212816) (lf 9003056051943247773766) (lf 3288473613)) (node (lf 35737416622097) (lf 7527136356769936703512) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 123158993305676) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 16846340214) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782161559) (lf 286750) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 95660598951966) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 138002668584972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 134149546344456) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 14228676692) (lf 319523) (lf 319523)) (node (lf 1466539) (lf 819750793317302312) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1130512368188047382) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 114359142055956) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 130851950936086) (lf 1335431)) (node (lf 1026919682161262724) (lf 8264825971336519286800) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559197) (lf 1135012667535654952) (lf 12953559197) (lf 12953559197)) (node (lf 17114587351) (lf 1044925283906158628) (lf 17114587351) (lf 17114587351))) (node (node (lf 900803498022609028) (lf 3260777) (lf 7305793455477668479024) (lf 900803498022609028)) (node (lf 130304007577765) (lf 138548129792016) (lf 130304007577765) (lf 130304007577765)) (node (lf 56630687899719) (lf 116560312827956) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 13154607172) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 107212584583192) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 963856087935860764) (lf 3691421747) (lf 3691421747)) (node (lf 7449747527) (lf 738675560167014408) (lf 7449747527) (lf 7449747527)) (node (lf 16443662549) (lf 1062924286097981448) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094446217) (lf 878297596391964716) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 1144009971319816222) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248672278) (lf 1130494775464869902) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114603713) (lf 1062950674377408524) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 9076590807967389319204) (lf 2483200005)) (node (lf 22542605918217) (lf 9663922192) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228243487) (lf 7084333445201925619756) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1130512369261789222) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136398098436) (lf 3449251) (lf 9076689898154307928120) (lf 81000834017453136398098436)) (node (lf 91276186993368266130636814) (lf 83565568311320) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 1130531063107223622) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108525670547) (lf 107212853018652) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 9297933718055750565916) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 9127813128) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783987) (lf 6494001586253917896712) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651873428) (lf 1008905279020490804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11511056563710483300376) (lf 1135012667535654942) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 91268994875406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 9003056033251550101540) (lf 4764852231)) (node (lf 57727649128457) (lf 7527046280379342618640) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953559217) (lf 9298059827641410191404) (lf 12953559217) (lf 12953559217)) (node (lf 7315693605) (lf 882802294390292528) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3539327) (lf 127556503011396) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 10200875032) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249747652) (lf 139650862661696) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1067481769849749676) (lf 1130534362313244752) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 94568939094046) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 109961632350236) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 137999715434508) (lf 16309215443) (lf 16309215443)) (node (lf 2007273) (lf 7305739390291907379208) (lf 2007273) (lf 2007273))) (node (node (lf 6509797401) (lf 918844280247222307) (lf 6509797401) (lf 6509797401)) (node (lf 417835) (lf 1144052852273938462) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1044920335634071572) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 6789140490831622602772) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 107763280150566) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 7527091316375616405520) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926090784102505085681668) (lf 7527136368864564609070) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 1130511270958104632) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435957257) (lf 918813493921341456) (lf 130855843250256) (lf 5435957257)) (node (lf 35737416572945) (lf 9298023787849274884120) (lf 35737416572945) (lf 35737416572945)) (node (lf 59928820162629) (lf 123159530176596) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 1130534363923857512) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 138546787147806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 116553870016542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 138004279394316) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050138345532) (lf 9529573388) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368227) (lf 15033720928) (lf 1368227) (lf 1368227)) (node (lf 2056363) (lf 954858784151683112) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 1044920335768289302) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 8781695095570539806740) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 91269531746326) (lf 90119)) (node (lf 29140078338053) (lf 16912449603) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575917) (lf 918833285130780712) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 747687708499165220) (lf 794719) (lf 794719))) (node (node (lf 84122371432583) (lf 3375457) (lf 129753513033766) (lf 84122371432583)) (node (lf 59926403915789) (lf 7822284257551779889168) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713432342661) (lf 123156980039726) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 16845832248) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844559503) (lf 1008913528579162128) (lf 135255500439656) (lf 114910844559503)) (node (lf 11215908654132547092496) (lf 117657945423896) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100344827939109294114947084) (lf 139652339056726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880243) (lf 1130534364192292972) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 107215269134376) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 810742494416699422) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 134150821412876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529118) (lf 891802890870751244) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335443) (lf 3391797) (lf 6789149506826970382372) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 6420169578360718196752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12684992669) (lf 13422362664) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 1130534359360454692) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624270987) (lf 3195245) (lf 8560226095687728234544) (lf 13624270987)) (node (lf 1062946280693907620) (lf 6346382606463792283672) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 127008023044231) (lf 7379562420672666271798) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621353597059760200) (lf 1130533261996294212) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1220629) (lf 864774695835664408) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 810733698323644444) (lf 16308953267) (lf 16308953267)) (node (lf 7449665551) (lf 1130500272620437512) (lf 7449665551) (lf 7449665551)) (node (lf 16443547861) (lf 8707502788712033533960) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338624136) (lf 1008900885470511148) (lf 101165338624136) (lf 101165338624136)) (node (lf 31339772813337) (lf 1144013269854748702) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 882790748645785614) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 13959299084) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3473729) (lf 107763145932836) (lf 13221568645)) (node (lf 31338833174537) (lf 819734300642836496) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114341567) (lf 98967589650476) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 1044926383417786406) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3416479) (lf 129754720993336) (lf 3154370575)) (node (lf 97318524510351) (lf 918817891967811608) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729796874249) (lf 7822338327135587500096) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 1098987171132375110) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 878307490923020316) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 7084369465202851627036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556881) (lf 1130533257969762312) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 8560036922513145774088) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080612369) (lf 12215148598) (lf 2080612369) (lf 2080612369)) (node (lf 12953526455) (lf 13690830878) (lf 12953526455) (lf 12953526455)) (node (lf 1827027) (lf 1130493676355878932) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 8781442890692871716878) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 96768163708966) (lf 10134560903)) (node (lf 3020251147) (lf 7084333429808762830864) (lf 3020251147) (lf 3020251147)) (node (lf 581699) (lf 8265096202707324796972) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1130517867491098672) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 89619861585936) (lf 114362497499206) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 95667712540696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044949476249731208) (lf 123158724870216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735147) (lf 15838961772) (lf 8523735147) (lf 8523735147))) (node (node (lf 30238650327047) (lf 107215269134366) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002857884217955877012) (lf 9298113862040845713436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 101165472088076) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 107761266884616) (lf 2056315) (lf 2056315))) (node (node (lf 6509764625) (lf 13690830883) (lf 6509764625) (lf 6509764625)) (node (lf 1548459) (lf 900814488306286632) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 738675561106538518) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 8560036929110215540756) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 101165136543766) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 17047249022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074909) (lf 900819985864507432) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 828752501791981604) (lf 8523604055) (lf 8523604055))) (node (node (lf 110510650499205) (lf 3162467) (lf 9003056034351061729318) (lf 110510650499205)) (node (lf 90673421238059478307651596) (lf 9371810759746200797200) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412670172896167502018) (lf 7527136372163099492404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 1071957876786708536) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256136) (lf 1134986279256612880) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751766673) (lf 85764591566876) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 137997836312584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329415253) (lf 1108016360619688046) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677893641) (lf 112163272884264) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418983) (lf 11543085086) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 698139315632504846) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783983) (lf 1062940778772611084) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 872488965) (lf 3424567) (lf 9002758795676143108132) (lf 872488965)) (node (lf 819750800901554310) (lf 79167521800208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592311) (lf 1008922871206674472) (lf 4362592311) (lf 4362592311)) (node (lf 942183) (lf 792724804284579878) (lf 942183) (lf 942183))) (node (node (lf 24740957921293) (lf 3342701) (lf 130853695766576) (lf 24740957921293)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 8486466154191170060422) (lf 9298023804341949300790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059530792) (lf 1130537660042870852) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 46731190542357) (lf 1008895936929988632) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579237) (lf 954848888546983964) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879004368910) (lf 1130511267736879112) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 134705544077493) (lf 6125057697579801018376) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269907) (lf 918829992434565166) (lf 1269907) (lf 1269907)) (node (lf 35737953542185) (lf 1144014369366392862) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108003719927611542) (lf 936833944174329870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 1062977062656868364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1105927) (lf 3195205) (lf 114360215797796) (lf 1105927)) (node (lf 26940786647049) (lf 963849490866176016) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144019871287656622) (lf 100067101294636) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8929278100447367282850) (lf 1071947981182058534) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783705509597364358) (lf 3539325) (lf 8707908139066776682552) (lf 783705509597364358)) (node (lf 105015240155279) (lf 1134990677302820888) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035271) (lf 9371864829330008408128) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 13959913552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 1008892084880957468) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322573461) (lf 7822284264148849655836) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734800) (lf 1130538755527983112) (lf 123159329734800) (lf 123159329734800)) (node (lf 9372058511608756486326) (lf 7231916385199915925512) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 4362330137) (lf 1008911880586788928) (lf 4362330137) (lf 4362330137)) (node (lf 12416622745) (lf 1144030862041055262) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1130504671472320532) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 108861181181966) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 7231952430489609371686) (lf 11208351879)) (node (lf 11611234443) (lf 7895990169053459496976) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 123156845821996) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1130531061630828592) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140957193) (lf 774698305241579536) (lf 134153707094086) (lf 1140957193)) (node (lf 26941189365777) (lf 7084369463003828371480) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 116561923440716) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 16375832692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118207768879251) (lf 123156241842206) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 138548935098396) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879364) (lf 108862053597196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072827) (lf 127552476479496) (lf 2072827) (lf 2072827))) (node (node (lf 10625756948515482959888) (lf 1008922871206674499) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1564843) (lf 11543085096) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 882790749182656534) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 101165002326036) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 114359276273686) (lf 1597573)) (node (lf 810742502000967812) (lf 684626310882066448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8389107741) (lf 900825483422728232) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 1130512369127571492) (lf 8523603999) (lf 8523603999))) (node (node (lf 900799099506311300) (lf 3178857) (lf 8560118009296671146032) (lf 900799099506311300)) (node (lf 130304007577771) (lf 116557896908816) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 7527172400960118521908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1130512371275055172) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 83567380250648) (lf 1204243) (lf 1204243)) (node (lf 105564995960976) (lf 900805692213149724) (lf 105564995960976) (lf 105564995960976)) (node (lf 1062970472097464516) (lf 137997836189704) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13724936101522781798452) (lf 792708304429219848) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 84122774184073) (lf 1597480) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 900815587817930782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 738675560569667598) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114833121) (lf 11811553292) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 8560081973902582349860) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 864770297587548176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 1144037459110920232) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 882796796832153638) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 107764488110136) (lf 80999653353768227677749252)) (node (lf 61026184060943) (lf 85772107743256) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729259987013) (lf 112162400469046) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 13288824902) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657363) (lf 89620666892316) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 7527046286976412385308) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 1130517864806744072) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260727) (lf 8560027915313891016712) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 85837127663780156267462668) (lf 864790088998453300) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11511056563710617616424) (lf 963875879145439262) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778323) (lf 1044920335231418382) (lf 778323) (lf 778323)) (node (lf 3449251) (lf 90169483231246) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 134151425392676) (lf 4764803079)) (node (lf 57727112224777) (lf 6420241635954756255760) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575609) (lf 9371810775139363586092) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 1130538757541249062) (lf 7047258181) (lf 7047258181))) (node (node (lf 95667176464518) (lf 3441023) (lf 8781541999571487998020) (lf 95667176464518)) (node (lf 105015105872015) (lf 819738698689347608) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455598217) (lf 117660629778496) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 1062963871671484496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230218758660702340) (lf 13087506460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 9298023790048298139676) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 137998641561612) (lf 5839167571) (lf 5839167571)) (node (lf 2023657) (lf 8707655911099364409352) (lf 2023657) (lf 2023657))) (node (node (lf 6510092319) (lf 12885450816) (lf 6510092319) (lf 6510092319)) (node (lf 516147) (lf 1135030259721961502) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 936833944576983060) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 135249460641806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 8560118003799113007142) (lf 13356032135)) (node (lf 15771984011) (lf 98965710602256) (lf 15771984011) (lf 15771984011)) (node (lf 46734412161093) (lf 98967723868206) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1130534360165761072) (lf 15369543845) (lf 15369543845))) (node (node (lf 5435957261) (lf 864780748316999696) (lf 9076870049835984470086) (lf 5435957261)) (node (lf 35737416605737) (lf 7822284261949826400280) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535388921925) (lf 138552156323916) (lf 44535388921925) (lf 44535388921925)) (node (lf 139654017663150) (lf 1062977065811017832) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 819738705199775878) (lf 1335326) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65424633159703) (lf 100059182333982) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509764628) (lf 1269772) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2072701) (lf 135249057988616) (lf 2072701) (lf 2072701))) (node (node (lf 352291) (lf 1135023662652096579) (lf 352291) (lf 352291)) (node (lf 1466523) (lf 864786790262095912) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 936833944711200790) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 127553281785876) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 135249997512726) (lf 1597575)) (node (lf 8412526040113556504708) (lf 83572547584016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980123837) (lf 1144019866924613672) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1130531060825522212) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3309929) (lf 107763951239216) (lf 1138699)) (node (lf 130304812916909) (lf 139647641436176) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217821732469624815622) (lf 117659824472116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 16845930564) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 774702703288090648) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 1008892084880654364) (lf 12282405043) (lf 12282405043)) (node (lf 5436399631) (lf 1130493675550572552) (lf 5436399631) (lf 5436399631)) (node (lf 16443662517) (lf 6124958618387998687240) (lf 16443662517) (lf 16443662517))) (node (node (lf 828746454143238280) (lf 918828887084204067) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 864790088797028382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 792718756098211854) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072801) (lf 13153894412) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 101166076067876) (lf 4630683653)) (node (lf 57727112241189) (lf 1134986279256309776) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341871) (lf 7527055302971760164908) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 936839992360697894) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3187075) (lf 114361557975096) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 774702701744472088) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729259986953) (lf 138550679928886) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1062958374113345606) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 774708756574732316) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535388905489) (lf 16845438984) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880279) (lf 6789149491433807593480) (lf 16577880279) (lf 16577880279))) (node (node (lf 120958896808090) (lf 12080930868) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115288719541) (lf 1144019866924613662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 8560036925811680657422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 9003074047650059616292) (lf 2617434119)) (node (lf 57728185999369) (lf 94567664025616) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953526449) (lf 7822338316140471222316) (lf 12953526449) (lf 12953526449)) (node (lf 7852564549) (lf 1130511270421233712) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973581) (lf 1597475) (lf 129755526299716) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 7084324427007554584600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936859236700815496) (lf 9372081002112122585152) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1135037413930401964) (lf 1098992668690514000) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 30238650343447) (lf 107213926793246) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 7896125283639350624284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 91269867290636) (lf 14430134419) (lf 14430134419)) (node (lf 2007225) (lf 7674674271766769500168) (lf 2007225) (lf 2007225))) (node (node (lf 4362313745) (lf 918844288233209928) (lf 4362313745) (lf 4362313745)) (node (lf 352283) (lf 783720896249823272) (lf 352283) (lf 352283)) (node (lf 6510321741) (lf 1130531059751780372) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7305649324896429572116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 108862791794726) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 7822239221555506102288) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681079912863791333380) (lf 105564793733166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 891813891691561016) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398537) (lf 918813493921603600) (lf 135253889826896) (lf 44533509398537)) (node (lf 91880723694654925561987088) (lf 109961363914776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535388872717) (lf 138552693194836) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 1130537662458789992) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386017198214) (lf 94568939094056) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104703966975552176150) (lf 117653515862046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 129752774836236) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852565098911132447113276) (lf 1062927584632881164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 15033172035) (lf 1400995) (lf 1400995)) (node (lf 2056347) (lf 11677319208) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1130531059885998102) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 9076843000750429503508) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 96767089967126) (lf 548871)) (node (lf 55528894341157) (lf 16913031292) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575901) (lf 954862082686615592) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130494776941264932) (lf 8523620447) (lf 8523620447))) (node (node (lf 110510650499207) (lf 3408225) (lf 130853024677926) (lf 110510650499207)) (node (lf 90671650296583557193433100) (lf 8265006115321614434320) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 117111478853765) (lf 138550143057966) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798663) (lf 1044936279022436408) (lf 7986798663) (lf 7986798663))) (node (node (lf 114910844559497) (lf 10939924496) (lf 135255768875116) (lf 114910844559497)) (node (lf 106114751783085) (lf 123155503644696) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939107644646129676) (lf 138553498501216) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16309182643) (lf 1130537662727225452) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910025) (lf 109962102112296) (lf 1677910025) (lf 1677910025)) (node (lf 101717107859607) (lf 864785690750451742) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 138005084798988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 11006148620) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3424565) (lf 91270471270436) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 7084252365015470014480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16980091037) (lf 1135017065582231592) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 1130537657895387172) (lf 843877) (lf 843877))) (node (node (lf 909820593553129611) (lf 3244397) (lf 8707800048277673082928) (lf 909820593553129611)) (node (lf 1062952877965025450) (lf 6420169582758764707864) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1035945575462789314) (lf 7527136373262611120182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1621353597059760168) (lf 1071964473856475204) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 15944596496403) (lf 878307490654584856) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308920467) (lf 819740897712603164) (lf 16308920467) (lf 16308920467)) (node (lf 12322920488879407054918) (lf 828747552714588168) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443547829) (lf 81372987424776) (lf 16443547829) (lf 16443547829))) (node (node (lf 237595) (lf 11544059948) (lf 237595) (lf 237595)) (node (lf 35737953558569) (lf 864791188308672542) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 1130511268139532302) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3187075) (lf 1062963868517138444) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 108862657576996) (lf 11074183301)) (node (lf 57728185999399) (lf 864770297587630096) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 1130531060959739942) (lf 1925315) (lf 1925315))) (node (node (lf 81604190059559036492267526) (lf 3441021) (lf 130854232637496) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 963853888912605208) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455614661) (lf 7896125303430559924288) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1130537660177088582) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 918841536836894748) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 100066027552796) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085524113) (lf 1071941932593037320) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 8707610875103090622472) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362330141) (lf 918839882200670272) (lf 4362330141) (lf 4362330141)) (node (lf 12416639129) (lf 1144026463994478622) (lf 12416639129) (lf 12416639129)) (node (lf 1827019) (lf 747682760227078164) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 101164599672846) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 8560081975002093977638) (lf 11208302727)) (node (lf 7181017131) (lf 7379481334988652527632) (lf 7181017131) (lf 7181017131)) (node (lf 614467) (lf 116559775957036) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 11812429872) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288473615) (lf 79169333739536) (lf 127556637229126) (lf 3288473615)) (node (lf 1450033) (lf 6715425574329711493144) (lf 1450033) (lf 1450033)) (node (lf 1663051) (lf 138551887888456) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 16846258284) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447049751) (lf 112155286855710) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 117658213859356) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158293) (lf 138001057775628) (lf 64327135158293) (lf 64327135158293)) (node (lf 1024123) (lf 108860778528776) (lf 1024123) (lf 1024123))) (node (node (lf 6510092313) (lf 13691543628) (lf 6510092313) (lf 6510092313)) (node (lf 1548443) (lf 918828887084204072) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 747682760361295894) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 96766955749396) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 107762206408726) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1144052852273938499) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 963870381587218472) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 1130504672546062372) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370117) (lf 3195235) (lf 7231952435987167510576) (lf 110511187370117)) (node (lf 90673421238057828838834188) (lf 109960827043856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7822338331541218279556) (lf 105565196386356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 1130534360702631992) (lf 16577798375) (lf 16577798375))) (node (node (lf 114361021636750) (lf 734172511369134104) (lf 114361021636750) (lf 114361021636750)) (node (lf 105564995961004) (lf 774704900767727644) (lf 105564995961004) (lf 105564995961004)) (node (lf 990906280989769924) (lf 2056219) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727329415221) (lf 1130538762373087342) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825410069) (lf 327715) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 1144008871808172062) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1130484879860072462) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718399) (lf 828759092217905164) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 6789194542823244169252) (lf 1409359877)) (node (lf 1035927981531652258) (lf 774698303697960976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592303) (lf 14227767336) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 1130500274633703462) (lf 843843) (lf 843843))) (node (node (lf 42333143965709) (lf 3285391) (lf 135251742343216) (lf 42333143965709)) (node (lf 26941189349415) (lf 7379400274593406222360) (lf 26941189349415) (lf 26941189349415)) (node (lf 1035945575395639430) (lf 9371810780636921724982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353596925313064) (lf 1130538759554515012) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 46732801155093) (lf 10939990040) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864371) (lf 10469310492) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 891797947497889800) (lf 1712209) (lf 1712209)) (node (lf 9298262528114529304756) (lf 6493992579054663139336) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 35737953542169) (lf 900825483422728222) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553853078) (lf 1130517865209397262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293443) (lf 1071986461069115404) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 127554355527716) (lf 1006706695)) (node (lf 57727649128485) (lf 9664004112) (lf 57727649128485) (lf 57727649128485)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1130534359494672422) (lf 1876069) (lf 1876069))) (node (node (lf 79174434898054) (lf 3359103) (lf 8781695115361749106744) (lf 79174434898054)) (node (lf 131404458762415) (lf 774702701744554008) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912455614601) (lf 116561118134336) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307900154029) (lf 16846028880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 7896071240443822080028) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329702032) (lf 85221680726028) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023669) (lf 7674638242969750470664) (lf 2023669) (lf 2023669))) (node (node (lf 6509813785) (lf 1008913531800387648) (lf 6509813785) (lf 6509813785)) (node (lf 12953526425) (lf 14362001438) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 882790749048438804) (lf 2056403) (lf 2056403)) (node (lf 3260685) (lf 114358739402766) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 7305739406784581795878) (lf 13355835527)) (node (lf 15772000427) (lf 95667175669776) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 9371954890327439704108) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1062946279485440048) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175837705) (lf 810737552788455440) (lf 135253218738246) (lf 26939175837705)) (node (lf 35737416622121) (lf 100065759117336) (lf 35737416622121) (lf 35737416622121)) (node (lf 15772246155) (lf 9298113888429124780108) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663206) (lf 16846323828) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 100615582834823) (lf 123151745310750) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 139648446742556) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200348022960848916) (lf 138001997414412) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 129751499767816) (lf 2089211) (lf 2089211))) (node (node (lf 10625756967207314849808) (lf 14228414548) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1564827) (lf 1144008871808172072) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 1130511268676403222) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 107762072190996) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 127553416003606) (lf 1138823)) (node (lf 1026919682631049378) (lf 6420151563962208682000) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559221) (lf 963875879145439272) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 11007123492) (lf 15101321431) (lf 15101321431))) (node (node (lf 900803497552822404) (lf 3211625) (lf 8707691961886615994416) (lf 900803497552822404)) (node (lf 130303739125925) (lf 117657408552976) (lf 130303739125925) (lf 130303739125925)) (node (lf 1630279) (lf 109963242962996) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 936856485035114564) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 107212584501272) (lf 1543675923) (lf 1543675923)) (node (lf 105564995944592) (lf 918820090991067164) (lf 105564995944592) (lf 105564995944592)) (node (lf 1062970472298815684) (lf 698136016694919176) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13724904574675183108148) (lf 936823494652559368) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094462613) (lf 783720904101576748) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 963865983540641822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672326) (lf 1130493675953225742) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089185) (lf 1062946276330831884) (lf 2089185) (lf 2089185)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 8707655926492527198244) (lf 2483134469)) (node (lf 26940786663461) (lf 918813493921300496) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228309023) (lf 16912449576) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1130511269750145062) (lf 1990885) (lf 1990885))) (node (node (lf 81000833945388945089052676) (lf 3309941) (lf 8781532985775163473976) (lf 81000833945388945089052676)) (node (lf 61026049810447) (lf 9297861658262689251352) (lf 61026049810447) (lf 61026049810447)) (node (lf 40136939708425) (lf 116560447045686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 16845946950) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190675) (lf 107212852936732) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 8264916049926136627228) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 9127026696) (lf 6510223433) (lf 6510223433)) (node (lf 69826975162455) (lf 8707601867903835865096) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 103364630364308) (lf 918833285130903604) (lf 103364630364308) (lf 103364630364308)) (node (lf 11511025036863824265240) (lf 1008911876090232862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778315) (lf 1130531059349127182) (lf 778315) (lf 778315)) (node (lf 3482023) (lf 8781388847497343172622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 135250937036836) (lf 1543626759)) (node (lf 31339370061833) (lf 6641602564839673528336) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575601) (lf 7527172396562072010796) (lf 12953575601) (lf 12953575601)) (node (lf 7047258149) (lf 828759098861748272) (lf 7047258149) (lf 7047258149))) (node (node (lf 95667109314694) (lf 3473791) (lf 9002902928456405270596) (lf 95667109314694)) (node (lf 131403384938639) (lf 864774695634141208) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595131529) (lf 123158187999296) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598604) (lf 1130533262801600592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957683957892) (lf 10939072542) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 9371810766343270563868) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 85222217662476) (lf 14430150867) (lf 14430150867)) (node (lf 2023609) (lf 9002803816279254106120) (lf 2023609) (lf 2023609))) (node (node (lf 1946361873) (lf 13087801408) (lf 1946361873) (lf 1946361873)) (node (lf 516139) (lf 16912449566) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 10403086356) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260687) (lf 82473304375316) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122313) (lf 3490135) (lf 8707691956389057855526) (lf 1122313)) (node (lf 1417261) (lf 9297969740255699828752) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130538758212337712) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398541) (lf 864770297789153296) (lf 127557308317776) (lf 44533509398541)) (node (lf 26941055115281) (lf 8265006119719660945432) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535388921869) (lf 139651667968076) (lf 44535388921869) (lf 44535388921869)) (node (lf 139654017630382) (lf 1130533264412213352) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 963853893275631750) (lf 548894) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93694038668630720082395158) (lf 105557411561502) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 2056204) (lf 134704470319301) (lf 134704470319301)) (node (lf 14020088513050675347516) (lf 8707908112678497615880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 417827) (lf 14362001475) (lf 417827) (lf 417827)) (node (lf 2056371) (lf 900815587817930792) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 10403102742) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 129752305074196) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 8707908120375079010326) (lf 1204363)) (node (lf 1368103) (lf 702640708720492560) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 918844280247222312) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 1062939682415673380) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1006739467) (lf 3342697) (lf 108863462883376) (lf 1006739467)) (node (lf 130304812884133) (lf 9372080975723843518480) (lf 130304812884133) (lf 130304812884133)) (node (lf 127008023060679) (lf 123157382692916) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 1044942876092203076) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 810737553325326360) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 10469228572) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 747682759421771784) (lf 7449747471) (lf 7449747471)) (node (lf 139104664576181) (lf 6493893499862860808200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84122707067016) (lf 918828892922937388) (lf 84122707067016) (lf 84122707067016)) (node (lf 1515577) (lf 1008905279020367902) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1130500273023090702) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072769) (lf 1062957271447273484) (lf 2072769) (lf 2072769)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 31339370061863) (lf 1143993478645268496) (lf 31339370061863) (lf 31339370061863)) (node (lf 8523341855) (lf 95669054717996) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 1130517866820010022) (lf 1990887) (lf 1990887))) (node (node (lf 25840603766799) (lf 3219847) (lf 8560226100085774745656) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 783709901133430808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874309) (lf 139650191573046) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1130533262130511942) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 878296495806578716) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 7084360458003596869660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750395921) (lf 1044920334828765192) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880247) (lf 7231871349203642138632) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080563215) (lf 12080144436) (lf 2080563215) (lf 2080563215)) (node (lf 101717107974297) (lf 13422362654) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810635) (lf 1130538755930636302) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 96766553096206) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 6789194543922755797030) (lf 4764917767)) (node (lf 89464347826477860678582308) (lf 9297933711458680799248) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 869299194305118384) (lf 7896125292435443646508) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 891809493645049904) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 684626312694005776) (lf 130855037943876) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 7527046284777389129752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560226109437932765320) (lf 112163608428616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298226494919463764140) (lf 1130537660848177232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830836387863) (lf 98960543219742) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 112160655638556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309182611) (lf 137999849668620) (lf 16309182611) (lf 16309182611)) (node (lf 16443580601) (lf 101164197019656) (lf 16443580601) (lf 16443580601))) (node (node (lf 6509797393) (lf 13423370312) (lf 6509797393) (lf 6509797393)) (node (lf 94905178124558540946620442) (lf 810742494416699432) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 1071941933398343700) (lf 8389402717) (lf 8389402717)) (node (lf 3391773) (lf 90169885884436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869319544422404) (lf 3473755) (lf 8781541983078813581350) (lf 79791760605869319544422404)) (node (lf 26941055082509) (lf 100065222246416) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 109962840309806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 1130512370469748792) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219409) (lf 918841536031588368) (lf 129757942218856) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 112160387203096) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 59928820162573) (lf 139652204838996) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662547) (lf 1108013062084804712) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870385950048390) (lf 107213926793256) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 327710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 138004547862540) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549869) (lf 828743699054886924) (lf 16980549869) (lf 16980549869))) (node (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (node (lf 9224227824150015983770) (lf 819754091852234792) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353181) (lf 1071941933532561430) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 6493992586751244533782) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p32669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4804426525d83e61a2c113525b8d2646ca904c1f303160db49048080a4b30ac41125257855a035a92ac8831011494692886a4a4a7171c2865251910622728f6c2b3044916be23684cb23d916b62d685c50b5d493e03a917e911b11ac446524186ea4902926c6870b2a1272925d23100aa227403f839b91061f121ccc39907d60e6a8e8c1f123a149060f99240a4930ab406a524783e60dbc123822723f21ab23eac1f305620894063880511721f52922c011001a05d2921c00d02ed490633f805d044d129e23684a68fbb22bc3ee436780de12aa1b1c36707c60d8a91fc5ed247b185c312516380ea458a91dc1430bf2160a623c17d1922104c620417d8812100c2028c4682f305f400c817895db0ec41d183ad15d948e608c814e8dc317b431246dd8dc218d436e52378a8217bc28b52358ece179c05891cb0d920a34919c8c9102322c440848139092204a918c67d0d5548be13182bea45b19d410e522b888e0e4a914c11902ed446e15f87692235227e41f889ea2a319b48a852278f3e1b62105c1f1006e0a1410551e586360f7c8f288c0a44b488c58381d31595488e0e581e517a548869108af903962ee2910c1e303a22b2a90fc0d104da0aa28e1c46b0bda17bc24a41d7a386075a41ec3df109220f21bdc37b11aa20b645d882c83af075c55981c51591075e0e581d7163948761c88762837b06ac0de415982b207a40f281df155922ce45f88b2a4371e34377521983fa09b40145217942628440e48a1aa42b0dbc113521380361932908c46500c2127245ac8af1169483e1f383f9054148360fd86990c99482e0f9818706ea01e4904c227240f1bd43de5205821e0262901c063021d1fde03e87f7240322fc3df51ff9132207e45c881ea3fb1aa48fdc22523f31bd444a51f7917a206a8fac019003e033a8f9c4c5097234c26f0ce91066a37828f8c56d23df231c437c8bb10dd47b60228492a3d72a2451581c7147547a632687710e06175a8edc1c714593e4e7c991c5a3b647127c9cf931439479e5b58a99038a2f4a8f2c8d11069478e217845288fb118c23e51e1917a21528efc5c30baa143a8eec36f18192d266618bbf039a2bf258ac1f104152abe5a48b15039a2aba8edc1dd03ae2be23bbc7670eed3e4e54481d9145503ee07680fb01f23e4a8ecca13038e28628ebcddb031a060c69f80651bf547563b3840f0eed1bfe3b886fea3a7118c32a84bf08f91bfe37f85d6a3a30cd432b803b041920be1db8801117a20ba8e7c11902a147362fa84810a1d472e20986c90ef547262ed861ea38f1ed43f451c5956a072c58f51c383ca077c0e98aa082b3056455981dd15ed05660eb81e316a1054e0a9801102b1026e0fc80430ce60d5410d40998136003404c47ab8092123a3d4c00b0f561ea28e0c6c309e146ee03991baa37f233c44251bd860e450a8ddc46d0b4a1a6c25751b988961e428dbc667091946d633486b4a36707ec1c38232a3631a4c11951af83f61a4c11851ad8cf21ab28d5c7290ec546a623684cd0d2212b28d3c31d072920c68c98830a34b22f444a51a3823205ea3c8c76f0f2120ce4578832a34311ac0fc804b0051467e2ab85d6a33b13248c6519b8a16152a45bd1990d551ec63d888b69b7736f46dd85d6a333464c44b51978cea012c2485195910621428c9c8bf0fed46461d08ad2a31f13348c6c69123111ffe08d83fe8f671ecc3ff40a7835e029a8c5c2c705860ffa8b0c0a5019d1f968b087e4895311b4254518988da12aa8c3c697230b1a7c16e511f83f6447a8bfc46d22fd0d2e1a586730e021cba8c1c3e505c1447e11986930d3e13823f5c7b70fd5219e88f8866a3031af4377517f8d3e12aa8bec69d046508d60fd8234a2f7150431247e18be61f828bcc425037545de0a5813b005145d609c8147005106ee2fc81baa2e717d42c0517188da12ba8b7c46d0d3e12ba8afc1ab22bd45b60fd869f046945ae2f785410a1d45a642787cd91721f328aec1ab22b9218e46888628fb322bc3ec48a79172229a8b3c5ef0a1d459645f884ca2c71a7c1194007800e000432c86cb08fa229c45c884e90e3234443847b78f6e219a407c8c5101d458646888c090ef222c43b47b58f6a21d28a9c1ab22a5457e2fe915d883606f28adc5fd221d454e2ff9152a2b31aac8abc84d117e225a8aac1af019d454e21381bca2a31af436c514f904e22ec463514d8d2a1bba8a5c26b05b9452631f86450ddd451e31986350ddd451646788c0a287106422f51418792444a89fc39d07e60b9289ec1fd03fe0ffa89dc26b054d448e3b39122a273018c04a800f019d1f7e46287dea26f44ac2294c5b8812101462d4825918a209289ac46f08e2175a899c5550ae144c62aa859aa25f0c74896c26b083e0ffa895c8c3108544a621081412219449e54781d1177d44960de81b908420552891c5eb0ef144860a481a4911b19c424946f78fea1bd645e880081ab1bd431e86f681a7034c00b80d4908f236c22987bb8f76211a40cc7bb10311e9e3d3888d0c61446e88d8788a23f22c446b511d82de068a88dc8d7102f22c440b481591a2205288cc5570b05230e46288c2a22f23443f2511591b21fb644587ec919f23444675113882e117a888c8cf11a22102887c1ab0fc310940de47b98f721f820ddc1ab028606ea886c1ab0375442e36283f90bad) (ReplayFast.packedGroup 6 0x2bde16b8af6a5c34b8480053078786117a982c837110d4c0e34e8230a603048c014457d8afa125297cc63d0dad13d627a883aa5af1a3493051698cb2027c01c8283017245a423e40e989f6474a05bc03d01d2027c27e80b69f6b3ed497c92d6a5ff117418b52fd87ca06f297dc6510d494be697c8fb490ab017442a52f980d2413428f91710d2e414a97bc8970d494bd634b9170a5e717b42c052f18bde1432977c89d0d5949de32986aa984700e493b4b798cba11fa56ccad91846057c5bc52ed85620892975c04525d3199c24852e7863a0d7a972c067012d4b8e20d910ca5c3165482b52df8646048a8fdd1fb207e4094121902ea5bb171c31252db80ce472a357c491091e19c42c146ad8d5e189c356524ba49640f296bd2d720994b6644a86a4a5af147482352d58afa2232969c06909514b460349124a59f1a4c35a52cd89da029a70ace131c2a175a89fc447227d4b2e3d78808a577198c35a529380b20ac433f8224a5131954354527789fa474a92cc6530d5d49563368490a4a31a3435a924d8f2e451a925d04f04b240ca923d147252d48d62f99215884206f2905c4fd007219548ac91d2a41317cc0dc4fb78a3a146c7db51fda09a411c25c904ea3f747ec81a823f205147ee12382592045472e1658af78d3208c23ecc6510d4d002e3ec800a95672bdc56481c7156544d634f84aca24b1a4425646ffa26a1bfa885c05124151f5602c87d491a319fc92348c5897a492a45fc245241122f60d59124917719fc8fe48b98ca249da458c67f23f522be33f9250914319fc90a489380a64a4a448c4132469222e3b9910a9113018c95d488380a64962440c06124a921fe232924c90fb018494448498ece472a3bec7670ef9083e0f8820e841307c4104420d83e208320dac1a7036911e6231847888f7118c23d41c183520702111c1f304451276232849c844b07cc112478b8ed21e2a3c3c7690f0d1e163b487848ef31d9c3bc477b8ece1dea3c4c7690f111fbe42487ee8fc721243f14839911620e242fc88b111120fe445885e904720fc41147c7907e1f1a3d7c8830f5d216644188588fa3220c3e846bb91621aea42ec8b110b9202e458880a904f22ec4134837918a20da3d6c8c50f5920ee468883a9053234441447f3915e1fca134c8b904d11f2e45f87ca8f4b22f43d246bb91421aea318c8930c6121ee44886308b7321f42dc487990fe16e241dc8790b7120e644085b8906f21ec2dc43df90720f7a406c83b07bd1eb641b83de84d32034134400b8f5a002a3d2c7a500151ebe3d7800aa4f706ac93d52c98d2e129a92ec06124b90d9e2368366a45b07e4916420b8cb6082a8e0c46f2381474612991d08f5711ac3d551bd888646f28dbc46b236d46ce03891b2a58f1a4c8da47e183561f82091c1ad02451c263b88708846307ec118422f83f608ba278c46f09e106de0d581b6837306ac0dc421d83f2087210dc1f90435085e0fc8216843307e410c422d83f608b2247c46b091d125623584948d8b1dcc36244ad88da12b2194c1ff065115862388560842b07e410a47818eda1e02891c415224512462358490891b11ac246517d80e245f294dc69b2535496e038925aa4e701b4939516d80ea45b28cbc46b232d4b161f983ed07294b0e014864104614b062ab85a6844f19fc0f991f9044d0d361a683fe8557019c0fd82c904610a9615283e505554afe3a48762a57b132c8c452bb8202024a95cc69b231112be23684aea3fb090c8fe52b780d24ad634b9188a34b1af436b48018cfa20048d29230a25f111c89752b38d321bba958c067071149de12c86a890ab091c93b480183e611944008855044e12741b4858b02f54abe1c083fea3f7090c0f991ad056647ea05bc1b3016d494612186aca3fb07cc15991fc90a3494442848758c3646e22cdc5b910ea166a90ac247242a47e68fc86aa81a3024c00780d0a2fb07ec1c8917c871307ec1c452ad910e21b6462886c8dff1bfc2eb81210ac14aae03a916e88ff118c23f52a983e6089a93bc1f30cfe49da953c0db00f9458e0fd9162a3db07cc8f652a58b7221d643a88bb10f9458e1c39162a54701bc8b852a18caa4a7e33c86a887131a741c4521b8d7a486a94ec6bf0bad227e3e3889f0d514a3644f87c68b47066c946459d8b4616723e2c7c505fe220c410529b88da01cc2d284aca53317d42c144ab88da01a425552978d1a1ad2452c8bf11494a5632e856b0e2d4a4e122836f105e48523e9c8bd0fa54a4614186590a0249d28fbd1f705fd4a3e06b82ad05fd4a360208096801300240b4483591a220d41ef525983e6090492c528b8cc6020a944c36d24b94a1e236869109a212aa942c1fb22c54a0e3a48398a503065404b51b183f646c22c4c041012516162c285bd0b1149fe20c82a0a4fb1d242d6449388d6124a93dc5f9037149e61f982daa3ef47dc40047db917a1f6a93bc36d044d48560f99214a4eb1adc3655273859246ba938c6410c8600a292ac46506ea493492e925510b116762ce85d6a4df05cc0d1526d8d7a49ae377873b0c9949a626486b4911f22fc4478630846707ec11947b18f622142257c749095d499e426807aa4cb07cc02992158d124852041c6bd0db50206040800101050e261c48232a4c7118c019847ea4c31af437951a3832e468a92fc4510771480613983fe909b)) (q (ReplayFast.packedGroup 6 0x231c46688270f7650646125437a7ea501aa1ac171034550ce09f814327f520361e6880ca86317cc8944ce582822bf2406c79d10192bf6213910c901b0f1c1b58bbf06862034661839f02fa10c462c8c971962309418d82f50406114c4218825067a2a3e0929208901b4ffc661436b86862efc57e87a12862106c1e781a903762a3c22f93070f321e7c2158443196231646728c2519c2339c674880d18fe18242ed841304c60ba48af8cdf0dba212436488c1212e233c41a836b0f0d2a3e62c82e70376454c0db915f028233940e98c25151e325c131840b040633846738cdf0d921c4c144923328392a3e547830b18fd50c667281c916b550be34e822ea85b098c1768890a843185421f8739284150ae036822ca827504c4635429887e18543c4542788860c2c22f541f828206da40cc66f04310afe15f88190a554efe221941e8fc710449df87130fc62334a0e5425818a3f12a11c7030ac150860b3878b222a070257ecbbf0f4233940e78afca7bf01c41164ceb8cde085a406c7690ece33aa1efc43703520f7c406882d102e4f7aa0fc30b2281507636485e70ef9506e2f3884884f30f6c13c833ea83310141d682030e26114c1ea833ea82f1d5c2d654158e264f42282c4e90a09504e4378570a82308a4915540f8116044aa06c4330f0d502e1d691e2a60f110498354098a66187aa03c40f0e261de21a1c343177d501621281b7026a04fc0de85bf010a00a490c93dd0202029aa01c4e9107550062a285ef0c494ffe0e38b5aa7fb171c28953fb8a264fe628793f78cda124a9fac83911954fc60ea8ce486870d0c0ea93f119c94fce229912b0ef54fc61a181c70fc22d6a1a1c34319854fbe2748502a7db05242c153d1881e4f443bc47e9905a1fa29f5c699045d4fa62a28624a7cf186431253e58ab2048a9f1c23b20cd4f8611480cb05b54f7e1bb81bf05754f760db82a7054204fc8ea4ac38c262b0a8eac66f04352abe2ab85a886872abc3d093dd08324f7c1e78a8f19ce339418681c908be2d6c1f6844103760a9c1508cb119c206dc3638201024a050464b831b081e1c4c1a191d4a7bf33940e4915316b50d0e463882706854f760e98ce4a7b74b7428953d982920d829d7c637275d2abe5578afca7af018c06b4cc19196217c30f4aaf830207340e181cf19822aba9dec10f02260a8403193bc998333949d28b5a958703140e04aaf955e2b0c2f98cc08fd71fac2954baf88822bc61e2845e95872b0c0de8aae958710642128aaf955e2bc40ec81c715852bc657881c3175d4f56919828890d31a6c25347ef818a184c3b486e90a56219443487b7106e1fbc46b81c10b221e2a9e7c61109d24f3a9e9c6e90f114f468a78340a79f1e24433852aa79b11cc0928580829b053488653cb8d922db29e4c83911b14f1e437856ca78b110c17053c38e721e1a9e0c5c50afd4efe20585e3016604c40da4819903221a29dec043012d21de43b88d8a7771a6c255483f907e232a9dccfd1037e405a9dbc8c910ba14129dac2a104de1b5a9d9c04924a94ec60d98feea75f191436b511388820ef488953ad808e08529d5c43f03821e1c0ad8731072d4ea65c680b3163d4e9e3348216a74b17cc8ae53a3818a2ff29d0c5f303794e7e03984a8a73b198499e539b832a48a29ccca17018a284a9cbc669272b010c10c52d189a24b42418c20d066e20c29c9c04f01c601e29c8c68b04494e3e99e80ef0fed046e08d8328a71b09dc17e538b806203bc3fb9370a71303b4040538780fa0e6c44e9230a70b01bc95a53838226292a5bcc56b16f121f643e836d105d2bde0368af6a70319fc355537f82c61ea29bec673042d4dee26286aca4d3199c93453638cea4d8a9acc04726b14de6006821a8e031c04194525f84ae060492f4009837e00229bbc675009644ba9bac0470ce60d6c10d53738a662c1a9b8c65726794dbe33a804b09294db62209140a6d701f4977c39b25dd4da640f82fe80ff00cc03f48b78cae19e445b933ca6cf227c953c02d009e4a9a9b2c35504354d8e0258492a6c3227c03e535f8572145a96ac04925a94d76282885d10f14d6e13f82fea3db1a148f653598cd24d5e1a9821a91071a14441420d866e08329aac07323194d36330847ca68f1a449a3465f8d0a00b406d934c841b197c106535389a61ad29a8c4eb0d894d3e18e8396906320c41db534d85724d2e03e9349a40e08929a3c4cd06cd4d1634886b4a687133435a53418992124299fc69f046145668ac847ca67b00dc13f8b14a67700f419a820ca67321bc2dc53378ce6086a3e4c03f096a1f2410651ff85fe47fc35653358b7616aa999c63323114cc620f913aa65f05b4091532580ca066404b47db8086019c99247d18cd208623e4d193112e48c2314c1bf013e09fc01b805703e2045c0d980b50f921f3c3e887d30f4a1fcc3fe80c70c5207ac1778b148013015c3e987db0012031a996c5c50c494cae0d98a22a653019404a5327866a474441883baa64b1a4c334912f846608c410d912f04314c8e33a821aa643106422f931f87da0a9a98ec1bf146d4c6e02284d501294c6633a8218a62f01940cc8092a62b010c10a5313a3a24c468c988970d4d4c3e0338092a50f01a49434c0f873e0e641b68c0ea61b018c049530b82821084984c5fd2219145e33f82490449144628885bf0a2d) (ReplayFast.packedGroup 6 0x6448b18e8c966301542588e4918c62cc47604e4989622cc46b64c6385060bfc40e88a525223a4c598c69f06cd266e01585d50b96170c2e88d7d1ab2388c0778ed505fe207441088a507364a4470880491b86266c9c4807909620154995499b835a06040c881851c1a37941c38174841f266c1078b311c3e0f9c1fc82a712ba318c6be8e48860b207c2288304a6570d9c70a4ed58cee1a7c3498e131c36015432884bd26c139260d78bdd056a035c6ca4e1f9a363bd412d82310d26386a598c20f13362cc477a824d049e08c43498d3e96632cc410783e707f20a9c4ae899b18c635f40d7820b0ff2207c56f8e1f01ae345a70fcb3107ce0fe4153895d1336318c6be820b0ff2229c40f8adf2522083c0d78e1f01ae369270fc0ef1afa257402481af01ae0f9c1fc82a703563634084932a987b4d4c0844b31841e0f9c1fc82a712ba266c6318d7d1ab2344c12683e707f20a9c0d78e1f17b9083e1f383f9054e25744cd8c631afa083c6ac8b31049e08dc6bc91af1ab92cc632d80450d6e00ac0d58b150ff2229c40f86cb28a626846a782b516622e0c0e282fe934306bc76a420f8b8617544ae80450a2a0f9c1fc82a71336318c35b8d7d035e083c4d0865b04161fe4453881f25221b2ca298adf1daa369256fc2b501be0bfa4d0c0451cde3842107c045041e38442808c3d05662684702420f808a093c11b820f0a023a7c8d78e34841f08dc32d80410d6e00ac0d58c3d166a1b2c17888ad14b61ecc04589a1041e2b7c0958dc698c735f42ea85c31b02388c7248d47008a1454753850117ce093c11b8c629c9336042ea81ab0b8609345908e491bbe0124781c5151d4e39be2808be69c9306cc6c0499b92ba0f9c1fc82a70baa06b40d585c3035e4684023851513363a9c6c08ddf0a020a0c6a1c1b31669318e72691af1df1266e2e185d5035e06b48d0851512ba010c1f383f9054e35d40d782831336140461e89a101ae516a4d0cc3d0b960fbc118869d0f221ba4631499b850634ac4cd8e3504621a4c74f825b17d9266e159824117b925761f383f9054e51546a183e707f20a9c0d683ef035e39bca2b8d7d12ba0b740fd89a092bb35f40d681af1336257478182b31c924b0e0fd92c292bb266c0d780d7035a06bca2d81fb005211ac4ae4e1f856a035c6a74d7d9c3e512c6be54579cde350c1f383f9054e17540d683ef0b8606bc28a846b005207ec16e935328b6266c70f94571af9387e13f82831c3d516ea2d82b505623932a2dc5d50b96170c2e88d99056636ea9a9c1af01ad39be6a183e707f20a9c2ea81ad07de170c0d78e6f1ac239cc704945d050a1454235802903f60b74716899b0572035c6ce4d4387ce0fe415385d5035a170c0d78d431cde3584a2d8e09050a5174289851508d600a40fd8e2d0c8618ec4be823d26a639aaa2ece09050a06b40d7899f09fe14047318e5b08d600a40fd863b1c5a124426a8d23047625f2a2dc3e707f20a9ca2a54599c6a0ac46d254579aba353c6ac82b10502266aa2ac1ad035e515a6a1cd4307ce0fe415381ad035e5154140828328ae35629a5c1af01ae455415680d92695515e10c81f90c7200a2a2ac3e707f20a9c0d681af134e26864d48028933f06b40d7899f134200a2a29d45309fe13ec6b454539ae2140474b5451835a06bca27c97d12fe00a24aec9a112ba03146d285011a9d513675e84d71deb3bd411b824d1a3d3bd670282411a353af675e824f0486381275ece1b046e3912751c9a7005136e608191549a8706b40d78d7d1a8600a40fc8e1f04fe0f9c1fc82a7134d350e1f383f9054e350c7248d7d035e11ac2368ea31d7a00e434580611dea387c13f8661046e2c546dc87f49deb18e410c4db98dea4bb411292571b713b5608180cc9a8717540d685c3035e07ec014846b0c721454a268d7d1a86086470f4d4388d63a8c31c869904fe268427e8ed5289e3bd4a28824d0d6a13646a1545184fe25faa27c24f12fd5136a2682811351513631c944d050626a2a26c2191ab1266e0d681af1336265c014544b85023562a24c0d922a9511e1aa8216a88b19b4335857ea88707f40fd82daa88307840f38a1099cb155c2c0435b86b63392a1fc27105c11cae2ee85048e3f1c7c395864c87a7098c06183d2a87b139426e869122e10f4e176843d0dd2446a148c5cd0b8e16aa145c29107a60a2a9f8d3f1144e072451a53f183be074c58951338a9e14425a4c91303aa24b23bec5e50e261df48f7913286d71afc278434386d60d0c5a453b78bce4edca0e434386d62efc1a193f095fb17fc57e53f1a7e2330aa1dc14106c550e679b9059049240aa1a2d14f068950ce33586d90c8b19143974ce58ce60872171c5ff19c90b7e17183ed05bd507e0a1927aa24f1084a0f48498bba3304424434386d62efc8938342a8330ba4131828ca24f071c661434386d60d0c6614c5b8aaa20ea1a1cb5b06861e5c674480d828616021a1c343177e203462d912699c34b1416e4c5b99c21e742f986250b8e506436e8c5b287218543b484310352316466f8ce709d21b242f3877b1182445c467883b0f0e50a42c8c59121f2147c0e054198be650cc9044ce198b215142f981b9028650c4670879d0dba5062a1cc79d19c617cca18923d0a8a1b740dc814318b23384a0ccce72832114466f86c9218950662f28c97280e))) (q (q (ReplayFast.packedGroup 6 0x317e0df8aa098bb19ec3554c4384220a825c4c50b09212cd628786da966725b40e389cc966306b40d792708e771cec3ad870894b714946ce499b9336397a511c3f907de06bc346869305ba035a4cdce630a3a36724aec36f17fd1c8636e87210b05001e0038e66914703dc27e8a5a8d5b06bc9c2808d019d18a607981830c51001e0038ee48d070f04119407980a2061403c400792ba0f9c1fc82a7000e170c02280410baa14546ba82830d5a14043418dd68d5b011474d4007800e34e205cc09f01be02e2341c1ab1a850c0644b84b10d59001e0038d74841f01540d780d705ae35740f8c24101571a2c9a54007800e257401583e707f20a9c07780ab06021a0c02a81f1041e36d49a982ad05ae3914120868b044a4d2c40184b723263a7c105804b1c35083e02a865104b612f49c341f180aa119407782830056027c451820f1d3e012c0248e1b1bb607c4126820b0fea1fe43fe87a50f9a0e6c05a812700f1083e07784b7041d228e328825b097a19f49b3468380561a0c07782831d72096c45187bf1006207417f82ad133601246e893531b524a4c9c98e39030a064434c82351be226761c38e7c933717542e1851513363a4a451c6510baa06b42e585c30ba206bc8b29193041638548d08e930a02130c23e4683850617542e181af0d2e462425884c70a2a228c4ce80d705ae266c74f8e3504b61a0a4cec2831b4a266e2808c60914703bc1078e9f04b64bbc9534301815603bc141807712ba00ac1f383f9054e17542e18513060213fca298ed10096096c82681f126e21fd43fc87fd103e0e6c17f82ad26a604346d6804f133a4e4a180c5d50b86144c077828300ee0f9c1fc82a706011a0e029867f26950c060898a5a815703bc141800712ba00ac1f383f9054e17540d585c307ea0c0410081f10cb6093499e87f50ffa0e6c3ad86830a26228c2328055271e01e425b84bb1d2e3b7402483651baa0cec5998c430156049c3d248a38baa170c289824d0cb64cf43fe839b0ff21f343fa81f101de0a0c03b802b07ce0fe4153899b0962228c03c899d021a4e1475a499d805606ac52d8a2311da13fca2980ab00921e940938dd49147001402780b909fe228a4cdc24d0cb64cf43fe839b0ff21f340778283271e4a9c00280b909fe514c6d68eb109924e12341c301049a196c99e87fd0736001c4ae802b035e463c4cd938f254e01540298da90d0638e24cdc24d0cb64cf43fe839b01de00ac75a8055096e01e474d80491bae0644456c7611d0522ae75a84bb1d99228e6d693851d610c06180828300ee0f9c1fc82a711463bd45f648a3850625741f383f9054e17540d685c30ba206bc8d080470cd24e9c28a88a31156511c2c38bed048238d46e38e510a0215ac62e48ab850638c473c82411cdd228e1f383f5073e1d6c1b0430185060f9c1fc82a70602095c5f6488b835e1a0e16b80d68603001c34680ef07ce0fe415381ad035e2bdc1198e1723424e9c96383c10962368473c820f8a0245a2003c95d002600541f383f9054e17542e583ef0b860fd42e8888b041e0b74003899b049a096c12b88a30602388c77c86831d19228e1fa85d11ab235e46b286838cd21a4c1c48c628603170c2ea895d0b96174444583f907de083c16e80071336093412d825716621454170802b002600541f382a7050603bc34188a306021404a2993471d250c0614185cb0ba2296c1808e791d26208e8b183890b5645ba180c283171206ac59a9291115a208c18048a38356386c74f80470a02350c6ed46838d063a7c32c92910a0212dc37dc8ab232a11f2341c68308ca0a0c35b869318be383473c86690cb24a44280864d1146267437d87a698bf1a4c1fa85d124b60e2462f866918c71934a23870898bf172c24b85d10b6238446f28e290a02165462f4b31802600541fa85d10096386c6be8e0c9337001c1fc83ef041e0b742e185cb0baa1744445895d002600541fa8b31133611cc631824f049634fc6938d7d8d26199c1c4864d0ebe1c224cdcb311a260a0c1f383f9054e25741f7820f05c2266c2ea81ab0b8606bc28a8d2b252214044568b351712208c0678301855a03640e3830096630f9c1fc82a712ba0fbc10782e10baa170c02280430a2a35f4598810328a63182598c1af07f20fbc10780cf05c1266e2ea81ab0b8636046a38283008a010428a8ea71bbe14046a1400787f20fbc10782e1055a25741f382a7035e001c598802b1336373c6898045008635a46be8d590cb20bfc58a8e49a32620726e7c28305fe207445291932522082c631cc630096011468d4c639a56010c708499b8baa170c6c08d4705060114781400787f20fbc10782dd05c20ab44ae802b000e35f44cd865b162a1fe440f82ff07f20fbca2482e0800f0fe41f7820f05ba0b844ae83e7054e17540d685c3035e468428a8007166303640674007808e06bc0d691a1055a00ac0038b3118c6392414182ff103a2084452839b252201e46e78181030a06446f68e791dab0e1c9224e499ad212dc7244c6398c601f2598cd811d4e0a0c7374007835e06b48d08b31000e0204631c7c1103e0bfc1418d74800f014402a81af035a46840c08c63000e05d476a83871ba2064473e4ed580a2001c8b18ed50322375a003c6b71aae001c6f64ed58d6e359473c8007850614040034c6380a201546ef8ec11bfe) (ReplayFast.packedGroup 6 0x49c71c8e131cfa496c9ac8df1030a3742093c4651cce095c120827f035a06bc28d851d024e46847028e231c3e0b5c6ca41279cce09fc13b83030e4222b43d480070baa170c287928b1d4e049c3e1ce231d1a4d646ef4127805a06ac5af80a9025a049c23d884b13ca1e923d4c5d5035a06ac2e181af1af234fc7688eb9005a517c25d846500aa515c64a827f1c3607e48d0850f09be3a7c5ac89db13ba02a401480471bb604a43df807d00f6090412b8181030a39143e18e86825345943d4812908f532566bc8d3f1da23ae4a2f945700aa12ec01685d5035a06ac2e181af271e386c0fc91a10a1e137c74f8b5918ae277401480470422376c64a812b026201ec426847aa71f515c02a84bb005a06bc126851b00fa4e3c77c87bf0c4e1f2c05c8db52696035c16b8e44a8af015425d802d035a06bc27e8e9f2342386c126827f00fa1f0440f851d251e36d2456c303115a3b828cec1fb268522b66ba87211d9a1c8469c85d50b8646742878e9b1cce13f44568c2aa6b71d642d553438cc60fd42e886bd0c9a1d7c3ac8708a4d301f490391eca4bf4d6c70851858e321d543844bfb9c7a38d470284fd04fe315a5f8c69124d1260e0848a428e430c0c3908ee09107095c74347c39daa37ea390cd391cce1f0c1fc918507de0b8439086930d22516c9a9824117f91c8692f8e670f86515c1fc918507de0b840d781ad07ce1c8415091a11d5607e400386630356170c2e893430462516c4c180290422011c2c093530482014c5918bf100fa2fec3de81310dea377c4418d8c9307516c4c1824126a7393471c85251b31497e0d781ad07ce0fe439082a12342001c33184b1268a222a3e1c3e707f21c84150918507de1f0c25892c7187b0b749a947c3a68e06bc0d683e707f21c8415091a11d56461473383ef26a60b74349823306d25194a3585d10b8615fc74d8693187a1f0c41987bf22ca3bb4a34935922d2497c74154658d2608cc0d685cb07de0fd42e8875f0ea24dd41cb85a7034a05da755c02d006635a261ec0f900fa01ec12b81871bee46cc74147219cce34e407c9185000e1c8469c8eab28de0fe41f78c3d28ca0b8261ed1851cce30f49a9946ca8df150ca31946ea8e30bac52e546f9cce515c1fc83ef05c251b653791af28b53aae3b08eaaa8cf31f45cc945d838e2cf2755d46f1a72399c755945d28cd3aaea37945d1d5551a65bc8dd69d57001ca3781af035a198c36d86470c9200a401587211a72399ca3484b11c2e03e47555469800e1c8436e8d390f3a519408485509d571334a34946d0f7e464c1068eab273a3612a37c0070efe1b72a36c07d28d7015475a5469a8ce359473e8e791c1a0154330938ea8cf093412b8e0ca8cb4d1c44583428e43198c2e185d10a16134c9d987210919518e2a19154a8bb0f9c1fa93a728aa011c1b0537187ce0fd434993a728aa08cc391804707820d828c2c0070d7a4614a2e9370a8c300c40168d58a8bb198c36c868d28971e4c377537186063b821adc04706b5461618191851dc122b612b88aca4d71a3437751859a7246142e8868d07ce0fe415080070cde07e435e83f50eb61c2432686ef0d1a001c1f383f9054219bc35e8e67035e1e4c36b86b50a86033ca2b890aa30b1a3400386bd07ce0fe4150866f035e06b48d085c307ea17443ac87510afe461410d836122d21bbc0d187410e8605fa8c2c68d03f2005493548b79a72222e74d84b71d690c0e00383f9035a0f9c0d78303111622dc8c291a10542020a8c2c4b1256a46149b0c4c31d35461669784b51a5522de69c8303098a3b32445c3030962399c44588b7097a35d44ce8ee9113e096c70b8db104fe4dc47248ade933b096c2ea85cb0b86174470a8ec10cae4dc433c9310916f222c7338d131a8e346c33c8657049e4c449b8488b860634e40d781ad234212c4733825b098612f4749888b113f0fe41f781af01ae46141b3488b9d4e0fe41f782e11b4a0ad45fe43039cce06b40d78d3904b622dc44591a11aea00b4077889f26c2267433e805500fa1f041cd881f113a0c0ca2592a10a4a3692a25d2891d4d0c0e0d7915501ae0ab41a185430a8e06ac17f8303289609dc05993a903aa2daa9b0c89f1a72399c4458d75035e06b48d081f904b611b401480471bae517477492a11d352676077802d035e06b48d0825b1d823a4c9508655112e22748b2839b08fe4e2403e85630302014c02891691c7237c46e881750322267244fc0071cce34e44458d7528c206bc0d691a11d3619540fc825b0d463ad42368697256a00a490d9361008e3bc47418dd70cf6064444f9388a8c334e47338d7501de00b412d805526d5020e33680829117399c69c888b1ae922de6ba85d50b8606bc0d688b72342143c3518ecd1d36139427e8cde916f399c69c888b9c2e096c9c588b700a6013c7748e41111636c2a2fc0fd01de35c2a2ec89d073606349c4545781c603bc6a7545382264552a25c1ab16be2f140e48cf2a893018445d5387849e4dc29b3c48500514d86003866f03f21af41fa85d11ca2138434b864d24361d74384532b809248e2041c50b010549c6040938901fa35c2922c055093945a60d681ab008e0542781c6bd2419249e0d58911122e071c4934e6f847a3822728c46b08da13826e7c38702fe458c2d34d7d8cda2e226a1c3890b5645c2631c63d0db5)) (q (ReplayFast.packedGroup 6 0x6bc0228b310052192442b86f328b522b613f885b8a3a365242bc9ab289a26023e2c1ad035e12cc1818045166200a432486f328b6265c13f8fb68f53189c1f383f904120a8405d807b1cce17542e18d750c561c843d4850f0f8a12e42598e9e8f8b3af407b81ab0f8a0d0c410c08d1442292c0598a408f8b06b40d787c500511ea60d681af008a00a43d487c586863af48aa87c18356024448c89390386255a3d4c4b91dc11c8600383e707f20824150807b0cc6288c94591df09ae1ad2315c3f907de30f2313c3e707f2082415080070baa170c23586390c8e2cd223dc27f1c210c0e28e8da4841f14746a74209817606bc0d691a10baa170c28781f900f6010c01481f11cce35d40d781ad03f2010c01491a11d3603dc0d584fd096623fc4a3896913ba02440e1892a83e311b403d83e703560fbc6b68e9309fa251c4b481b30386071c6e8892b1392066c22f412983f2010c01440bb9c7a35c403d8e67035a06ac2e185d1035e02ec1218237047e3b448268e8103f246840219359013600a474b8dd51dba161c2b581b3129102ee03d8007035a06ac1f781af017607e433780430052086c49d89590386071c48d9141130902ee6b8807b1cce0fe40d683e7035e0a84826827f289e06ac0208dd5015706cc59040a9838e0bf203dc3f907de06bc39088ad00f63ac40548ed901560b7406b85251b5902ae7338721060622b43d4869301520fe41f7823128a60b82054c72100f634cc7338303115a1ea40d681af015209041268e3d13ca4132054c0a9000e1af473383030e4222b43d4868d0de601ec6998eb100aa083c1fc83ef01760b6c0558e3c8177001c73383030e4222b43d483f907ce02ec59582a081771af4331928b0db218ac8ef40a98e4222b403d88ab1a6501ee094820f00f6399c1818721115a1ea40038531015207c427e8d6d0176049a0f8ce9300aa146c28e8ea71b4a1af434686f305ae07c471a40a980f604a410785311cce1c84a2f84f3060622b43d480070baa0fe40d683e70b960fbc2e185d1035e11ac8d082a12516049c23d8e151d82093413f80a90a3e20744108da90f96464c1cd80d7041201f493882dd000a07ec05a8029025601246e8447b8baa172c2e185d1035e015428d851d1c4636ec126827f01ae01f415687c4824f049c6b6420f835a06bca3091a11d5504a603d84f31cce0c0c39088ad0f52001c1fc81ad07ce06bc6898d2f09fa34ac8d082a12516083a03dc0071cce0c0c39088ad0f5217540d685c3035e01ec0948d1b2342143c23d868d0d7a07e469786f30a3a345c16b8d1f13d630ac9a1823f1a4d04a603d812888f7083c6974129915a34bc094820f8a36351a094c3e707f208041508d131cce09fc00383030e4222b43d48663035a06bc346928b23be11ac35a84851d4501ee39088ad115601ea054c1af15be0bfc92b8da880f7399c390945f060622b43d481ad035e01ec6b680a9048209346ae89e51ab1049e28d8d808153399c0d681af015235648d08eab0a36360405dc51d041e353a054c055000e198c1fc83e7040200c4150807d0f7e45949a68d690a36360435e86d90c56357428e868b2696353a03dc7210152399c03d824d07ce0fe410082a1035a06bc4be8be712fe2f949b391de80f7399c3908303115a1ea400385d507f20f9c2e585c30ba201ec1508e15005a198c28d8e230d7a4a2c36c91df0c5604a203dce670e420c0c45687a90baa06b42e181af2342143c03d81af035a468405d84dd183d02ee0d781ad234209043138e3880f71c840d781ad234202a40168e6728be0c0c45687a900aa049c42b885b22ca1f2c3e380b9017601f403d824104ae060428d87c308f6158c09691690f811f0e7538b591b491f063e18dc715ee3632093c0550baa1c842e181af035a468428780a9005a399ca2f8303115a1ea4093825700fa1f0440f85d50e42170c2878e67035e292c947810c96b32bdc71a41278ec2049a595c1af035a27968d0862693b7146c753462789ba4b1a093c055005a049c1208e3113ca1efc03d8627109e1f344ed4627830206bc0d691a11cf211f423d86270ac649148b4858b1b9605dc0c28dea93cb1f2c4edc0b91b422bdc28d8e8c824f06bc0d691a11cf207e40d5807d17ce2cac4c687bf00524594023821108f6372c0988c04815300b47338721000e0c0c45687a90cc617540d685c3035e09dc13f81270f7e1ef48b291e10152276c8d0850f251606bc0d691a128aa011c4f2851b1cfa3a4c6e8944716f23b124f2cea70f863a345bc94471e11276e2ea85cb0b86174470a8e0d00aa04a492d83891bca21fc714412980aa3bd44f240a9824e1efc733827f04ee00b43908007060622b43d4866304ae276c094851b0152388c35e928b0db2477c31589e59c0a1474345934b1b2918ae23583f50ba2461490640a98a3611948b28277005a17540d681ab0b8606bc8d0850f25163a9c23e862b0cba3c241ad80a91bbd04a68b2827f04ee17540d681ab0b8606bc70991a10a1e3a4c231847d0c561974762835b1ba202a659580a90251276e73382570e42517c45685d5035a170c0d780551c2646842879382824f399c13f82770e42517c18188ad0f52049c02a805300a238e47098df128aa496c0238e7d1ba2095c0c88080824f399c13f802d0e42517c18188ad0f5201f403d824104ae) (q (ReplayFast.packedGroup 6 0x399c1fc83e7015607e40fd82a11d7a25f423d80bb04fe36e40fd8d5d07de510c6a782b1130102ee0d589390c8607e46ac80b3015a262c475854323121ecc4c340ab80f602ec0218e1700f602ec1f383f900860a8409386270082399c055827f1aa502ae09383e707f201ec05d80430542399c0d580ab1ae9189e0d58b711642070c0e28acf01162902055c27f0155049e03d80bb0086037c733824f1c2d02ee05b807b1cce06b40d581af005218e44ca80bb0126049c17d87a9128a07144b24127812623a40d588e30c72071c3d488f88177037c73381af035a00a44ca82430c7211b459880b7015e01ec00383f907ce0fbc39081270a8e0244150821b01761a0c22f86268d070d4c34181b31ae91a0e3418dc68e43090c12c8b31012e0d0c3e1821b0ffa12d471a87211cf11ff671c87211cf91f0e127891b0f6712d470947a996620f9c1f79141260e086c1198ebc8e430efc11941278c8e18e42a186da81bf02dc77040bb835a06ac0d7804312aa00a205bc0af00f6399c00383f907ce0fbc33184d90d6a18f4346869316620b7402189a10542516c36c8bfd07f20fbc16e8c3f05ea1e7c63e40af80f6001c2ea85c3017607ec42b850f015e02dc06f81271da1037e03d80bb03f6215c05b8e97015e1a647338007035a06bc351823301be19bc021821b005211b475884b50e4209641e08e808e4311b426d8988877b158c09691691ba9037e05b8d711cce02ec0578af71b5a037c03d81fb10ae3a5c00386bd0baa170c28783f907ce06ac2e882a10e424134127945117ce01044108be508ea1b6c5f4866b0b0d02de03d80bb03f6215c1de80b70f5212e425f8e928f5302dc05d80af0dc601ec0fd8857043e1ea4749851d0f851ea60d781ad017607ec3d480291cce02bc57b8d7501ee17542e1807b10ae143c27e810f11fd1ea605b8e67077a001c05d85d50b8601ec0fd88570a1e02bc0938af71aea03dc1fc83e700860a843fe8c2310a61ecc9c38d950a3a384a05bce67077a001c05d85d50b8601ec0fd88570a1e02bc0938af71aea03dc1fc81ad07ce06bc23680290086010415087a90ffa308c42788530f9a1ecc9c38d95016e370a3fec043035611ec48d882117c91ea625f847b12362fb21dec007017617542e1807b03f6215c28780af024e3b820f8c51d1d71049e34c86bd0cc6512c36b40af83e217542e1807b017607ec42b850f1cce0fe40d683e7035606bc3d481271ae23b441de846d267e00a4156804305424134127938716422f9c3fc80af26d10ef60f881271da23b6403d80bb03f6215c74b8d711cce1ea41fc81ad07ce06ac0d78eb1096a14946d680cf068602340488b31005208cc31c87fd127624fc49b891104b20a840e68e8104360ef44a247fd835a06ac2e581b31baa05440a786e12226189a093c07b017607ec42b8007035a06bc3fe866f0086086c5988029046611b488988a3115a13f409348ad88da22b2451c5d50b86143c0d5894712d2071c4e447fd9cce01ec05d81f10f5217542e181fb10ae143c00383f907ce0a843fe89190d3e4cfc1568d7501ee249c451808d2311249e74f8e111236497c7249386923317542e1850f1231246e74f824f1c21246609388ad09fa228c0468c57096612fc75c48ad93b63a4a3fec1ad035e00a431c86470db51ea613b87fd0f521c823fec04328a91ea60fd885708f61ea425f87c19af209fc70d47a983f6215c23d85cb0ba21f043d4869f1aea09fc70d8e230cf2482c12c8e0d22c6350a3e0c497024e09fc28d8e228e4335c413f904c88f711ec6b446ad8d264aea315c0910d69083e1e381730e920e5a0f8c3f907de02ec349807b04620b8411985c303f606b42e581af019e07c404680910052189410782098412189e31381d9124d189e1048965060707244e7420f87ce0fbc5784209835624dc4a781d5128907c605d86932576001a05dc3030c560c0c8aa8303041e0f9c1fc8209054201ec73386271d7a02ec0f887a9115907c6265938481770c0c733807b017608241f383f90542083c3138ebd0baa170c28781f1035a06bc39087a90d5a4e143e080288f5317542e585c30ba235b413f8e148e4306aca2880410d5a37440558d6c8c4f1c84181c3e707f2082415080bb00f6399c00383ef05b6189c181945b25ae3af43d4827f0f8a4e1c3fe9195115a308ca2c48ad808a51423e2cdb5056239123d4ce0505623652181ce670c4e0fbc1fc82db041e0f9c10482a100f606ac1818643132e250413f80b31c2626b495e91de860702ec733862701ee0fbc1fc82db041e0f9c10482a100f617540d685c3035e215c28787a903e212c401483031d7a2f7413f8e11097e386a181c5d50b96170c2e88303231a1f1242bc1ad035e11ac02280288f5302ec733862701ee0fbc1fc82db041e0f9c10482a100f617540d681ab0b96170c2e881af0a1e07c401487a91d7a215c26887c58f8a38e242bcebd0baa172c2e185d1231a2fec3e2c2371c291ea64108bf68c4f0fbc1fc82db041e082405d807b1cce35b46ae8d4f1ab208dc07582b108da06b40d78303130200a2181c5d50b8601142878a43011a2fdc2988bf8841f02ec3d4820f07de0fe43d482db0baa189c1f38209054202ec03d8e670b861f1442b850f060613f4456885b04fe315c04688a2915b22b44cf485787de0fe416d87c5035a) (ReplayFast.packedGroup 6 0xa411983c30e42216e42d896503ba24da42dc1c503a225120f8c693078e08ca094c0af0332172c2e8885b02524d6c96841298412216c236812903e125a64a581c512d924fe3a985aa90b7082442d9155124f0404003485b8ec20824057885b011e07c4520800690b702bc0cc85cb0ba216a410481ad035e0d0c09380b72342285c7da4209815e02241a180af03320224031806700d20824006819b0b8617444c2812710b64fdc04d85828413172c2e885a907de0fd43fe8759073a08249a98eb50b9617542e185d111123c346dd83750b2a06fc5d448898a4a36c2104cd91111237c2057c0af041224fc031806700d201946f38de91b2237c41218926927f001c104c4d11c2e0824057806300ce01a40328d911bce37c411e89279bf61ff4444c5251bfd082605782091112249c49f8387142d24fe2e585d11bf608f44958de6924f06b42e585d102ea37ec11e8de707124a142d84889835a05dc6fd823d1bce4b6c6ff916f1be2249c11682c91111249e0fd88571bda4b6c6ff8df1096a0d0c49382ab1111249e6f88dff035e2cc4115808d019a22262928d90841306b43ac820902ee37da268c043148108262e585d10412251c2d342098b96174426885a6815f02bc10486350c7a00340038041035624fc083888908ba4714493493f801a0114525893f06861ad48c48126841302bc104800d000e25a4525810725fd292e2e585c30c4925a60068007008201142ea85c3127e02641a181070202143c4448a6912d2292c6ea4a698cc61b6a525c183035635c45958dac92d325a40df8ac90a762b124a3c663268924fe020808d128d0826057800d000e082422e893e928f22243af493f808206ac8e28889124f476450848898306375a3afc1ab03ae485a104c0af001a001c0208043008a17542e18107011a0c34184850f041218cc36b892702b60fbc1fa875f0ea61c8c44483d0924f056c1f383ef07ea0d941e887570ec222261ce869f0c4d08260578043001a08c495d81f1959e3902057ca4b015e07c422e81af035a170c10480290b962222104c5cb0b86189410440df835a06bc06f48898c4a251a1dec1ad035e191c324802883e307c42e580af1112292c0348067077a056c1fc83ef0b86174442d87fd05ca16a43128e41124e35c46d68ed901ba24fa493c3f907de019c17280690356075c534851d124d29a66d48ec1127f0ae4535485b90b624fc536851d14d238e2536cdb5047a366242dc5cb0baa170c2e8904d10b638520f8c06900ce02bc44483bd149617542e585c30ba2021c3b081f1209a385470d898189720d0a0f8c93f068626040f8823d097238e250bcee1047a390249fce3d047a3b42057c3bd149624fc52580ae927f056c2e585d100c6019c0348a170ffa1d642d88fb514da08dc71e893f1b3129b6731893f1b39285e75e8e6b1cde38b21deca4b07f20fbc337809b0436290410c835300f6001c031806705b60ef450b891b14da4e6459a81831b9129b6901800694d74e64518815f14d9246e48d8d9c944b1a543794a178b86174426b899b8b064fda1dec00700c601a41f783f900ce0b6c03d8353013606ac2e185d10b0e266c59087fd15e2516c0438a2514d6285c4bf83bc9643266c003806307de0fe403382db00f6246c590808727322cd68eb81830486371a590c00700c648124cdc00700c601a44cd4af187f20f9c9de8098949702dc5788107000e021c0338069149619bc10d83531641292e3b08ebd068639ac7168a4b096a29a2590caf1020e001c033810316412cae0d98c5e96430fbc1fc82db035639046eb8e671b6235d415881b303062a9a578c099012613640338e41159e290477082431ccd2b3e70b823d1dc129a675c823d1c25292e708823d1d3d290614d8818947304148aa4a238ce64d924f2c2ad0dea0892317c62f0f791a26344910a84470904158818b06da4e4c903822286230b9418849dd835a06bc0fd807500511fde3fb8b1493b70b4406949a185922682094c1ad035e04a24e7c071070e08b23e9d36504361e961a985828c5f07cc3e986f5044a088c063862f02c61e924e4c2b114d126b600680d69357194412486a8934306bc48cc06d01ad1a0e0d589190d05267e51c81c31451265e2f584150ef5262e73982411c99261e73584bd1cbd261605b8069024d26066da84b91b5125fe49f892692d336d425f8da492af06b40d78343011a024401489478356243e4a38943121e079c4a54947928e252649181c312c1251e0ec8b48928301d499f493f8a3e1474760482380ea208a495c3890b55249e2ea85cb0b8617446d68dbb0a3636a248dcdb50486366248cc919143e0754514491983c2071c51c468383561a0a47cc8f91c5a096c72248f98482092473548ad945a17541fc85cb07de170c2e882e1148603146ce8dad1b76516c28d80751b51228e9c38e4905fd208612b8e308ffb006c00e868d26851f0e15991f723d904ce1c9823f06da2fca005c00b02651ece34b92608f530a0c17f40ab8d7a1a641f783f50cc64674906873f072d01ee003807b1ac203b406e8d2300c6367203dc0f901e6039c68980631a9d001e003807b015e02dc05547218356238c47481c711f11a0e9f88a868c4f0d0c093ce9b1dc212d475a40df8c7218ec01440bb9c4614946ca40b78cda011426a8b888157037c05b80af00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x17443bf87088cbf131475884b109860c44749462f89e6189e32a847c8107483c4c3847b1d7235b426284c31d623a4c041899c88f712f477043e7809e01ec03b8109149d082603d800700ee013c0378209021a293a104c00700ea08241f7806f07f20b6c026800d009e3b943d9862707ce39147028e2d1aba11ec71a4627898e35f21f3c007009a0f9c7398ef91c463604753847b89864e2a1f3d461241e001c026807b0c4e20241cd807d07ce0ae45ee862f08f6130c3e0462f9cd6130c72d46278d0a47b411282b91b3912be263831087cf36d42618da4825336b46fa8d711c7a04a4016809f056218ba094c081254e04a2104c00700de01ec03b804f071239ac1f3810d041222b21f3cd61000e01bc6ce80751c5a01340278ee507ce197c1048e7287cf12c426183111cb50e2600383ef00de0fe403a82db00f601dc027820928b6260a188c50b232d08261f7800700de0fe403a82db0f663b92057ce3d056236b2027cee5009e02bc34188f9000e01d40578683062219bc003800d0412086c1aa88f900da00741f3825b1b6a3ae433783f50ba214941c48ef887cf02bc34188f90622001c036866f001a082410d8355003a0fd42e88e5f1b3a149473983898d7a1a64906921b0e110c461888e6b04aa3822188c25b049a386a104c20904ba096c72b4209910639aa057c663041207e4003801d07121a3c93680af1a720f9c1888e7304ae3a32188c0af1a720f9c003831100ea189c0368525095d189e72f82571cf912be6d082571b390f9e3ac8389871202bc69c800700e201cc03583110ffa262c1f385251cbe090471c43e79b3a09046cc4389871202bc69c86930ec20c421c4c7610cc60824003800d043600740578d3903f20fe41f783f50ba20e5c188806d045e0b8435e864d0e3a1c22188c311104238b2188c241048a395a104c6831c2e093473340ab9dea38b4704823b1a45013e772804f0d0602ac1048e410476385a104c2090dc602ac520804706221d841c443118cc60a6c10b83110c7a1c8c36c43118cc60a6c10b8a41001a0ef41fc83ef25761c8c36e91df0a86518c1884209815602bc77482090ec2037a104c68d0d7a198c1f383f503f2290414d8047002a085c36c93430e3e0d82055c2091dd21a4c8e582cb003a01c4055822e84131ab44d084af14820ef4006820923be13346d885251d6912be34989a10d06189c3ac875f00ea12bc942475f8baa172c2e185d10f61189e35689a10baa172c2e185d10c4e36543af8d95099a147c82646278b961a4c35689a10d061744128862708da01d494284cd22e227742d581731daa368428f8e808c4f1a0c4d082510ec2189a3d8c62704a236543afc5251c29189e6d085251cf90ef60258a40871302bc1f383f501be0d8414d93a6809f3b94057804f1a723b841248e40809f3b941de866f05360e24a238a410096011c01580af0c4e268469c8df7009e36c2390c8b50e2d013e0278ee11d3635d46eb8eed26c2036c0c2926728d10ef605783bd1a711a0e0578d38877b0ef47704627835a172c2e8807122fa373a1dec2551c2d0e260578d391dc20974741420985364dc436e40df81be346c68f82391a4d033606b810a8177033405d8d3e83e31ec494a4129830e355a06fc0df04a2091470240df9c6208ec70640cd819a391411d8e1a819b092412a8e048177347c11e8d1a815f02bc1a180bb0d5a07ec033885722fe049a05dce41025208241738239071102be104812909a202bc72082391c2d02be10485cb0b8602bc23684cf13ba1894020808d011e1d7c0c78dd6815f04a496d80670962082426880af0e42037c06680ba81bf172c2e181070c4d02ee2e585c30d0602ec26c8624815f02bc09484d104124b6c03381fb03e2037c06680bb09b21e8442d40cd835e0b2406640bb8176094c6da8eb90a4a3be205dc5d50b96170c2e880bb1c29037e0d580df011e1e840eb40df815e019c06f8b31077a08c48de922690b706b40d7885b00520104047875f031e25fc6ea485b835623a447181c912091c8603381fb035a06ac0d791c510b6023c0144209815e3a0a0f8c06707ce509c0468b31046104a605783f907de1c84003806300ce0b6c094808503e237ac72b8da11c62039c0df82b1146107c60038129010a02bc1fa83ef0e42019c1c9806307ce117c1048971037e01ec51a83a7146504a6003806900ce018c0578957128a246c09481f10a4a39341238ef882533a1c0948e56928b001c034806312ae02bc4a28da11cfa149474649458b961c8400380690ba2251426c92bb0d1e16c41a1806300ce253c4b8cd99047e36724abc6bd128a0fbc05783e708be06ac8e2800700c60fe403382db00d21c842e585d10de6289406a86330d1a16c44ab8343010e1a0c2a087950dad255e003806700c6246c4a280b700d202bc4a78e871cfa12d473c494f800e01a4033872103e2082424c81bf03122b1a4a2c00700c648141f780af07ce117c2e58007035647142e180870c4a1a0a313c6250356255c31383038606071c0ea894e86070c0c4a2485b8356216a390c065000d189e0d58965126e07844b843899cce134470b42099bce08fc11c8de909a237920f8ce39047e397a094c259048638c2057c5cb0ba202bc0cc8209025207ec1c488570b5607c439091350c4d1c860fd81ad035606bc048808f1662) (ReplayFast.packedGroup 6 0x156e2ad873d0e3a0c825fcc31d07252fa614b83fe97cf230446787be97532e2469482591a812e266928e5904ba39b25bcc06502e92d6634e806d04612d261a483fe81a3018c0684b3580ca05ea1bec82d06f92cc603393029657019c11946ab89621aaa591d11528512c862f384ff0ef52bc63d392d895b350bc8b6822d00e216b2568c729159f05241b14ac98d2a1d324a7c41f129e0d72376c6ed23712b1e346864c958b18449e94aada50a16b253dc171094216b2536c5bb27f929ae20f82130e4e0d7a534c0630129296e0d29329034129362ab923a949706b418f912c907f506c41f8504840308041ae4a4980e208c251cc8990d5114162f386c90a0928de20f83f306920a82519c3f307ca0d7a512c1370051285e271850b09c10c86190870883e307c44414a1586be0d844f2c047043127764ff89fb0c9921d63a0887493930c7c01449ab8e4e1d8a4d0c27105c926764a783649317019c116498784220a924c2c34707fd260e1a982a492ff1bb43264505816214d4282428d8d920a32137c26f26a10536210814c92e305242c249578c9a25141158394929f0fcc154470d8e1a223a4a2c73f0e8e1932146c0b10519249e408828c923710848864905a24e501244fc4d9259d1f2633f89aa87f30fe444f4279881609e2330c6610f9123ee301913091d319e497d43ef83960fba471c65318b922fe2ab880c8e5714cc39543d38c220f4a45ac1e9288101e60178078915b014c9af476b80b24bb235dc76b0d7509a60fa82688f8318543e047bf88721efa455c03f2699222e030939091131794a034883807a2de2440c065273521fe209941c829b17e40a6485b84864a4a02fc05f10fd06ee20d81ba8afb19c42be485780964c62410c4d725d51ff603a91348f8b012c91647c1887e1e1a3dfc60d27851ece39485828ebf35dc6ba85d68017027c01a800a8ea716ec2e2873b8e524fb21bfc5fd03790df61bf83d506f9145e02985168e4719bc14f82188afb01242be471980ca04640ca817a899b019c34e937688f711ec266825b04923ee2266cfc104823ef223dcf1d1e3e090c79143f980de28e21fac6970ddd0fbe0e181cf14510f9e00691888713142c36e4129a3f20892057c06b01ad020e0df8b7280f7020c69c807b015e018c49340af80f6013c77283f903560fbc057800700d2019c04282db071211cc09387530252516c5688b2303862dca1c4cee5000e01a475a8db11d3602dc28e8ecc815f01ec027800707f2172c1f785d100d2021c0338065010a0b6c2d48bf715b20e2203dc007015e013c2e585d100d2019c044806300ca16a403d83ef07f20b6c5218a15145a29340af838987ce37a2057ce67009e001c03d83ef00ce0fe403182db14860e240348ee50f8a02bc52443e79bce0ac46c840af824e02dc05784b91d690e26003804f1dca1d4c1c4812980d204a21c4c00700c60fbc03383f905b6516c1c440af815e398a1c4c07b1485088e01f8661162904a672f8e7300c6296a041cee507ce04a4111808311161c8c45542238712399a094ce6707ce3b9404183f907de04a4111846d13ba13349a382db0f66516c63f42238ebe3ad2094c223009e0f9c733875f000e01ec094873b009a006c00e8ee50106198c6b6802d00fa1ef437a83f500da38e48f68ec10d7a1a3423d43f58e3225fa111c04f07ce399c3af800700f604a439d804d003a3b94041866300ee0fe41f7869113ba01cc037934105b60434755807d0f7e215c1fa8d5d1aae353c1118d6487eb0fd41f783930f8238d46f38d9908c613f404f88fb146e4dfc53d47c190421f046f687fd1b21215e003801b003a01ec0278ee5268622b2410ce791b421ff627e89c88f830fbc1fa839f06da088c1c98da509fa29ea094c04d003a3ac44ee807300de04a239dc0070036007403d8e6707ce3b94041866300ee0fe41f787fd0f821a444ee806f05b60434533945b0d7a1bc439d864c8f83001c026807b0ebe399c041804f1dca35b43a9802d00fa1ef437a87c08ffb477c003804d00f61d7c73383e70106013c77284c91ada00b403e87bd0dea1c643e0c04d1d8247b471c806d12fd1d7e3af802d1ae911ee36b847b0c991ec600e92128ebf3b9404183e70ebe1c66003801b0cc61a3400e86bd0c9a0fd42e887b10e121c7438c821b241e1b623d8c01b0cc61a3400e926c8ebf013c733875f11123ba23afc05500f601f43de86f5000e01b477491ed1c811d4e00d801d0cc61af4346864d0dde1cee1fa85d10e751c8e2698d7c8d0707840ea8aa08cbf0724556447ba4361a0a1f3c00d000d0826330933a8107001c1f3806d1c82013c00383e700da11ec77282090106197c035804d00f619fc3af802d1ac235b46ab87231b02512445f86531aca1d4c6c2475f800e013403d804f00fa1ef437a85171dd20acc733465f800e013403d8e6b1af2391477c802d24d111ee1048ee50ebe020e041847b0cbe3ae23afc3e71dca1af4003806b00da0824026807b009e1d7c3d88d6d1c7237c4016807d0f7a1bd428b9241055a289476447b1809e01ec003804d04120f9c036806b1dca1af43af87b10e461a5490d47b1809e00b403e87bd0dea47846fb8ee50d7a21fc7208517055a2894778475f9d7235e47228dfb005a1a2c440807d1dfe1ef44f28a248e4735e46ab8d5d1b1212f4440468387ea)) (q (ReplayFast.packedGroup 6 0x24dc0ed8916922307240e789109d9b1d242d34e6f8e52121c73785829d933d9425f8f6c9cbf397c7dd8fd305663efa72fce411cbe4192735c4130ef1244e0f389129cb7075472d4cd182e649f2181c61d06052d965b28e6a95a30f345684965826e3342181c30312ca078449b4bfb97f641b41208f5897f7095c5fd4ec59e9a4184122908e97a3181c304860317a13b0633884949d7b01c49144eb9889a0ffa75ac69f0c993a9e75390a29d6345f42d34eab84aa08ec840427584ea1b12071c0e31d4e03f4790471f8e3e123a753c0e31f9d3a4e7468f651d263db2509ca131eda090c7a14e9f87d60f841af4ba980a623420a8c11d02a11e060fc8e9e8bff17fc3c04985988626147368d25049238ba5c4cba917110fbe30e83ee9d4715640bf4c3b898643625d4cba904ae096c7444c05980a30ea746ce8d21b612dc8734e9f83fa0a8a74bce8d1eca3a4e25a8f669d1b12f426190d09d0f424c7a88251206539ce33786de9c2b1b1c03d4cd18aba39ca50fd197091a1eac33883629427090412d90829423177c2ed8cd0933b4034865837520e51c7e025899c87df075c1f7861d03ae284c0ed8a1e87df0fbc0e48a108847108c38f878081f7385407d80f501fe3c52741d03320ca08ec7a84c05980a3a0c12182591e793a0e6028f45047e3d82740c3cd034939f673e8f43046e3cca73ec24d0482409a73cc66f272939ce18f932e96c3177c2f085dd16c139be09e80289cd725840e4894296cb07540f089349627177c2f085db16c92b0687290f7097a3da23c8c4490f211a0e1778c428cbf1a0c32f86831582076c589468383ce1a0a32fc1cf0cbd395e336848c944b0104512809696e32dc472b4bf982d62fe259dc407080a102459d4e6780d2344e021809499df010c5344985869e2612513ca271cc633bc11e82551a25398e513825d048e344a677cf3104924092513ca2719de08e41288d1299df41d411d8f60944f40fc81482451e69286650c8a27047a09547a14a279e6609248134a19a09e3db411d9082916b187445a8159144e076c50c499d883e01244ce4c3b9876417c833825d1e7530ee61d8f53048e3d2a61dc249048a425252cc31f026e048a521ca4314b1272621081ab227a27241ff4bf580d20442071c0e301d63da252ccbf514b233bc5f14bf598762fd417b8a649c830ad41589086948739045214e5f857242b2518ca311cbe0bcc17d8b72946328c451a82ef1459397e5c982f116ed396e0e789229caf2ddc5c982e9170d39367ca828520653926121888a86f310b41bc4e45a12641cc15990c699df0ba41768a469707177c2ee85db19dd2dc65c18b7305d62dc25c1c2ef05ea2e0a52ad0931ea206447f34185a00e3d440c28fe6948751c452a82f51485390617c82f305f62f7271ec6c908264eda52cc2f105d2296271cc5f9221d38d600c800d02ad38c630781670381364638d8d909c5b0a9c02391d49c5345d40d24e2398660ec45834ae19716070c5704e1fa28a1dea322c66b0c8a1b5a70dc16f04520e6245fd3ad036d0e361c6918a8f8b17e445f450d8bf206f211ac071046908763e2821d0cde143270bc13f036d385607d8f1701e63d3a709c00f001a033a382c04301250ca638283288a571844061852a833b08b44c58071033938460d381a916393836335872e9c1317f409f81b89c0b38140ee81d1163938165a881c5176d211e42387be9bff10241d088891bf744ac8f14df78e524f626d8c1671b6137d60b88063034537c621293089bdb08f47b5472788721c9a6f5c825067937a66f48c328b0f4df467587c5275a161a6f4c20318d90d0620183409bcf10243bd4de58aba048c1fb85d69bbf1a6c8f44ddb84c6102c3d6452b8dd214aa6ebcd071af335e46364dd58636059c1bb4d2b8cde1b5a15dc3db063234ac15d47078e0e1574194433f86360cfa6e8c4472295157e2af870886f710e4393873902c20dea6e7c5810b061c942484dcb8c8619243774c5d8e26179409793d08e4f183439346cb98ba1b2a295c4e90a6a14aa6e4cd090dd232126e3c6330de1370e19183969b7311946dc4dbb8d2219326dcc0612596222a6dac21f017a0b6a6d8c4390e720dec3df4dad8cde0b026d4c66904350f5e16192c48583010c10d42bd85820f5c15e4da58e9205cc94189410b59368633482a49b3b17ac09894149b33012c9914d95802200640494d918e4a19326c6c4cf0b5136262e3850e9b0b011c8e74d81880a0a224bfc6eb12fd35f600681508bef17dc3c045878bea14542e685869ab33564021835c9343190434a89a1005135e63648cf29aeb127c2714d7184e24b326b6c48122e535a633586d89acb126485c4d6183fa07ec16e4d5da12e40bc1428f8e8fd31fa41bb4d5986ba348c10c4d578cde1b62393c7390f151c7618e87270e3a255a6a9c7732401353e31e86d89a8f0b8416d8d438d3208ca69fc5f5233d34be2ae85d69a57087c1c94d27a83648cc1454d2386ba19cc1b0428b81621b241454d1f9f860a147d94d1b80820542143c263050d21fe209887f24660a3268bc25320cd344e79e8f2d04a63d1264acbf926060e5a62fc5cf0b821602621cc43206a4f8c7a94c439886092412a902298bb229c44c4c5782de50425f4c41f068e2fa2621cf2f047a3cea61ec41f1885301612b825b048241d25fdc23f1e7d) (ReplayFast.packedGroup 6 0x84c6d58e3b1be61e9475d8669056a193416d8e610d1e0ac41ce8ecb06ea298c0608b908f4b045403284af1be6019c71d80631b5602141f883f70f4a0e7c123836d072629140608b74842704540c0832b00ca019c10987a51c8637e41b68247105d1e9625784b10b82173c8148e8526c6026c3d2421384263b8c15ac115010a019c03184b107f60fc4334929705ca153c3d083148427045404283f100c617240328067095e0fec2e782db042628c4347868d0b620f3415a8e750a4a367a15ac3f107ee0e7415a8e010a4a364a15ac2b51b36368c6078dbe856b36e47198e551c9e16541b882b518ed36e62928e8f1e1e303e11f8595181d28c61f883fb05b636dc7368e471bfa0ac409983c9037e28c2099cdfd1c8e0fc41fb81331d11084e1f883fb022a018c03382db010a00743b9877103f2193433482131cda45045214115895e12c408a846b0c72190481486b51dc5348e75084b31da504562588043012a0fec2e981151dae067608180a6822b010c2588097012a12bc3b983fb0ba61dc41f485c907e217041fb85cf03f200a408a90871dae040c76f8a25024606640b58d591a46351c153864d033a02dc8148eb71dc639a43af8e9d1b663a14721868d1c8200e404f823f03e636e276bc4b10086025c25785c10b9e3b5c6cc873b26c53ef675b8ee309723ef2843c4af0962174c2e084d1020e418628991971daf3a7475b84b31d9d12be25885d30b8246142578d3d1cce22a476b84d1020e144c8cb8b1c9daf12c42578d3d008601a404b8e6708da0fec2e981f91dae040c05380291dbe25949694edf87f60fa410a821b0cde0a9a76bc4b1230a12bc69e88a9163a12c48c284af1a7a22a424b83f103f2215c33a8e7b1d6a1a5c8a58e6920c2390c76b82b317f93b5e1218e689153010c03480971cce36ec1fd83f103f23a8433a8d991cf616bc8cb91271d6a1a5c0a48e471df637746bd88a91cda0b7415981b3167922a608386ca8e4336ec0fc86751d6a391c42b8e6d048244b2365c5d30b820ef428944afa2e6461425884c51dbe12bc12e82490d96493c71b46cb88da125c3b985d307fa17242e081f90096215c33a8d991cf6465c9b182771d6a377c195869709e6158c8438e331caa393c51192751ca622a437e8720895f125c0fc8e9d10ae19d473d919704ee3ad433b869709e61b2c7758e7b0cee1a9c029919709e6215c13b8897112a229437a9275092e12bc76b83bd1cc912be2578ee68d97421c72786b70d961f628cacea51aae397276fd185092e12c474e8d9926c61ca476f5185a2e6130c8c284b1097e465469e4bf39a9234841fd83f105ba34941218bf2a32b07e43b8877308da193434b8eb50086399c10c827701b23b3c7758103020e36cc7348e43048601643e15185a2e6130c258933300d234f28bfc0dd263945ce7718dbb83f219a46dd4bf385662fca182c305113101fe028818b00fd45be34f807522d313948c440e9806603a275ac7730ee211b475a51578ee61db436b84f31a2a00e43135155896a220a783c6a726f63b7a732ce6510b647b476d8eb3270a36ba76fc6510ca63c1c76f84af1d8d1be63b9876f0df144d632a87710eda0d54339872f0ac611fc8ab9380a2631aa49468f52a25b35ec73d86971df609dc0298e6d01de1f0a6ddc7730ee211b46dd48c58326231288ac7730ba60ff42e485c11d5e3a542368dde900300b425e9381118a22740c0839b10024a9c0358db2832306446ec510b8ca223126aac02d005e355263fc2b318fd423e280847ca10f38fc71b8e3b095e392a6abc7730eda355a836c77320cf1dbc1fa50619d6e3a7477586971cf5355e14d8d5680ff130c03f4bb79dc612f469e4ab386ea16545594b519a7a3adc25b8e9c963b3a7425f8ece95670acc63b465f8cbe2acc58e81cd03862d4258ecbb703b22c7281fc7450b4d40d681a84b9097e3a5281aceb3096a3a62814ceb7096a3a7240dc2ff1036207c37a889911161a9c3298e528df31a5c37c4e7b8ee61dc40fc846b0cea193245cc7730ede22e473d92a107ea3a3a45cc46d0ee61dc40fc88b90c9a19dc34b9289235a3aa27e1cf0525423a9245cc66f0ce622e433f92591ca522e645c92771e0d3f0633e867f1c753ef677380b71d9d1dae9b1854126dd1bde34582370ed61bdc1114fbb9f4212d47ce4fb985023e1a689c0671a253ede8e085d69f672a6c3648a928693106c0db411b8692046a094c67f02513e3e2c285571ed615fc2dd8aae9ed7019402092809eb303642a5482f905e497208bc4eb0a25002e08b800a9ea7014c120807c9e9f1a2c90846fb8a0200e437d92909e9b12647b34f45838e2f3a6f4cde9193d3cfe5b68f35838e2f5a791c1d517ad3c7e2808f989e3b07245b64f178836143278ac5cd0b7e15fa786cc670d9233b2784c1d303be2c7a77fc617155d3be610190509c47388c64f4ef59dea3cdc7b182391e8d3bd677a8251048a40aa77ad041047641da778c25704a240da6bec0191af93bb62f691189dd3511436b877325393b861d084529dbb1a442534ed991121c4ca09406d80da46ba768c43f038138c6117822d0c664de2406c5f910190fe69c283f8958b10dc718455f887a2b12193c3270abd200603088009d0718549d547ef887e1fba73ec42527b9303e0ad8c0e926f093c11b9080922f39f474149119222))) (q (q (ReplayFast.packedGroup 6 0x3c2a38cc65501064a7c73a46e58c4e13cc4cf462d912e459432a8083184a133c773866f133e455c279803308f912be3b9876d1ce507c632a888303e2459431692f680bf28a43b9876f095e49ac4c4898d09fa35ec02f84af1312263427e87190dc9017e4c4898d09f613f402f87a50dbe35fa4c6c05f0f4a125c041898c950f1dcc1fd83f10ede1bbc06a869905b51c6638c8af71ac6090c6af44af8a36017c4c487a501061dcc3b881f9133e3c1427d8a871df619a44f584af19bd2a1e4c4851b00be1e944cf8f0509f6125c04186a3131b136c66f498980be1e943b9876d131a3a84334898900be3a64559898d1d4219a402f8e990f4a1dcc3b881f90d1a19346b584ff13d51b7e3b9876d0cde0a6c36f498d80be3a6438c851b0a3a3aa46d38af71c6e09241218d2d1cba04044ed49898dae3a9238cc083184a1c644c6805f010607e43348a871d321dcc3b889890c9a1a34559c51b1d512a1e33487730ee207e4531c995095d263602f87a501061dcc3b881f914c62a1c3348a2909f6263460f4a8780be125c04184db1849298e02f87a5133e3b9a4c6c98d095d28c61f485c106a6066c0de81529453017c7674a0d8072423a4cfc7730eda34aa4c7c51b1e09237628d8d828e33017c24b84da8dcb14746a8459b8dd230e2155c67326ea0d5462f872e844f351412d8e7080ff019c98b83870206041c6a3898a80bf020c2e085cf00be267c2cd870b11ba3a747428ef30afe01fc12e824704b234f47218e690d3a4b6c1558eeb0a4a36ca03fce851de6343c329867d0eca1db493b8897112a22748b286f523c20e6c8aa807f1bb234f41138e430d3a30dc329867d08ca1dcc3b786ef1dd630e4372870d931e1c34617422780c221541138f4f1bf20da42c587188b37017c506407f8cfa00cc931807f248a11f42aa860b09d2178c2cd4a0d9de61d3c777482f8ba617242e085cf1aae20ba4cfc05f0eae3bca45acc2718421c4c60148af81061a92417c8b51dcd1d66290883a8d0f0e5412291dc80bf1d6402f8ee28a2f391c39883f107ee3a241ca824506de304a02fc82f1dd61a1c04187730ede035437782ad0d32017c44a85171c6e195435245178d0e020c45785170d4922866a28d571a49145e32a86512329017e02f86551d39017e04191e100be1bd472180611c92228428b8d3d008637e47348e85020e4c5a474c04726ad20be46e87310dc61d6424b882f0d421a1c04185c90b9e3a742d3865511d21a9444b889522ca478402f8df900e20e1c8d18dd911061d7477748e991ba3a7432a882f0c661a1c04187730ba617242e0876d0b9e3a144748d570dae1d7c73484f3007209648ac48e98e621d643b1808311ba3b9c474889722ca3a7432a93751bb200f423e85011aed23763ac8ee29127041c04c482f8d0e1cc43ac849708ca020c2e485cf1dc63a742d38655105e19bc3398ee71dde1adc37e86a5112e225444791e103e6017c7218763236637e2417c65501061dcc2e987710b9217043b6876f0b9e07e4326882f1dce1b5c3af84f30072214423e482f8d6e237450689f90e662bc23acc893105e267c3ac86690ee61dc40fc86b10c9a39a42e484970b9e1cc42d389f90b2a37e44ca824104ae390c92d8e848eb3267c449882f0cd21dcc3b881f90d62193477987591d0a39a412b899494370914932499f8f66355c44986690ee61dc40fc86b10c9a174c2e485c10b9e27ac7738e9d116b14043af489381060d0a417c0831a7a13641a145b185ba31fa08ac3fb07d20452257c6b10c990dee3b9876d0dad020e1bd84af1cf61a3c3498d99065612c49b180830b624d647798d3d1d0a390c0c98892895f020c2578b508f67174c2e08d570a291e962e985c10a1d16c62e085cf0f650dee1bd8083095e2edc75d437b895e020c69e8213897a3ada0ebc1d707de267c50d415982b222d450d8a8703b228a2099d1f31a6a12f47594083895e010c0998da91b32020c8148eba822b041c1534083826636640218da9022a018c032806704260dec75080831bdd0dee25a8ee2842712bc0998d99008636a4109821b0cde045403180650ba61704083851506f612d477b8db71bfa35ec280917e86f740a475043738d96465a109d0351a4504ce257821309a204cc25885d30b824182109c4af022a04cc1f883fb00c6019c16d876f01aa084c7598dab0a3e3b0a109c3f107f60b6c3b780d5042636bc15ac51b1b79084e3b780d50a4a147476d4133822a018c0328067095e12c41fd83e90426026408382b5026612d46fc808310ae02dc153408387e20fec16d8e371b4e39741588243010504ce257811500c6019c032821309620264083801d1bf20ad43b9877103f204cc7238d9b0cd2193434685251c9d04ce15a83f107f60b6c3b987710b920fdc2e781f9026636dc6cf86690c9a1a3c346839d0b6236fc5598dbc82671dcc3b881f9037e04cc15882b91cda39d43348ac682670ad41f883fb05b62afc0998e6d03120dca099cb730b820fa40de8b11047e0dcc6bd813303660d4c6ee43738ede0fc42e48b9b0ee61dc41fb85cf03f219a4326868f073a16c45c88b970a4a0dcc1bd42b58b820fa40de83f107f60b6c6d58e3b1be635bc73082b1037e2c4455f8b73036606241218dd31cfe4d6475d421387e20454031806500ce0074257877307f61dc41fb81f9010a) (ReplayFast.packedGroup 6 0x238c329881b112e225415788b3111e478438a87171e9e17942b385930a321aec43c4129800a215c36383fb07d204a415341f18a3a0ad2094c1f10a5e001473d83730252135c6dd868d1a62075e28d8d488253001429786cb26de0dcc6cc846b07f6174c2e085cf03f204a40eb84e30202021c0538e6e83af14bc2e485c10c4a00146cc852f0d964dbc0a683e907ee03a46fb81d685a346ac6cc4129800a14bc365936f1b3219d423587730ba60ff42e485c103f2377c09442b99af6357c6c58ba91acd07c603b86c70a5e001442b82771cf607c4168872106f6138c15c437b8d1a1a4c775847906f6146c730437b80a603f41bd44798a3638ea1bdc2410f850b46002852f0d964dbc074837303e239ec33a846b03f21ac403b87730ba60ff42e485c109c63ad46ef85171e0107c6363852f03e20ae600285d30b82144c8cb42ab91d24a620f8c5c9000a11ac0fc86750b821dcc2e983fd00ee14bc35184e31bbe1b1c6cc851326de04a68d580e9800a19d402585c10b9e1f4a02fc8e90b05014603b83fb07fa0fc45c4825b130900e673080338a3639d2002c0050a5e017c03b80391b7645bc0f880391b76017c0028083055600cc32880511cba38dc029812911760ab437c8ea880a300140f8808300be00e46dd82ab01d200ce7508e6d1c8e00cc32c84fb01fa014423e42ab83e200e46dd805f00ee001404181f905723a8472380330cb213ec0f9805308fa212c42987c706f601f41228e8905563bf42578efb08f21a1416844af88da1dcc3b8876f0d2e451c32644799b6e147c77d42d19d421964231852f00de0b4477d86b70f4e1bf4780869b22d10b4616886f886f700e46dd805f000a03c46bd42b983e2017c00282b91c6e09241bd84ff1ad50dee01c8dbb00be01dc002852f0f4a020c2728c1e857300140f8805f010603a60749165112e1f247214227849219fc07e913083e3089c77340db85660fd202fc05f07f60fa406d8dbb1a624e5c0f88227054d07c606d805f1b7634c49cb82771d2a19a4002852f0f4a020c0fc86df1d7e35bc32c84fb141a213c45387730ee249d4761868d13d6193206dc05f1d6e036c77181f1044e1dcc8338f04844f001429787a5133d07c6002852f0f4a020c0fc81f11d4a19bc36f84af1ad63ad472e82771c6e090c07b82b323fd07c633c800501061954352889722ca308c08ac5d30b9217042e7875e81b734f47718e9d01b601a40fc8eb50ce64a1434f9171257e17242e791631255036e00284fb0ca2390c002852f0f4a19fc06d82471855036e002808301b621448e940db810600f4428808308f2158c7428a311bb1001602f8ecf000a1b1c0f880db022a3aec1bd8d40822b19a46dd8d3109b24e5c94b811505723b0a06dc1f11d9e017c1138ebb0ec2017c2d886b100be39fc33480050ee61dc40fc864d132a07e43b887730cd2193400a87d1004e008c3d8805f1d2a095c1228e611c761ecc93992c31b5635bc184850101b623fa2d8c083236a39fc1f883f70d1e1a4c76586871c75089e8b981f180be07c475b41298492014c09441f183e241b477541f183e239a476782270c5e16c433c80051a7a1b948b286fb0c4d1aa612e8c248c4f0014328805f010607e4742825d0d52225437a86271d5a19cc75a9115143638da313c083006620bc31346fb9d9e001411386790b6234f437286b71d0a19443b6825d186e1c2c2e785c10afe264c38646e58cf2194404192f6844f18bc2d88679000a194404186e5112e459411386fb1a5a283468a46fb800a4594155865101061c643de81f304921bea3dece37141a357a38cc6510e310aae3b8876d05551c667568a0d1b0d1bee33c86b70eae459432886fb0dfa264c44746fb9d5e28346c546e5800a1944457462f8cf20014328805f01063a544288083141a35ba2d8c05f06f63ada15cc0430dc6020c1fd83f11a2629a471d8dab05ca0ae453380c117290dee041871883e307c474e42278b92173c41141f19d9e001404186510df635da05cc2ad05662504690403980be3ada002c05f0106089c74a8ebf0cde355c6b78e6100720dec75d80051a62010c10d832b0172096473f809b06a63b1c0f88dd2817335bc01c837b1d7602e476180832542225c8b286e4817300146988e7904ee35bc01c837b1d7619546ab8e610106267c2798627109e45943e68897017236ac57b8e3b04864e02002cd6f00720dec75d8d571cc2020c3b9876f04b603bc00292a11d86267c95984f31c76189c028c84d1ea5001632a8d6f0072020c44b889d22ca1f2c1cd862f08fe4e2403e82770ac606040028051016a37cc0d8812d1b0a374a1bdcd571cc235bc33780830ee61dc40fc837b0b6234c407787bd1c761a4c963864d0a86242a3dec0ef0ee61dbc12080531ea61ef437a91ed24d63b0a2d8ce6101060fec1f884d9113e4a5c71d85b11d85089e6dd82271dc50fd612080ef00a64d247a942278ee61dbc1fa82270c5b355c773422783f218b44418eb50cde493c26782269107020c4418e2f04921c6445048838106090c12d8d210e33133c1a1462d8c5a1c62317c083103212bc015862e8e33020c1fd83f103f23a947548e5d0cde3ad471b82dd056622c45fb8053099e34b2316c46d01061dcc2e983fd0b9217040fc862d0e323f0c950866f1b063ad46ef80391c9e22e4787913511c6)) (q (ReplayFast.packedGroup 6 0x6fc40f8859201e1ea424e90dd0b164754391888102f2444c0db865e827b3a6c74e8699225e08c4327866f055a43743d4881f1471015602a80310fed04a688f8447235d039e09480f901ce3c82094cfbf01c23d4207bc1c703b22aea078c2a518b1020e127808281b716545be40c7818e036c074d011037e3f3206dc4b92771031e80a81bf1f9d020e02f82532121017e85f824b2149015e285866b091a15ec2bb877f1dd218842a4403983023f4404f93b9202e015c06387d70fe607b40f781b308a23fd40cd90c28067019c7e88039012e010401983e1036d00e67d490a9224e022c01c8e7d042a413c12590c30b4606647fa8629202d00e61f2826b036e22fc0cd904f0496430a019c0671f523f4485480430082413c7fa81b7049618a41f290c3202e0e1c6a3402f8d7a371c36b402d807e11fa002c02f1d9e00146cc802d0e5200146cc802d06aa3a149ba936326de135426984c70a1634f47718eb71dce35540c8825d221500b60028d9910ae00b433a88e90b82173c2c1876b26c64dbc2a18df107960f340ac402d800a00cc9b184d31dc6001442b803326de0fec1f4850b054e0b9c9b184f309a6135413b8e7b010600b469488a10072091c690869d0ec500e66a586530cee49dc3b188970d2a229493a8d48805b00140199363098e3a1412e8eef1d6e35dc329802d118900ce74280050066131c26984d507d236641fb8361027a052473d80391dc634f412e869d15b6062c7778eb71c8635dc6fc8653100100e6002803309a60b42019c0051b320fa41fb8361029239ec42b808307f60c4415380391dc600cc8d5800510ae0c441fd83e9054e224c04186a9000a39ec34e80831a42091c612403387d20fdc1b0814911263b8c69491ab0d3a00cc7194039800a36641f483f706c2052442b831107f60a9c4498e7b01063a1469e8c250d260914721403384923092017c0330252001473d802f01b61a7401c805f077a014201cc039000a036c73d86950d3604a404180e9133e120461240e9931e3afa06dc02f007200cc35182d1000901460288e2f048e396202fce4b048e3a2a017c039005e001433a85c10b9e026c02f40b989964b4a03cc3c1235500e60028675005e16bc01c877308d61dc4906807880fb18943d140799dd6146c75b40398a5e00149b786cb0cea00bc2d780330d4639ec1fd83f100f20b74350807d017200e203ec7310e8a01f205cc005006601e433a802f0b5e090c1bd8e3a80fb1d943b6876f185e30e461b8bfd1862179430886e9087a15547618d110f1614649e440798a5e00149b786cb0cea00bc2d780331cf6366404185c90ede173c34a85a71d6e39a47218ef300c2090c61888d118721ce474283c11825014612182591c6500ce01780050066135c7714033805e00cc29780051cf63664025808307e20fdc9b1837300a201e475d8e7f0d1e1a4c76583951c760dbc658407980f2052404b8063150e07c203cc3e907ee1ca41b04051800a4d8c8cb802f0cea173c04d82aa8067001423984cb115100be09480050cea00cc0eb88e9017201440178dbb0e420ef477b402f800a39ec33b80831d7e3aec6e983bd0d1a1a4c0178d6f1cc23b0c06d8e3a80a302e4002867503ae23a46cc8355006604a473d867710ae09dc23580830ee61dc40288ebf1d8e374c1de8653005e35bc0788e6104b6089c3538e3b11322274906881f07363b0c17f8adf00f20ab46d58df3070e50aa028c1d70a5e001402886cb01d24dba028c1f9000a19d475a8e43000a39ec6cc80b903f219d475a86a300a203c42e4846b0b821dcc2e983fd1bbe075c1aa80330cee020c029847900fa0e6c44e8f0681730014019812910ae09dc73d8675010607e46a28d31077a36ec75a86971a2a34946a08d211a9203dc12180b923fd075e01980051cf619d423587730ba60ff42e483f10b820fdc0fc81d7055e34c46948dbb1d6a377c34b8d411a420e546a6836f17e50abe0eb8033000a215c13b8e7b0cea11ac04187730ee203c415786930d3e48345c48ebb1cc239fc761830523590abe0eb80f10066001442b82771cf60abc3908ebb1cc239fc71d868d04ae014c3e18ec2855f075c01980051cf619dc04186a317120abc6b78e611cfe38ec01683f500a623441598ecb0d2a3b0a157c6a301e2001473d867710ae09dc33a846b01061dcc2e983fd0b9217040fc8ddf0d2e0ae415a82af1cb23a3c06d8e32855f390c02988d11cee1f0c78741d7825218b2019c1290a5e001473d849700660dcc1de898f0d1a138a019c4970a5e001473d8d990cea17042e780330d26138c9b181d717120d5402f41d781063092019c0051cf60abc0eb8e6d0d1a00ca0ebc083000a39ec15781d70cee1dbc23e868d0d2a391c15a8d7b24920fd223ec37b000a19d404187730ee207e4120851b1df6298c61241d79a821a340eb42af855e075c35180051b32020c02a805125de03c403e802d11b903c607e80f11ac50dee28d8e4e855f1a8c0028e7b1b32020c34a82af00aa01441bd8e2f01fa0ad49b5437b800a366435180511cf61a5423c8e69010603f41bd8f5288f31a8c15a437b81064bba15ac0050cea020c0168d5511d20ae2157c0051cf61a543718465025219dc6cc832b10ae09dc33a80830eca34346928d211a9a07cc12180611a2a234407b8d2906aa23a46a58d190dfa) (q (ReplayFast.packedGroup 6 0x2a92004c00913fe0eec00a41278c1a1da42aa85db0c3e221446788710f0e1e142cb83d90eb103a6467855e804f09ac18482e0802b275c00a800913fe03a41dc4015801227fc4888015004e0c34323863922be454c1a486d7264223a415240e9804e005418686470c72457c8a986d7079e4c82013c90b001211ac4ff402388860c1c8a54015802a2554074800913fe076c49940158f3e457c00a401d803a40dc82082571e6d007600e8f63049a425a00ecef104963d5200ac1270012089c269854d0c8e18e436c8f1701d2089c013801d002a008c083830b0432265496183491dea0f2c0aa44d38012089c2a4841b175e049c78b80e9044e190431c8027003a00542698349043208cc0aa83cb08f22652269c6470c721b64320801d002a13643e88233132a1d8477a4479a3f611e4125824f046e41d223cc4790472345a074c00913fe03a4235c1d312f103a6074890a82530f24a1d40e98f3e03a422e801d004e0054011830b2586089c08386390432191c32086d9132a289c77a86b50a86049a074c79f002a18e410c8227001227fc323801d08d61b6407485430122049c4f589a9132a281ca0d88c910ba394439580b3079e255477a812907e911860cc85ac844f118411344af88364c1a113c6470c721b6c113879f024e43e2113c009044e27fa24ec0051c310ad615a86d6825f17942aa812f1db111f6812902f04823cc223cd05f047a4252238c3c3237911be32a803f049e4562236ce1f2851049e0938a0688c3191c31c846f08d6143c28885fb0db10fd620d845e877707544bc43b992f207244aa40838932149a02fc08300bd0e0e394897086f7080c17a902e86e7260c99043698bfa06e21b0d039205a090479c4355881e44dc444431181220692181c6050a66212217fc8c111110bf68df861e8573165480640f989d214d43f740ed857203b407c8f9685733d540798f1a81c303740708f1a83df3c940768f7c80130024236846b13be07bc485854709ba024449987a113ae07344bc41ef81b207ba15ad15b0db108c630b85a683df1e844eb890b03a225e2093c9eb0d9226a2074c00913bd02d612782372105027e0f7909e80c3185c2d44039a14240c41428f90806b437c2928fca801714947e840098962190431c86b5007200240028015003a12c415a80950c8218e4236846b024e44bc05a800b21b641ec121803480170ad400a801d0962025423580b505fa040c00480050c7219042368127225e00e404b821b224e0cac0c080d908c212d48418fa91fa207cc030868b013e08fc861819901360d4c80b91031fea15ac005409f9fa2027c49d87d503664ee40ca8ff4816b00540048005003a18e4320846b08da049c8978039056a12c404b80950436449c06c90d121ce41f425f82430cfe439449d81031f423f340d9809f1fe21f540ca80e88073005400e84b1056a0254236846b057200e4868909f21ce041c25f90e481533efc019c5252159002625886410c7211b401980090d6a439a004c46d0066411c23590d1007e005400e82b50962025c0c0809501b2190425f90e5020e040c7d0909f1f9a09fc9c3809f0fea1fe437a87cd10b602d483e81b3046608c47f88369055a065400490108067005400e84b1056a02542358033057200e617e8107215212d484e40338962190431c86b5002a007415a84b1012e060404a80d90c8211b423582fd020600cc01c84b51f7641147e58037013e09fc9c387f50ff21bd43e6885b016a41ec9d88233046206541b482ad0012403a01cc641003a11ac86d904f1f523f4401f809f04fe4e7437b87f921061f3440f8231016a0ab4054895880670ad400a801d0962025423582fd02060b9c06c80970c820bfc8278fa9046e092c84190c3046608c40cc83c3055a00cc1818038860b09fc7d542ff896a093c82242fd85fa436425a90f685fb12e425990da856b12c4320863908da11ac15a86b51d190b4630d85d6856b11b423582b51d2e1d6c7b642b588da3d344fc82ff0c8211b4168852f1ee63d9c69b8d3b05fa0ad43238471060a169c300861b0dde3dc44ff89f30aca15a4290930523910c16235846d1d2e1d547b642ff88d611b474b8f6d08e215fc2dd89f90eaa169a17ec46b1ec90ae625886410c721ad215ac46d08d62d4415c82b505a311b423582d11eca3d9c2598f6885a311b423582d10976130486842d188da11ac86c84b721c90ae6236846b116d0ad623784710c42188c2eb42af83ea07dc3d642ab8616444a113c53313d507c65fd8ec483df42bc2ca900683db073c0ebc1c9156906465af8bc5038e33220acc383255d04f63198c62825b04bc0958b2c81b7301c592812d15a5016e03385a2806b19f406c804300b612c425c90d9020e040c7ce909d1f9604f483d80db216a114401a8e79042a086486e863305062cac8898be281b73f2c24b93252562403c87185ad037e036a01ac2770086019c04b8fcb013e42741cf8451006a403c0df8b77083246f4983898a806b11440218067012e06047b58fef276200d405a87cf0f9620cc40e83bb07720bf41958369055a38c209ec09f00860ac442d87d5100a06fc40f900f0f524c9486e90b5103211449c6405b8d46125c02d84db0685016e083909d1f3a040c7e5852521be027c02d867d008603641a18091010e151c09e907b0562216c3ea88051012) (ReplayFast.packedGroup 6 0xe03e80010056000c02885671c863a140188d3d000a0fec2e983fd07d217242e083f70b9e130c70c8eef1d3a4b5402b835d1bb23b9c154875f066a0a145ef40319a7a00141fb83e90e160d7c01584bd1c323adc018806b041a03c43fa929b0dea21546fc405180fa0004612802b800a00ac0b48e0e8057001412982471c0d000e03e8001000601741f883f700b20e4c02885c90b9e00ac02d8133a77616a202dc3f70af60fc41c980510ee61dc43b6876f0e9a18cc36c813280571a8c3b185cf0b9216ac2bd80050ee60fa43b683f725aa35a41ae8e8500b61dbc5f08bef17d62f7c39c802a80bb000403e8003000a01443b983fb07d21db402e82a11ad204ce02d8bec80bb00041f883f700fa000c02c8393000a01441f485c10eda173c1af857f00ba303445a8e911ca60db4701405d800201f4351902900d207ca02cc00500a20fa41fb8f6b06ba0164099805d180640a494d819c826700141fd83e90eda1dc41fb8f6b06ba173c2e080590b021cbc33582a30c6601948c4805b20522f9202ccf6b00ca0fa42e483f10b821db43b780450266025422f93e90f45000e03e800100061274105800507ee0fa47b5835d02d23a147218dd923a20cd43fa87fb0dea20cc02c836f0e9e3bca02cce430cfe3a141f883f724ba4aa475b8059253636cc1ca8101076e0ed40f18a70841712740b487730ba617242e0876d0b9e3a147218df910aa200c8c991d11bb24b5474e822304ee35a477380ef84161d7a001c49d00fa000407781690d4617042e78e851c8601ac33f876325363adc3308e9d008a000c0ca85831bb24fdc8e88ee72326225c3ec40ef800201f407780690d4607ce95c876281df0004077807c82d3094c11e8e3281df3a14129806b1c863adc6fc818910f901f60008ee30eb601f4077406b80d63a12077cee301de1d54000875b02d206761fb800507d20d7c24e80f187ee0fc41ca8e851c8603c47794169800a0fdc1f4835f07f6174c1f885c10eda1a4c59586ad0d6a0aa41cb86671ed6145402e8ee7022b328462286c9193103be0778d3c81e308e44ae40ef9dc600040028e1901de094474240ef8eb600141fb83e906be3a147778337181101fe3ad835e80fb00147428e1900d70cdc777405d800a01747078e270672371202ecde1066e0cec6e6405b800a15947058d63050a39c201dc693165500ae0028e2b066a378a001c065012d000603e802b0006000402d4015802a2b8459b400180aa00143ae87570ad200046c58e5508d638aa000d06d0ad20b9c1fd83f105ba0154002867b0d4e225c00091930076381a000c67b07f60b9c1f48005054215a48368897112a464c37a885b00d6159402e807f270e2c546c1800123d901fe0f980051c4a389c15986b70dfa2664447406b87f60b9c1f4800505421dcc3b681150db24cf431983671b2d01760028e21270e35fa02dc00300561d742b48fc100aa00142e985c90b82173c70c86a7112e464c9c3875e80ab001412782431c0d00ee9c38d5e80570154015924f1a7a084c1a1402b805600ec07890290685014e11586ee8007000c734403b83323b54992402b8012016c03381fb07f6174c1f883f70b9e011498d807f033a4c02001c055093a164c22e875701de19fc11e83430056000c69e402b847a19fc00283e900a612f401884c31de63adc74e906d1dd600ac4568225248236cc1568df9020a01ac189919b243d00ae3b688030dea464c44a8b150fb209dc1c48ee6800717242e78893020e06040cc819b062a0c5c2d582ad04ee0174401880723261f7458a80010056000c01d8a691bc637046c781bf06ea05a202ec88b044a01749698df281df01543ab8761068617242e78e430b462edc0778eb68b47019c449810703324c6c07890288b271d742b4407d8ec23b8a02ac05500fa39a22b4c0050cae194c71345679a7a1314767407d8b9217043b6876f00f903be8b180ee80fb117403e40558ee61db417385690af6164c02a45178eba160a235d3870cfe4c4202ac05506850ac612782371c8d01563b080550ace127403480670b4608dc1fd82e707e2018c16d85c900ca15ec2e7846b0b522f7428b82b11b55159e2b4856700a9168e7238e3b097238fa2b3c0450ba617042d18513026717042e786ae81fb1d5c2d540f18b92173c95880ef8b561ff202ac2e70ad215ec3b0800501de03c42d78055209a38742b38d1c80ab0154099824f17c901567698ef71a823aec07e865b049a12ec02a40f185ce15ec3b9876d0b261592077c7610ad216bc173857b0ba61704289856501de3b4c77b8d7b09fe3182077c5af01de1594173800501e2131469e4565800a11ac2b28e2088d70a0413f8d7e81df125c1738005209a34d46b9824f01de4e1c23587f5055a1bd42d889411c7d16c60298e648b5f0b9c2bd87730eda164e33686d88af700141fd83e9054115a63b085691dc512fe25f83428ad32c741a14567898a31622b2c2831ab5152601886888a6b08dc1268d208a4f00147178e0b04763492290cc830dd2341228bcbe509322faa27dc3f307ca0d72269c04b10ae4cc4991446b849e09fc451412d9eb63d8425c8f5c81b704b406d43d995762b5c0e38aa28777004492143b98a6e337a113c22707723e9427d8f9c877313fc28090d8844f43e47d584fd21b9005600a8b0f03b62af200ac1c9039e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4132105c3c104151a1e8938e7c8ca30b9c34346398ca218e214bc005052d0ee629983b8899b0014266457b878e15ea384c6151da10fe603783f88df700143ed46f987f62d1a137c6cf04dd1bde26792b68dcb001470346df800a389236dc0051a390f560028e0a85770f5415d46cb8d3a26820cec4470339082e223820a8d7b395c38f46bb800a2fa2146c41305191abe1cf8e628d530f346fb4325864a1c22353cad110ae0e0a352c32302d648aa34dd4310c4d19864d381fd03f20b9c34d868d0cc11a6e20c82e70d151a560fe81ff0ede11141ff468d884a0a82345c1fd03f20a82344c31b1b6119363268949128519463cf879d22a61942343c1fb03f2093623e8237049a3cf232bc65700491a160ea897486830e8418d83408cf319e44b4467d83a625d233cc1df03a624d22d1c5a313660e9c4d846738ce6258447281e912d919ce33981d503a623d2339c9cd03a2240a330c5d313a5196e1e38da48cb31514320464d925e07644a845678dc217b49e042b186363172079c6070f11009601283e1056207fc0fc83cb06be07ec3ad80f28a9b1ba4062942085631e7c5018975134e26f401284451412009422089c50352009422189af06361d9c2158ddb11a6157a012c2b1004a1d8402a8990856300941f4845e80ab07ec0fc80551cda382c11e8e2e80ab07ec0fc80550562387222cc54d134d02ae2a386e0804b1e7c012845903fa006c0ff800707fd00964d380ab004a26440fc81fb08f21b1c321863b0d6a135c26c85110a9b280c36489e686c3153479740ab83f607f40ff81f906c20ffc055899086c3116420d841703f607fc0fc899108f2189c3aa839506c224f44d281c912b50d860fd81f9137a271410183a308f9009603d913d004a11644c886490c7607ec0fc86d91de903b61b0864d20d608ec7ab402580f644f4076841b082e11640124335a04e090c827402583f607fc0fc802511de23ac19a8479074623cc2a8c7550729153e820909704fe3e6a012c025066b2644324863b03f607e436c904120ee08dc84b402583f607e407986490c8618ec36c875b0c56004c012814f1fee07e40c7891f066a0ce482e454d848a408a237c47d01eb3d2c11d905e81e711e44c840ed80f644f420d80d9082e07ec0fc862701e611bc0768f97206e41a407a90a70a9a153c858823d0acd153e26c91330aa1153600d931a88df192431d86d881e701ec89e84170c4e192431d86d901fe03cc06c81fb03f203b47c48f8d1f4e15342a784f30962136426a8fad1f3e19fc237465783fa07fc20c87811c2a0ffa328cb651666252a326c24d046e3d220c3c1871ebe063c7934187832606347f641838306061c0c68fd683073c9c0c18f2a8c8f24bc48381cb12e918be0c981872019189e3d0862713a607344ba46278c4e24ba2c9c0d90b2618bc4b046418bde4f6a31cc6490c76456c21286d70f0118be0ee893483df25d40e2895081c303840f746278c4e1e844e946278f3a280c31389748c5b190c31d81fb03f211e4817905f0d6a08ec0488f4a8c4f189c4de83ad1321189e0e384310c4e18a64de895106aa507c4f746279322254417a87e1134d17ee2f68557127e44622e9c975038e25422d8c499068516be97090468b470e8c1d689c08b27164c0e381d111c1164e4a181c511e915ee0b992828ad3132c2d3456792fa02b449c45659f66297228fc61d26e62bfa28cc383232e2b42273c7670bca20da1fdc3fb17550bf617e855e87f70fec65d851903aa32aa1fdc51919560fec53f81d11755108e17591e287f7108c28c83fb1955108e211941f196d108e2118797197d108e211879d1979108e5d585f30fc23134a188c8b1112232442e842319721554463886f11821c4c2f287690352184c28f883b196a139c2a28369024a143c23985728847185c211451f8c2606a43b485552805146628f851914fe106c1e7942718f21e7c65e8799197e06ec65b91270ac6322a28cc5190f4232ea28fcaef17561e8428f45638006222228fc1cf197514660e98baa81f306a407c45158ed2146428d883711a61e1224ec4990b3111ae2c1932b0afd03a6074884088471794312852f0a8a151c65a8cb109d21b241fec4750a050fee5d581cd15dd0a7e2a98582852f0a5c14f83fe87ef186406a43f1811e022401443b590ae39e4288438980de12a21aec61725810ace30b8557207d0026004842285470024714422380122722109c009144908360048d908417002438e41f3801225fa0f1c0091e050676004895682d300244a240f1801245d2077c00922ed01f6004890480d7002490c405d80121932014c0090051016e8c4863d09e1016602c8fd30a3a43aa02cc51b0a3e3f3202bc10314d101461e091a680631554016c5e51db100ae022848e800703a44604001800600ac03e8001000a0fa41fb8e191d0a195c12980311d6e48c444b919323a2376496a835f00d6300a001c02b000601f40008e9d249e001470c8e8504a6195c3b8876d1d6e1984918832b00d6225c8b29193005a22ac11185630e5e19ac77386c919cd00c692780028057000c03e8031000201f40018e85005600143298e1904a6493c3518eb70cfa2edc7de9311000a38642e985c90b82173c077402b9d0a3bbc0158031a49e40a2015c009000a3864129865703f61dcc3b8867125aa19346ec86772625) (ReplayFast.packedGroup 6 0xa5c32181a90c1e1194273862d0676454c1a481250a1a1da43cc8a0e8677190c14b846513ea0cec57e462d852e190c273846522a618ea273c46506c2139a232d1270eea1d9c30781a908c611a423382a3170618b441d8465083621ac46081670c9215bc09281b68c9326e420789c3095e0c34786877a85470d844f682a31375190e14b83610bfa507c8af912922a60da4321896f1402182c4f689bb03520a8a321c1250c8625ec234896b005a257a321c6030c5a18ee0ea89d88c5b06a40ea862c8c7318ac4af462d93960a8c4da462b8bca168a151c76708c611a423385e50e260a8a286c46308d2119c2ed850c852f0a5c4984629839e079c4b14297852e15b44a981cf03ce25ac78b89628bab017493d45c18bb6118c2348349024a15bc956861e852f0a5c4bb456d86c227f214bc29706c2073c4a684e7a2a6280215fc263057d0fc64f081bb12510d861b083f088cb11a423284e68aa301f401284890b010d862ea855106c217042b6862913d2006e704801a8b33471c2cc46298aa215144f446278002175a2eac90903a225da2a8c7970aa1174e25384a90c66003424845518aa217064bb81cd126115462a8941f0ad916e600693328b47118c23488890b271c4c8f8456d8ada25da2a8ca0b0ed227c44bb86150aa215b60e389528aa3118c2f1846908ce06a441d886b0ade04942b685f312362bf44df87131409143699c856e89cf084c439859886c325dc3ce8360852f183c0d4846908ce139c14b43618f420d840e689d4852f21cc14b44598be618921b0c7a106c227521f8c7a113a90dd62f7917a86c3184c0e381d1140a1d9c0d4846908ce24c448489530a8e02442f994310c4a26fc2e283610bca50da1b0c9f10676160c3ae81a4867727c40a18952866b0db483e42a3a78e16e214bc46908ca057c2cc4223818603045cc40b5816a0cd2109c46708d220da106c06f2249082e97e80a682f705ec99241ffa1d6165480d41fd84e2029a0aac1551ebe08ec81e415584720914799414f829e14340aa41fb8bca0e8c0fcc31b282907ce33586bf0051004e00983f08013004c004419d80260a8a0b4c013042503d6009820c81e3004c36540ef8026082a076c01303e5037e009819c80ff004c0b4407d802603c202ec01301dd0156009807c8053004c02e4025802600a2010c2970431006e2f786250b8e507c9fc86588027006c00980250782189a00dc02506ea1c8a009c02500fe0dd400980ed01ea11343cb84588027037c4c8802500fe0dd43b0805507a2004c0fe801b0042088c32640f581be35841f0802506ea01fc22c93a10c9903b60768dcb004a01fc1ba83d10d0a1932076c01b00fe264400980df004a0dd43b0805507a2192432181fd00421bc43cb878f0446243a012c0f500fe037c0fd81ff004a0e5407686950b8219f2012c0df03f626440fc84790eb601fc74f862708b2037c1f0868b004903d606f81fb132207e43aa847881db037c33086f304ee009203fc07f0e3a037c19d80f5212603b41f0807f089e037c0fd899103f20cec23c81ff0aa103d62e9807e81db01fc39080ed089e19ca076c07f0e3a037c0fd899103f20cec23c81ff0c5a1d6c1d6835f137901fe2ea807f0b26037c0fd899103f20cec23c86430c7626cc3ad862b1322037c0fd81f901ea03b419b86f306c101fe2d180df03f626440fc833b08f207fc03f45a387c2037c1f4865713a515462a885a28b2718e42c9862911e9164e2c986298f4218a219dc3cd0675174e89385d286770dd419d86f38e3a274a1bac99101be1d643b0805486771d8438f89b30eba1cac4c880df03f607e462186f303321d7c19d8757078e408c7ff903b06ea27023afc99101be07ec0fc903920d608f4859475981be115432b472b9322037c0fd81f903361d84621471f8c4e1c7a38ec99105ea1982379c99101be07ec0fc8fd91fc208f47f446df847e092c7964685802607f400d80210ede112c111467d932219f434289c08d2b037c84946858756248a33cc43d223518e631c89d288b3116436f46518a86044a325c5f3247918e606f8639004918a633c890311ca072447045d581be17060fe81f924fe009223ed43908fa422c11d8f7688fb095411e8f4688b31c744b686df1cb6073449641ef88420dfa06fc99103de037c23e41ef83de041c314830d0c7619244c8864b0db2116c22b847d0b821754027851308b111f60f7862913220c2c4d786490c861bcc0fd845d08b6115c34a913d14121ba423e464b8f3e18a64e9871f0f3a274c32486430c76004c0fe801b0c960084314876f0d0a27742e987e1061e112c32846298c521c8e4fd86858d0a274a314c9d3141210cc4ba8629039a24ba314c9d30ba606c44c88a0305ce50c44de83ad0c511c8631394310ba51c7e32486430c76192c4ba81d513b91c7672d89128dbf258472d89cc81bf07ec0fc80df0ec202ea34dc41328361b249ea467d874e0ecc49045c18b82170c89e46478bbe330444441ef920e07bc483867d13f61a6c32346518446189a23ec6df1d1e08e472740f583f607e423e865101e91c6642b8717808e16121c7d2851d610e2e1c7838b07fd17fe33a88e8884f109c2ff417b802200340bd4381870e0e04091471596fe0f6460c470d824a06d21ecc1c7165d03de1ec870d161a03dc5bb470d83860734594405f80be)) (q (ReplayFast.packedGroup 6 0x1fba15ac1cf17ae206443d841b061a38e45d7834917920fec1588ba107960dcc51b8a6b005e0ad431e822f16fe0eac722487b90e62ad40e48aca90f3073c58f4873839e21c60ed8b1e90db14ec1a1485b8d92342a346c41b0d1a38b41a448598f3e2d82429c419061a2eba428ca9b28362972427c83f171d21363748bd88fdf2f5ca0d8b8c882b10543f7484b95c6506c5844831967a1ba45b747c78abe2f6211ac7c704691f2603587c88e5706b46f243f18bea0fc20bdc19902f5008633780208bf7185c2fd435786ae1caa3d9c4310f651456308851481b7060406d482f84a620c2411c253264d10be217843308622e6a40fc42f08622e6240ec53319911c5e15291970e2d206e1758ae290331f14404c1d503ce2b2a211c40508450a8e20482a28f8b2be40e78bb881eb17e42bf858101ea017413ac4ef04e91c1e59d87c5188d0b4638382d089f7010c02084fb18791dbe32d8ad88d2b127c358874486530ca434a47458e8a1a82072cfbf01ca3d42335c9370edd0d9633583648edf418c11e90a485a31dbc16848078cc63682402c5bb24a5200e602894109c5200613680a68fff011402085808ffb01940348aae8ff70a9c3e586d68ff3493c9dd8398816b02d48199065047a42a23fbd0932152091c83247cd89b61fdc271415582aa1f341288245204d05560aa90728fef011476047f5a09a1fd4129823921011fd685f823d20e11fce4cb877b0fdf103c5a147e597ae265c58f47dd8c664be23edc5d10e0d1f663b186370c7e1ad23ebd1b315591f560d687fe8fa74ed415247cf8bbe177458042439e32090c78947cd82aa3d0a11fcf43047e3d7a2d4c0690b511f2e153866f05411c1e2e7870707fd1f2605380248cdb09b433647c792821a4c524927c846b45b43aa8693046a16b23e2c40f081a2d523e1cca9194e11d465240c38182030c5c947bd89b60114271468b92ca0f3434546bd891a19c435e42f385e60bec5fe47b3886610b45d647b1890600a23d7c5e10bb62d323d4c5ab0b4e05c495a47a7a6c60a923d2c04524a91e3e0d68d2e8f170114024819e8f0b01240ab47818e5e1d8a3b8d1970cce289a3b6c63309291d9635984948c9b1d14326475f99a2493c2bd47598b7a4cd239ec6d30d9e00a2395c00516911c8e03580a68e431ac435980288c9b1cf43a7864c8e3f2224667471da49e4e148a5464d8c9a109a33ec1710cf91c666658cc511123232381c5db0bba2f02365c1c9145514ae38181c90d9614ac515470394761b2e2958f088ce7155c2fa873a8a5714ac36686cb0a5714ac31686730e0607545444703947619ce295862d0ce51bce0128a7b0eae1a2a378c53b239119f60b680248a5714ac33e86cd9476073c50e467da24e19f229fc43b018a14fa33ec67d037614ac54a852b14de19f429587990f3e1b32368c16d026a0682366ca9b14ea158e2b18a9c8d971874912469580d60ffa295c1d322b62f1433e87990a551a2e0128013286914ae0e98b990a562f62342ca83151614cc323467d8ce619f40ea8a3a8cfb2a24339c1d303d22ee2336c0a70b7e443a158c3a5056119862d493bb0b55168e2a0848109b9081e1348834840b081410385a28caf1c0c09085608c9b1b44366802886fb0df446a46498bde18842a086268c870c6c6ce46398c721e8431dca9719aa07445e746399a022a5c0e98bce8c63109470b462d879e46f2314d1451111168e2d1862885331f94444429385260a641ff462b827e0d22109c21310f518a610986308b83084c44745a384261eba2b9c5ef0a824f9a2b6c7ab241114ae29588670abd14fe3748533279d139e10a937d0e3111a6242943c88cf0f3c0d044658ce21232109c2130ada07244bb4463884a44321f8c4810a863c54287436187420d5219dd1ef0ae50a5e13186788427084c4a982970ada0d844fb84e706760fc446f81d312290fc61f885df0c0e1da42348467035207540e9883b11ee221431d861f25c617f429988fc87e3239c0f48963037611944b5433b86760fc42ef846708d2181c3b481a91076221430f83690a6627a21f8c1b7084249ec4af862b12d50cee3038769024a0fc429f84630c560cec0d489150282257a29fc143124a075448a4463939607544b543f1824a177c303876908d2119c8af8463035220ec19d88c107e2506c29f89f10f8a168a29fd15f0afa012429f8a4d0b4738e448e453fa2be12549b789a30cda0c3415244e78c52073c231d15f12ce45742fc860712d614cc2e04361940a454c4a9433b88d2119c2f2933908c611a42f2856e852f282c14b836113fa07544bb42a3a8360bac6fd42978f322752109c953052e190c19d91530c5a0a8c2d1856d0c06084c47e853310921434476421389ce07a44e3853f042606a44b1450d884a06da109c6030ece084c28645a385460d22286c8870c3d0a8e316850d0282050c1b085a312de06a430782a28b47050c0a08639024a139c2d1890103d2272a2d1c60308c611a42b7886d110e168c30f853f11e118e64f0862b136d14360a181250c5a1d9c1b0863b0c72278c4f086030a1a06a44b3463b8282050c480862b11e118e60a0814306c218e44f6862b137518e60a1853f03a6180c2e0896a8c5b24341b08a0103a625ea19dc297283e0cea273c3610bbe179c4f1433b852e0cec8a9896b12f6119689386388677) (ReplayFast.packedGroup 6 0x2ad4485879f04021044222851f22be180c3e784348a3f1e7c4428887119e230c28f87bf1096214c577451f8f322c2a222d15f15fd10d628f861e88231a5418c4201839e0c620f6d15f03c9079e31b86330e99000e0018bcf0392073c582912716cd000e489890d03da13cc00181e70392449c3cc891e83cf13cc00183c9082e156c100830d08be11140f342018f3e13cc00183c9224e105c3cc8b1f171a080421a843d0cb62eb2100c1a70bba098c05984110fde2f5c46587670f721c34100455b83be14ac279800305c6156a100d41b08261b2410041e783ce2f622adca3b171a50b45eb41ed922624342ad81ed03921e64339912716bd19ce0e4930b0f621e7c3398b1312120c34328834305fa2dba484d30b03922ce498581c916de157c46b8817018a1ba448447b1a6161b2e0e986ca83db156c48981e522be07b234ac1cf03a628722adc913121a0c6448e8bc526161e7c58f8799109a0354302867317ae2f6421e80f311a62364461885f132e1b1c2ad834317921a2e29b91c88ab7156c1e483110a8602440a2926f03461a2c9ef82750d2a1ec4288491d978a4c2c0efcb1f03be28ea438c08b0d350c6618c891285fb181c29b82fc863307948af8318851f1874147431990e22b2a147d2251475080646088c9106a204418c8201051d246e08793d7022524460ea89109227244c48e81d51235247e5af853f16dd246e0f29127123507a60f48a3a923b244c0ea891303de246e0f08b1e92272ee448981e5224e244248ac1d31511244e5dc81ef122307245a9490f8bbe176c5e5490d98ea076e0ed91271732072459e4651812219420edcc7515ca07940f781da921707943dac61d0f69076e0e781db16211ed60f7865e824f1efc39c88d50f6a049a2cbcc451932506c650451583ee3a02093c5e1034e155409385150b2d242621e922f05d22cba483c2eb16710ee60928311077123ee13692cc90ef1ce43df887711f5241691c80410211240e09283488beb38241b4837f026a0f8c62b88f68aa310ec561425b8bea1542121c2430482096c7c54901883622fa470c8e112020c2c18682e718da321468488ab17a50d16444871302620d1215dc15b057524063cc88e191c2335a3f4c1670fd22b1247fc16b1b851df6207877c91e7120447991cc91fb1b1c53648e1993e163c4708d0691e713ac2888d6907e1238647988e091ef009447ac0c91ae123861738c3310362382479c43117a523865e98cfb11c2071c583941f16d509261c785aa847708ec79c905b049240b2478c45d208123be008800d02fd08ee11d823d04aa3d2211dd08d04763de2476c8ed11de094c11c908a91df4164123902a91db4334820823d20ed23ae47588ed048e09747a348eda11609147bb48eba19a3d8c124907691cf3b247b448e580921242471c07302ed238666b81cd17a50336007800d0199237e00789ac91bb02340438024902710241d7881291a3335c64282ef186512ce2598342918b01c40d148bb861a4c1a44cc899231122e6064943e86470c8c09c93e48b1f163c3cf8cd6916f4c5408448b5878e49ba459ca3305c922c6139914c90cf02442a1810a8e4f46ec3b140838e4e219c04148af89d20cb2456c30904d61a1a454c3ad27e5211e219884690c30c6c1d08db090370eb41aa48138bce4fca34dc085004916469d693150349163e8a985048aff0f3404891208a0b2dac0e38bd283ef04dc0a2802483eb07d40fb883489ef030456243dd8b1e14b207ac0f50f422c1a146cb2109ee4fd2058c4e90bce1d9c36482f9016214149ae886107ba204c14642bf8dd2031415f442184c60bac15ac61505690a8e5f3941a81eb2c1c15180f4865b182c62d42a38fc222a456540f5915e2bfc45687750dba2c1c1518af915c62b2c4548ae50be62b2c21881a90d9210242f387672836230446388c9222e233c413885d09d2184c41d8553065a14bc2a393ef068611cc23a81bd24122c0c1f083e5084204944398aeb0f2e15fc585870b08da0d043718aef05ca08a411580f4865b184c9f3923d16162c1423685910f810a8e3ba8767103622c421e8af915c62b2c454884b0812098c34d82a30352230441a832d246a2baa458c797161522be9108a1c915b2c243ce8b069037206c57c48ab8c2a098c15ac6e9056922a657c81c71569020e30584e90a62020a453caa3075a2aa2452c8a5074e4642452cad5075a2b9a451c5ed0b05227e44f84a6914346241b38bf4913f0e2444cc697249e0b7a1f9c4e50d2213721b2c7d307e60d92449c49919490a1e1748286911f2e3417a8b7e91173c3467e4883861a0fd243ec2f918e50f6e20182f5040636041ed833c8a67106c5d74373878a46f20f3c6070bba14cc17e41e580062bfc0e780031789075e202840314ad000e00181e51595000e0ea81e515f21e7c0ea81e515f2074c0f28a1d0006110c0f2830b03ae0fd41e5837315c62c2428f8609109107960f381cf03ca28ea33ccb8d0d922f5a0f3c1e7039e19e2439c14b0276206606480cb004919e65dc800308860c2c43983f50f3e0f2c1b981cf0cf10dce18583728cf32e341818bd686e709ac346400390321e6400142b5818a19e2001c2b500062bfa15ac003039e2f12001c00315ca073c5cc400380062c2c001853f1595000e0e78bd900061e7c40c400383ca1b340e782b50006))) (q (q (ReplayFast.packedGroup 6 0x83c45a857b19a20244927420f841e0a2419f828d03922cba146c1c916da2d8c37c87131112453c0f4420f85120cfc0f581db041e196c146420f879e110ca1383e3041e0a3658f8b7f0816080c5eb8bc917560e8c1a24289824e15c43da4287879e068a0f5c1db0f3207ac304828d07860cfc1dc84f30dba17740ed81270b6a0a1c36488490512240477c8c2e8513506c46488110d9206a420584f50aaa320c48184df09fa5064618428783b60cfc1e185b503d618240d4828d08160ee427986dd0bba049c6858d0319fa321c3b487cf0aaa0fec2578901186e0b9c10182870c3e414427f8f86850f098c44288871076203c14484f9050d07ae14683c3067e0ee40ed87990362177406c844f03022f442da8bd7283623045ec8bcf12e62f245cc88cf0aaa07ac21e878701e614ec3f887330e6e1b9c23b85c0851b049c1dc833f17420f0c0ed85b5121a0a3464d45b58836140e1e79426851b18240d4812709e604542ee8ca10b2e32743b38413109223242aa828d1022506460443c3824e0ee419f83c30a0607245b181c90c1206a42ee8b6d109213d42aa8b6689eb506c460876709ea14ea281cb1f17ae1f8c5e443c38ae22e821dcc1db0a06457c19f85b519e2049c0ed85b722be33b40ed87990c12076c8af85e1078633d401883b90c8d17860ed915f07f61f3c67b45b7a2be32622dac1db0a0614de8af8bc48a070cfc0ed81270a0616d42db87991e3a07245b183cf1112230488b85370622024409281a30062056c0b58b5d16d21c240ab80bd0e9914de3048537068516de0ed879903921be45b78b630f9e2d9a2dac503024e15c60e48b428a07049c5d08b1f17ae2f3c5e4813100610cfe3cf81db83b60cfc62941db8a060cfc2f081db283e18120edc1db067e16d428185710b6e049c345860903a61a14539468b907e28d2302ca8503a62eca2dbcbbb03a62a2a281c5e10b6e507c19f85b50ae2176c0938c8f199e3364389941b118e2324465882710ba217c2818343012222d465581e9183116de2f0941f0b6d180e77c8c188b6f0cfc66a833f199e180c19f85b50ae217740938555177206a46478cd90a761d9ca0d884909ea23020f4c40b040607a22dac1db067e33222c9c3a1175514ee2c9941a8a0714ec2ee84750de216dc28143db875a0f6a2bac42d1dc10cfe2f0941f03aa076c2b887b11196217c19f4571a2a6178219fc703103a2f12102c33f0e6a081229bc5370c8d07a61d1833e83b707a40ed8915177207a60ed81d503d1137e389888923de15d20edc5e122a6507c2b88a110c0a0da409a81251c1217f409385b519b2333c3458c8f0e262224463886f0d3615d423985110a1e13b427580250db20214037866309be076a34dc5e1283e15c466786050c8d1a2e29786470f5d16d62b885e10c0a0dfc1f28369026a38248a9941f0d3614bc3d78cd90c8e333a2b8c5e1283e454c0ea890f06fe0f942008369026a0494704812710963c8c4238bc9118e21bc5d087130d1616d42b8468b8bc2507c5e4837f0802454c48788471196217c34583430bc238241b4813510320c3c328481b974a2f3440d8b808d374b3434d810a909707549668025010a042c297884a908f049c423484b8c0a212c465885f23922f22425c90f024e2f5c423c77917921c4c5d0432382d60c8a15ac26305d20ad21bdc3ad06f5207630294088f6b049c5d047af824e323a30ec3c71c36111c47f80248bc317841e4c1d5079117865a981c90791176e3648cd887df051c244858485fb0bf45ad420188060802147c6e914dd00b6092802c84030e8442341e5824e29d20e7c9071679049e09381e503de049c30e865f0656080420b828f07dd049e09385d92252176c2f081cf0d4e049c2ec912916261e7c3d741cf83aa1a9c58c4127839e049c0f2474d8a8602340854127839e049c3da46cda7962d7a0e7d127039e049c1e4cb1f03c22ee21bec145011e0692181c37d0f7d0b8e46781418f7e0fea093c32b024e080420b8141051f0f2ca1341db8a6e0d0a0a0c127039e0a3a093d127065605049df80030c06076c17183c9082e073c3cc8127063a4db417386cd04c62c7c5ec8303103a234c46c88c310be265c3a6861f0d8e1c2c2978a1506be19d4288481d8656157c0ed46cd839e2e32093c1410d4e1e6419593bf0006180c0e78b1f17b22f240938baa8607104c3ba87b1178a232436493a9124d05060a081cf03bd0b8e0e7879f17ad073e1718303039e07bc0ea86cd1992182440e88488d9b073c0ea8c5285c7073c17181d519b10c0e0ea81c916a6073e3cc82e303aa073c366884b03de242c56e8af306062bea485d1271095242647a810f0196503c012484b83aa07245a986cd83a60cac20b83cb10960804a1386cc9097050420b832b0796212c100942707dd212e0e486a716c60cac36593bf03b6000c0e4884b26da0b9c5b788ab10ef072459c484b83921fbe37c81c90f9e2dba171c7ef03de0b8c0f247ef8f3e24423e7c16710ed1ec63f78bc4828305041a4474da24639ac587451fa50a08cc34984e286b34a1428f8232869b0d641a6470d999a1efc653469589d61c82339c5432399156e9428b2b0a3f1a742d64445a30e4a8a21ac4bb21cd03967ba8f2b0b2a3d9a071c0e301ca3a9a077cd5301dd104617c8bec863340542ca90e48403000c18c81c90402) (ReplayFast.packedGroup 6 0x20fc66642a3947e213c5e341bb8006327c0018471005a030c20d84430376158c45f84f9079e1e641fa85030b6a0a8c2fe92e3024a15c41fd83a303f233ea2b8c003081e3044616857118690a8e00182e70eea1b746eb82a30406349c47883a319650a8e0018c11186a0a8c61445b58006103c6258c6518de15c638985e50a7d158e016862d018511c601680c3083611c445f84f90ac60c4c8af80030eea35e436e8ef88ac7000c2388c6c89fb2b146da837689ef000c63644e79182445c27b40c38006139c093402d89fa50c40168c7509fa1e842db85b50ae2158c27e9431005a030c0e883d31709030ea188c41285a030c64645b78fc213f22dac4fd286200b453a457189fa1e5ca18802d1945158e27e87a10ac613f4a18802d0ae115d60e88ba08ae31e745d181d11921158e27e9431005a1e7453b45438006341a29fcbe70ef114ee0e8846689fb00b48938003193d0c4e0018c32805b0c4c016853708cd00b61898b99005a13f4189853b03ab07545bf453b9086230c4448bc888cf000c5e9431388ce00b4189853782864822233c02d03a229bc2338a950ac613f2233c0030f2e2a6207cc355179900b601687a118fa00b43d08bb9005a1e84233802d09fa1e5c07c941f1486336c6298ccf0186098c389887f199103e68bc915b19b6333c66485e501f1119e01680bf8f422a22016c00317a6000c6428003005a06ec66b402d89fa140c093828f087602fc30785551112230488b81c102b600b4233450380062a6227ec1ed09fa140c295c1d117ad140e27e8a9a89ff000c64244fd8f3a13e600181ed09cf2f4c189c00303a22a620f6c1ed0f42000c0f6879f1a0d0a3e0018cfa8187456c52183130f06034c06a83411f8a030c51a878301aa2994147942483db049c3ce8cd883bf000c684412799ae000e09388090006077c0f64003800607b20efc1b110f5000e00181b103bd07b609381ed10f22ad20f6c12703da139a27ac3a30d11139e3e28127800614ac09344df884a44ea17cc2f91719121e54a82f918cd11de5b188af16bd05de032817683734eb40dc411b884a06ac0f2821b036e18dc08d442b86fe197a206cab915422aac2a68aa687e74b4c25483eb80de04221e4c1cd19b107866248c0b040632220e4c16b25bd03a607481d481e70bd445440038006072409381e1061a10641e7845f07da0a9c363842b0f3e1e64281800317ae265c46088cf068a03cc5ec43c38342068c042807c8773230c4cb86c726410d164268b9883c307840e4800283e702442a1848107e219cc28883f30e3607ca0f0cbb903c2000a086c3090122043406580c9012201f41918819090e50f42c284e502e633943a8875886831ba463e433f8f1a1ea2182c4e90a510a3608482a50116086a0eac40305de502a0e9c31b07460c12001c12703aa0a3409381d503a61be420c830d0f320f3ca138b1f08be0fac0018b4306362dbc59783a31b622d9c0e986f908320f3ca138b3d165e08845a183a30ede41ca001c0030d521fbc5b1428d861a449c1e783f507da0a320eac127067e01548a99127084a06dc8bc812503aa323c6678cd9006233541dc81f9074630620eac33f024e10940db812522f2449c8a9805503aa0d145eb8bc911121c4c01888c7179e209c1a083b9916a1be21a2c1d517410cfe1e48b5286071ce41814305886e1fa217ec40d06890a4e2238ce083f317940fc428d861a1a32107c1df23cd07ae201857483cb001414941db8836509a0e9c4191175000e19580028037151400d4127824e074c0e48b8c83a7049c0ed81e503762ce2093c1eb039207ac0e981e503b6049c0dd8a2a824f083c17e828d0826076c0f281bb024e1e7c04883cf03460ad442c815b03d60c149e5941b08da23043719117119e1c242af80bd167a110c18591830a050c160ed81e503762d7a17ec1e503b606ec5b742b58a8623ca093c12703b607940dd81de851b076c0f281bb0f3e2db2093c1db0f32049c0e481ea824f076c0f281bb165e079409384e7024e076c0f281bb067e2d0c1468755079e080c81e875b0746415437c833908823f7c15a83e308b60e5c819819504ae3cca15ac1bb16da177c5b7850305fa2cf2146c1db03ca06ec0f5812716862dbc1e78203056a2cf4185924a83d7076c0f281bb03d6077a145c013223a00920f5c1eb041f1e640ed41eb8f6a2dfc0ed81eb1732049c1e7859104060354426905283d71ed45bf81db067e0c2c5ec8bd7024e0f3c2c882030c0e40cc81e825704b20e8c799904f175602440458755041e187447a8bc483cb07ac0f2828b03a62972145c1e503d60a2c0ed879908360f3c8af942718c231cc29f8c3e8517079443b81eb971a07960f581d303ca2f220f5c1e503d62a520f2c28b051a0cfc0f581d303b6106c09381e522be1b742b288bf1df2293a145c1db051a07ac3da8305111223244088a3b0f322f6414583d317310a2e1e7844307ea2dfc1738203051614da182c33f17ad0a360f581df8d96077a144c2891c9a0a0c7dc4289a0a20c14855420f90da21220f5c1eb03b60f3c19f820f22be16d40d881271202196c3b7828903520a3420583b90ece0f0c5fe8c2f182610ec13191e511110f0e101903d07461be21dccc37040640f41d183fa851b1b7408a90c520a2421411c8c0885132e845bf8203207a0e8c5d5420f83d6)) (q (ReplayFast.packedGroup 6 0x2c7c3ce800f16862db4201854516de2ce443086f90cb20f1c36386d30d9e01fc0f98b3d0612111c47f890883e7183c06286e90abe11b446b85b30bca1edc5b1852d03e612645ad400f968608745b68b5f0bce06a45b78b3910c21be41e382650646014c007800d01160672029c30904d620642b88053004909963b38b6308ee0bfa10ecb5f16da2cf45b782058bce1d9c30781a909d2075e2af88d311ae236441b87b70fda075a0fdc5eb0166506c36484e91192232c42e87b90a0e4f340da406f80de4bd20ebc60d0aa21ba406283dc83772f240e38b6282c706ec00e863902ca185c0a08a7502c6507c1ba875f07f60e8454a8a8f03f1058e0b285f3003a18e491e852f0f2e02c40b1814114ea06ec3b381d70a96507c0de87b3152629fc51d8a9509d221441d0831b03521c4c4668355107a09ec71e41bd916a133c66841bb82c6050454d41658006050454c416382821e742814141816205046298141177206f400e8639283e07ec30b83750ebe1e5c0a081bb0352323c2058cd90ece336c21f83fb0636030466789d10e26222446088c7222e233c41a88270e121f04a14826504ce05940b183710d0208120fdc141024d06f605881bd02823364664883f18a506f60a081bb8f3a049a0a0c0b1003a18e429d86170f3a1e5c0d8814106ea1d7ca0f81d105f207443d9852b17422f241b086f8828302c429d879d03a22e345eb883f1789046e473811b21ee130486d411b898a30ea058c01d0c7202c4316865b079e1b443158425035606ec22b811b028200048ae85bd0b7606f40b885a9050d06f6035832907fe0aa42d38701128e1d8a0a0c01d0c7202c431683cf0da218ac0a086f2837702c41e7862b03764754990416d826a05b40cf41bb884a0fd41f682a08283034c33640b18fc202c207cccaf183a324c0fd8cd28163007431c80b10e8219343d140e78c521f02058c0b122a61e8a058c01d0c7202c4073826b0c6210943c9861b089621d43ed87a90b5629ec33e80f90cd9039e212874902e61d640de40b1803a18e4058864d0e821f843d140b181a6007431c8631084a19b433e85ad05221d6488680b114f601a400e863922b6152c18a923d01ce140a07cc26b084a007431c81ab089621d48b086eb13b60b5c26f87cb0af61b5c2fe82d081bf1c4c19d40b1827e04d43e4401da24e06ec3d080b1003a15d453a40b1991e00760dd87a1003900b63e1889321a10076a0f81bb0162456c3ce801d0f2e00b406f839122b6050410e40df853206ea016c0df0f6600b454e83fb10fa0e840e880f881bf32bc66e8cd3151a2ef427388888163507c0dd80df0f3a00743cb80b104e20b8c1c8814084e306ec3cb801d0f3a037c1bd40b199b6342c3d98a9d01620bec61c40df81be0e7c0dd879d003a17cc2129179221a0494151827105c605041fd81d103f22f220a0c39302810a8e0dd85f3084a4434092917901be0e7c3ce801d0f2e342c1fd81f919fd037e0dd879d003a037ca0f82a304e2087490481250722159422283a1040207e424344458efa29f210ec21d07230fec0e882f904010a8e0dd80df0be61e743cb82a286f70dec66c8391228a1c7a1c8c7bf18a61c3441f8a7886f733742388a8c85c714ac10e42998f3a00743cb8cdb04e309c438f82e311810a2e7498a27182909c66568c1b09ea2eea10eca8110c228f2058c1d1103500b654f81d117b50076a0f81bb0f3a0f1c2f9802d0b1606ac00e915b1c1202c418b821d23ea29a40d1816f22c24fec00085c0843b1e5c14583e5274102c60dd801d1c12456c27c860d0f3a0f1c01684470be60dd42a085630b8e087413892cd24124e8453680bd07c61004a198317016210cc14c80fb032a0e5c398940d11a6236c46187bb0bba2224243845303a20eb45bd429987220dec14c839391a6230c4448a9485332a5414c8e8286f728b41bd8a2e8723297c1bd8a5081630c5c5448cd9199e3064629871304060bdc81c401d83761e741e387970be600b4058854b01be1b7497e81b9062e0a2c7098a6901f6159400e428b878e111c2b882db05c245248a392470e5e1d8c1c881a1034604fc04a40df8fc206ea058c4f90c1a06ec3ce83c7005a111c3cb85f30b1606ac3f092fd24124e8409f813507c610041f4828b18ae06e418b8053017a458422280df016203ec0ca83970e620e4c2da940c8727336429b87c10726234a058c79d088e14bc31085d70aa6508c1cb815b0b6e17740e88bc501622e322eecc7106f630da2dbccd90a6e1c243f3839391861c64444941b18a1037e1e38c5722c20c5c145879d0dba111c2b28a890b6e18942e28a9b0bba177c06f86b30ec61cc4a0688d3118622243bd85e71521037e1e3844701be125413a84dd05ae06541c945df8e7e0c922eec75b0f9916de31085d728460e5c440801d803a293a029c447014e0b6c17086c300a516d646988c303a21ec229bcbb1107e2e1a27cc1bb0a6e0f1c0dd87970be600b42c581ab0fc248249d0813f026a0f8c1f283e918ae00942da84ed259a16dc0dc831714d213e40d180fb0b83188432486ff28461f642b045b7878e150410e831709f2336c0e88b8106f62e3a2dac1bb0fc21e741e387970be60a8a2b8c447045249e462b45639c120dd414585c5026a0722151c1b9062e342c15184f903a211c227cca8d14c20dec529447198aa) (q (ReplayFast.packedGroup 6 0x18942e385cb07fb2004438816b023e3ae21e5c5ef1b1250021c9c38b27bd0e363cb837980aa0c34273426d84da029c27787fa86bf02fc1abc1d1038a2d4a117c0850116040c3918870805f07340e1802f16a648d4093402f839602fc0e187a1040211dc20b83cb0f32509c27f835710a6220c18686f905321f740178313045e0eac110800320f10d5e3cc81df082e0f2ca13832d02c6179c23b845709ee104c29b432d86be064407a81cd178906461bc832d021a50c41ab8190865b2f141af844f06f206a421881910fc231841c68cf10c1e1e5c67b8769072633d44308421196a3204a0f8447078e33b42f288891182445c467832d0f12148c74183e327410e4e3ce8378871b0de41c6879d19e90e361bc835f089e06443f08c6108620e3465a83a1283e33b41aa82f518550e361bc835f03a202fc22781910be648f42a3875e86bf33241abc7a106f10a1e6558cd5199e059c2aa861309d24a94143433b880e119c19d8b9923c6210446787970f8d0cee0ec8acb03ba06c422791eb0bd61dd420384670f2e2f6421993f30d8e0cec18486590a090cee1e69092860f50c40f780f482c711dc2a140bf94760c1c8f58a89017e287419d832b0162058c52e40bf8a06073405f433b821a140c183833b286247aa19dc3071512073450e43078f42140a124c0a710e107e672b87a682532e340948b3903f2071c62941f98f4213da094c4f718d6183c0d4879718e61da40948ae3003a50c408687a118a61e744308c7107f60f1ca0f8c670aaa179444488c1119e20ec2af84e9187e17d4630412989ee07343d08c5281df2cac4628232815b1e7c27f830701de0c4c27b80ad06160c1c17384710a86349c1bc915f041d038609281f8815b488c185830707ba02b422b930b041d02b691183dd08ba02b41858307009e0384107930b225204a400e84570dba16f42dd875b0e9e18e412488ec859306b4352838d11fd03be1ab84fe81c3110c20b831d01de0d7a056c45d060e0cec67593a7275a4c549be835708b622fc070831309ee080408680ad059204c414785870bee115a164cf811efe097478840e186ae0c1c19d9315274e33ac18988eb059203821abc30b0a050cee18585030f3e0c2c183844305ce083c0d591270692457c07a8357039609841c9833b11220ff229bc00308d914b63198d4e8a5730fc3648c808a0f31cc42d8cf68a0b19e45e244fd8d9a2ce20b0c15f02c22eaa27ccfc5037e402a27ac21d07a1139e2338201038e049a26fc7dd2575127687b90e70966436a24cc40927e50d8626b8045092504365d0810d1686071c1b08c8e8007000c6e4448980062342243c00311c111de001858e81eb000c07a44738006388a238c0031bd111960018e1088af000c6eb4445800631a2202c0031a010ff60018bc287bf000c5cf43dd80062c1a1c9c00317150e460018c6486f7000c5a04379800633ca1b8c00319750cee0018bd4821b0cec0868aea8677000c64f81cd06750ca60868361065104360018c9f17421e84086436180061e8464f433b8f42323a194c21d191d0436194941f02190ca60018c9f028229d2086c003193e1e746508c9b0bca17cc3b387971946323c0d4910f188a108463a83290c2e188464e810d1182165c47e8de6821b233c08687bf1932322c1e385f48653000c64f8ca10bca50043128c990b2e0454297854709d2232464b885d07f90bfe7e381bf20190bf688093b9068908f67fa8fe3047a3f7a17cd03d05df430c11e907285c707640e18bb885a32d4c15bc1cd163d05062f9912902810aa63a586ec8547185c1ba429f83ba2cba14cc3e1263d0a1e3058555093909ee0018e0484e30b9c2a7828105063e0a133c0030dba1e742c74265856e0f7a12dc167222e20a427e421d800607ec282420180062daa0fdc79700a507ce5b38b4316da2d7c5ad8b6308ea126438990d108ca43b2029c79d00a504364578c9a80a7003c029810d001e014c7a281c70c1a1da42028277043a2f5c5d081fb03e62eac447820083e723d40f98b7f1792080c1d682fc83f72f5c2f581a704ee2f143d887e309d2232c5e488390bda154c0fd421d838e2f5c2198769034e101413b8ba117322dc42af88d311b6230c6ed87bb22460cbc229405396de014c5b341f3878e07ca029cb1f08662d0c5b6842110c22cf437c83c700a623d459783ad03e60bd41aa8b6283e7151419186e1078617140b7825a80a709dc5af86dd279643141d68b2e801f003c0298f4481bf4e7c25492d31c6a067a029c00f00a604342f785450c4a171c3ce91670cb211cc363821d03e6071c5eb8bc90fca17ac098855501bd087632c86c70a8a17bc31285c722ce10cc300879d080e12240f981c717ae2dfc3f285eb075a23049f988cf05ce0bbca0687bf021e2e643988bab01921872029c79d001e014c086c1c717b1014e007821d03e618343b48407034e071c5eb8b8d178a17ac0298bab07420c6c39c82010f7e14fc6ce88d311aa1c2c5e48825105a17b41bc8b7f046e0cf42748125053e20da029cb7f075a0f1c18480530a8e2efc44f8d6480a72f142748b7f075a0c245eb85eb0c1a1da40d380531182233c196883b281a2f242c6810d113e42e2029c30917ae1f9489188890d8e1c2c5e48323021a1c5c029421d83e6071c0eacb990abe236c3dd81d483e7071c5d0400f96ce) (ReplayFast.packedGroup 6 0x171430b8a6d0d8e1b5403f8adb0172042c51386af07821d742ef823b00521a841c483f1025a10bc0a78ab7038e2b320a7c40927e617ac2f28ab0825b2bec574871315e902e656d807f01aa040405c86a10052177c3ae87f501aa016203cc309001e2b6c4a080f901ea15142f7923d27ce035413786250c8217242e58295053a0e4c03c810113163ed403f8159160a03540968253029e07fc17f8344829f43047e4851d217504b606a82fc80f3003c07a85450c820a7414a85ef0c4a172c2e4830d06121f8456d8941142e042c0ea891911be50ac5ac801f02b201e40a7834323fa2be4102812d04aa430a102c25304a2229c78c81b31e5103e600780f50da61962074c2e316a5033617182d0815707340e18b4a808f03d40ec82b6801f0a1c3f08309061a519c02382870a8e1f84055800f06120c34173820501d206940d18119019a055a074c5470f3a04341cf83c70ec21d7427184e512823664122881f071a03e4074424599b2333c60c8713047508160078287079a068c0ad87970fc20c34122820507b109165dc8cdb0876184c06281c10dd22c8a102c2870f3a1f8479f8309103e003c14383cd0346056c3cb87e1048a184c0e38b6f0dd20812122c2e7050e011c2a38797001e0f340d1837d0f3a1f840558309163e0cec5ec83a70abe2eac469865b063a05bc4618a6b287a1f9424a86c70c8104c64a0806d09c5011e184800f01560a1c0ea832d061a09146678cc308ea1f845a98c7d1832011c3b788b519560884098825d021904c60988fe30f5641ea023c309001e02ac14381d5065a0c341228ccf0bc6330c23a87e116a631f460c8cd50aaa2ee412e810d026215bc4358829060a06940d1811902ae011c3d590451eca094485a430588760e7c1e38cab04423752122c2870fc202ac0dd835501560c14184800f050e075419682e7038e2efc5bf879d048a2f5c1cf833a86ab0c14184800f01560a1c0ea832d0fc22d6c597825d879a091627984750d7a42d47b2824504ba094483d90db258e4112182c2870fc202ac0dd830905ce0c3400780ab050e1f8410e83fd1282125c30b9401065a04341bc881f080e0c1491e811b0be2123c3d5878b034a05cc1cf838d06aa3cd2182c81f021a100c2978413073e114c1aa884110c603a458f8b3d0c26031418240e9838e2dfc5cc8bd701d21e545ec4413834a068c08c8157008e289c1ecc3d916fd101e18482e7061a003c05582870fc207941fec21d0c2e5004196810d06f20ff48db879d116a0e343cb87610376071c06a8475068a164c85b43fd821a0de440f8e93091e1eac3c581a502e60e7c3ce838d1e6a03e6086840308a6210c46180f8871b2db459e86f91bfe2d8a1bcd3ff177d0a1e1868277890e449c27341e5a31a4d5400c800d0346067c1e6815683ab151432083cb0216237c9fb413798fa2ee40f28cd4815702ac0a48487026e050c184830d03aa087463e827719a9075e5dc861303ad09de5dc8797078e079666d854d1955075e1968b5318fa2ee466d8cd5034e17a4274876903ad07560558137032e052424386170aae03f209bc00f0156052424381a302b6050c184830d026e14bc2a28797065a04340f2842f04ee07545ec427784ee185410286e928b909de0e38b6e840b1e2446c81c70fda154459e41e599b631f45dc86e90c2213a406287eb0aa104de0558149090e0c243cb8143061a48fc10e879d19b204dc32086c71772336c5a98c7d082a1ba42f5846c826f0cb45dc8cd519b6081463e40ab801e069405585ed079a121a055c137001e069413b81e5015509de2bf8486826f0a1c09b8011001a09dc00781a5033e0f1c0bf875d1dd90a1e2f68276826f04dc13bc487001e3a0209bc00f034a04dc0f2c5c50a2d04dea008dcf001e3a04007819f02421b8408285cd100200940b78557034a0e7c231830d043a031e3cb8083821a2ee4018ccdb19561a2466a402d983a1ce4605400f86f21e741c683790202041c048808b010a116c4008871001e01f42f685590b0616043ae8725034212441fe8658801f0404083837908b62004438838d0122000402a808b06120c340f281370336046400793f7052a0a741e587d509be113432d87f9043a0d0c0638bb8801f0de4080810708b6200443881e5026e0494048805501160c241868659091e003c32d821d19b2089c6628cc700623232007c09106f20404083845b100221c40f28119023a04dc1c6805504ee00b4041800e81f3043444481ba805b0404083837908b6200443881e502320c24186838d0116024432c848f023a04dc092805519b203e401680838c2e1982016c65901be1084661834119aa020c01641e58202041c1bc845b100221c40d6838d00aa0c2418684130cb2101c0d0816b023e11340f2894f02020de40838091061a0c2402a838d0826196420381a10116116c400867d10e205ac10e828719b1116e2df92dc850f10842f38287198510865d88ccd18f6331c2a68ca6850f1d9c5dc81a9050d101e04883cd078e1d5c3b08199082e08749698406882f1d6491e441386f2041c1c6810101220154045808506120c349fb83cb0fba137c8c483fd03420f1ca0b8407079a0872203ccc3018e2ed41a28bb1174e020c5de43fd853a0a54048800102020c2418684070b7e170c1fe4407853a0a54048800106f204040838309061a))))) (q (q (q (ReplayFast.packedGroup 6 0x30e00a837100060f7402a83a501c102b6093800303fe0f7202ac00307ba08ec00183dd01e60432001c003079e030c00183cf00aa02b427340c5812212ac23040ad80060c4c1e6810d079e049c00a8371115a13dc17a80ad225607aa02ac01506e213fc02a8003079e0f34243831309120884832405580aa03143b78404818b058c062812708120154244801527d650ac00189cf0626119c27f821f0ece0e7c1b883cd021a121c18d81d304ca13e202ac05500060054095861b05521d043eb412b802a0dc42338437043e000c1cf840502560f3c1e6810d055e0c6c1bb882b118602b202ac21f00060e7c00a837103be01542028303025700541b8816708cd015602a876e818b0f3c001405580060f3c0ef8163024e102400a83710872000c1cf84e7224e22b408684f7015a23343dd845305ea0c4a001c055018a000c13b80be8007000c3cc827b08cd031602a84e7018a449c08640c580aa049c0b184090ece00541b8842d00060c6c1d080c50402038427b80ad1182231c46688270f7607ac21184ff0896119c0d4883504c209e412d870b0e261014526828e81c3058c00a83711c7210940db80e1051d03160d884e680ab1e64001c055080a000c00e820e80070b5c0b18055080a00541b881df08721da43df88d30fbe230c00184ff277e076c8de810d082a080427b831b034e17ac4cb91230f5a09f423381b506721a2202ac47700aa1e8a056c1631112507c147405583be000c27f805508ce185400a837108724efc056844303b6509c8de83e5018a230488b88cf0f121b8c9e282dd017a37d4384815b06b103160b182010bd6043423b87f32246222422b870b051e23d41f7867d0785015600184ff017e119c0e88127015a110c1fa820e8007000c06284668007000c02a84f705d20c4a02ac00300aa077c2af88d308ee0b9c3d18163052a0fb434383b90401015605f82f10625000e0ef800308ce185402a8297041e13dc058d127016101560ef8615055a00541b89429052e235c46c84f7102e1fb400782bd0e1203541b6909880070ab4001401580aa0f7411d8055244a02fc0b18165021a103c243876707ba091422088530f3200541fa84f703be13fc100843d034e04ac2f580d50006157c46987df1186376c0da899722460a0c197909882cb01541ee823b00aa0f74079c467038600bc8af820080ab01540799127041d03ce893846709ce028488988530f3213fc17384f71156077a02ac10d02ca058c24387670572507c14785e511122304079805522b622d42338191080a06a445740f382c6507c14788891182205488b84af024e103c3b3824509ee0bf42248467035210c407984ff05d6098c0628551057620d2079c467086213dc0b1941f051e17942078477048a17d422b80f306250bf625782d788ee1e8a15cc10d02ca058c2078767090e091410081a70bd6139c4298799002a13dc0ef84ff01aa000c21e855f11a61f7c4618ddb132e448c199832f036a0a0c84c416582ca1e640ef820f02ca02fc25780b1015a0f4c27b416582ca02fa157c127040208740e183dc848b09141e2823a84f70744093416582ca09ea122c3c707b901e65608079048a3d9a155d1872311039e5bf8c39185e039c61b426985b622c416f40a18f420056185853306e60aac1e2801504d20f74050820084d31644238903c8143070c233401585ae0c2c221839f08be0f9415c8401237a0fd40b180150e620aac3a387430e92164408681df08ce119421f87c111a6080446188890ece0abc3ef8477055a17ac8918997065e0ce419b870f0e22115c3d681b511ea1ae4050827d04d21944222839104260d0c256807d09363f7216bc2ab08e50b4637283d504821b6a149c2031bd508a60868b7f04062e3200ac3c50616111c1fa80150f42080200ad427083a00543d08542802b00543d0879903bd00563d0830b002a509c1f2844707c60e5c0ad93c5017a0b4414982291172119c38481c30fce0f7446188ff111221c40ce828e85a30aac086427184e2357200ac30b088e0fd4155942707c610641ca839705ae22dc16888f50f420bf44828313002a0f7417f820307623f6c095820085ff0f7c0e1837a85fb23fc438810885a31e8416842e3865a2fb43648c3685a30c2ca13841d08321b7422b82ab088e0f8c1ca82d7116e11c482842b9888e4f8215bcfa121d21404868429da00240f40c58f328423107c007898704220d941504295801e450a143c0910a8e044a12ed3a316fd09563618512848b12e47b6423da09a3aac6f68f4080f3131421a400f80f2121c20f800f061a10ac07a823b824e07fe0e6846683ab166c5fe407983fe01e2055c0ab03aa2c5a102c54522cd07fe18687e1019907560ec8bb082b30d0466d40e9a18e062480d4047808e03a20aac5bd265904b69fb865881f308f40c782f880f3003c07a80790536196203cc00f01ea15141e580f9001e03d42a285ef0fc20c2403c8bf1247a18943208adb160a1d6c3aa87610b8a0a7409686ad02aa0e641dd849325ce11aa0aac1790b5e04c411c814fa0fa42242ca90048263432c15c90b8825b135c085813102a902e64528aed15d101e600780f50a8a17bc9f3830d0612003c07a854500f22be42f787e1247a2c14206807f838e2b2a03cc00f01ea500400780f506120354137807901f215143f0830d05ce) (ReplayFast.packedGroup 6 0xc3d0800301ea50040ef80f500fe2ad48ad8ae300060c1c0868369024a2be48a9817d0866151453686c715b60eb4093845280ff01fc57c41df95f2077c03f8ab483bf2be407a915b15c60bd456d41cba44202fa0b2c0551615049e421880f104a0f6a07fcf51061e427207dd0a9213a0c3484f40eb8c2e3b3205cc1df0a21018e0b2812700c6000c2a081cb01e9018e001812701b203ec03180931c26049c05c80fa8183030407580db863243f2060cfd51f6216547e6406381f6018c09380b981b2365405c8b350c760bec060837b02be3ec205cc2e701b20594093879701f60a7c178837d04d60bec1ac80b900ca055403040b9824e059406c82e701261c142c484fb0f7a0a8405c875b00760cf421280ff01b50df613592850942127c38282a1054a0f848c0914a86b303ec09380d905ce0f4414f82f104d630f4049931700d2505a17dcadb05f62be20e5c1cb06f50b068be835882cb0df40b280fb85ce03ea0b2cf59053e049c8ad91c4817302e40b282fb0581059605c816518160e94600416595da05921bec0d9024e02621bdcbb905f62dfa073c0e702190de614f82a509a60bc21abcfcb1f9a0c347e840c186ae03045dc435785f603045bf43419f3a0c347d042f79dda3a8c45142f3803a18e2178c0d905e60d02176c2ed187e0bdc5fe42ed85da0bc45f6412780061e84093429f853e0bec17b8c52853f104460c4127824e0a7c0a0c1410005049e14b8141024d0a7e17d829e852f0d5c14b81dd163d0dde776800286eb237c24842a38546000a1b9c37500050dc62a3800284f30a1c13c41678c2615540b385b10b322b121aac6170bda155c77685810ce21d743a782450ad20d521b2c61928010d8642b916686ab124496a87ff04890ca63b2943c85231bd444a86aa80a3111c02841d1879e00c2009c1af035a004a018c355052200c458f81d116a508be1178b0c85230d5401881dd052d00c601880be850b4ec47ce422f9442074459441f3838a071c523419b808a123c0ccc5ed1b9d00c600183c700aa0d541e6803103f60e7c041413d865a07cc0868c530fc6333a018c0550122000c0cc8133027a0244001819b0c2e02140cc81070206463c9dd924f11320a443ac872b045e00c4194413d8332505a062c41f054d00c60cc8003012204cc081810710e200c4045808506aa0a442d680c5045e0ae495a8633027a086414281cf016a30620e7c1c7039d0a168198f9509f205640e38b391a3e0a140df90088267185c0aa8133082d0ca61a282a901aa2dc485642b9903207f2018c35500060ae4a00861700622ee41e683048063000ca0086170c320d541cf83c7079a13d40188328825b04b4184435fa80217142f783090cb21dfc4cd42b985720d541af42b980060d540cd80bf06c20e7c1e383cd05710d8605f800306aa06640cd839f078e0f341b2879d0bf60d821b2d1390c764b4c2d88fa101ba3f3215cc7970a820a8c15c863b0f3a0d840e881c5167e2d143448b5686c32c7c0ee8bb317762e9c3218b9c86ab000c1a1c19b24110d0660c826184c202fa19ec5850aae4a64410433b865e4fba19cc4b108fd02062588080866f130c1a143338a7a0d0a197c53106850c562608342862712f41a1431189760d0a187c4b706850c3625a8342861713141a142bf8c260afa13fc27f21cd0c262a283ca83f7113c0fd4305889e08720a0c0d902810c0e00782a4801307fc00442ff8b42195a17ec66706c10afe21e82be85af003423442c1875e0ea45ff40b9914a02e456b42bd8be6482402088bc85774b4c76e811a857305546b642b18cce2392157c1cd19a90aa6187800f06290a5e5a981c517710a563d0854701221d840d1831102320644143800f0dba0c3c14a8227844e0cb214ac54700922064085428f8a8e02440d1831100f213942be8726850319a44f2427fa02e1654882427d8a82000a0bac11902ea1d24914427b8a720d0a13cd197143e2b3c2bb872d09221ffc8904075800619d40258075249e131c34f917104ef470c91e426d8bde000a132c00304c71a7c03a861722e1098617d82f118f9002e880800b21cd096e40c82de848b06940c380f4823b0474090823a82f735f40bd423b833e05ea11bc5d10b9a16742cf839c846713c405281088023004400c809683173d440c5900684430d140af8520841f007c00c80d68237046c272834284032ee40af8cd483ff17c400141ed8b9a15743e441eb808601a4969861703d6107c04a809728022594012879d04d907ae2558633058100e601c81eb1f0a0a047d141eb84fe0a0c82541df89a60a920edc1e7135501e6271807883a73a4c1a141b588ea0d0a0d8c7a10005069e2ab8ee883231e74001417b830603d20b2c3ab1911036e7f5904d20e208dc06d4163976a070c5a7412b8c96000a056d23d000500561c38071046602b400a925b1aea1a7c03cc079068503ce0aa800281c3189400140ad802a0e1c056838f0187185c00140ad870e01c40cc812102e90056955801500ab1e5c0014015a4b601542718015070e087c0ad839f19c632c41818ce880ab0e1c0cc8178802b496c1c384b102f601e2001c0ad089e07b402a80c309ee102c00a837108ce02b400183dd074a0c6c19582b1051e070c100915f083617e4886832d024a506c463882708e20cf2061c00307ba119c06181c30401)) (q (ReplayFast.packedGroup 6 0x1e742148867058a0b3440c83ff0faa047c0cf4017802e00b4001854508b617bc0d882a90eaa23d43b081a500a21874024850e80a3000c2a285ef247a006c18281b106ca013660c8cab021a0e8c041402d800606c408081d101160214154812d1ae21d543ad861d078601f417b4017800617bc2a2923d00360c140aa81b1001e005c08083b5011602147da82a90c8204b46b886c710e201f419188a306be0784385870719b21ddc463882718a630640f4810c802f000c2f78545247a006c1828365036201e4927939f0712068c1cf82a90102020a004c1b1000603d40168009002e01340288547020e041415488b5060a014c04e80a7249e0202053c1d324aa079a04ec0030f3a0b42040c86925924e7c89f4053801a12a40e98049078e0912028c00308b6013400b81b1001e0f1c3ce82a90852014408080c90196067419e4051888e042c0fe809110e20004164404d836201441548017088e000c22d83c70eaa386c1eb88ff00a6042c45a8245009a2064024943c80a70404124404d801e000c3ce86dd078e111c3aa88ff021622d4122820d10320c140a3804c80a3005c00181b1001e151c08381050eaa0aa42238797116a0f1c029924703460f5c17286ad0f3a10a416880011dca0e2a00bc0030362003c17385f3283e014400b86a322a64e84904813907c60f8420083e5027e0f1c15486dd18ae0ab440c80250f2e22d4085809d0416151c8d485cd09de49443aa81330eb60b9419282d1022a14141718507043e08ac01483ad035210c43b486150c9e43242298841108a233c0fa880b0f121e1c12f86b70dfa1a041988203040e084a00bc0510006507c00b8547023601e4325810b24124a8c09f876c802f000c2f981ab036215b408d81d3020a493c9d082a907c60f841f283e905ca4ad496480170c2e08dc7db405180060404083808b010a4e8409c845b004a0f940534009805a03d40048085020e0404001800f02aa116c028887103ee0722028c3bf063a029c0fe83ed07ca35640ca8c94801303d401683bf00060c1c0d18245224205cc0b7805101024aac8e581f7028a003c03c82670d2609d400480f1065204ca040c245001e000c2a3939f04ce0644078813280a30efc00181a302e644840d880810a8e287c9cf81d30eaa01441544081877e06c404080790552111c3aa91a681030efc0d1816f048a05140b9912103b650f40b48494809b0b44099402d805a000c07a80c7009a151c082800324124e841f2840107c2454ca0f87ab06860e7c0d882a90f2e1d8400786dd05ce04f40e983fb05a21414283924f085a0b943718453222250a2026c0f5000600b40638343060e17cc1cf81b1001e0b9c06c923d02aa189430c81b902fe1e743b0875d0eae0aa436e811b00f248ec156848f092a098c327863322e20134039819f024a02041fd82d10a0a0b8c08a8507085a1a240be8453063631ac14988428103441c23e81970cf61aac44a889d0dea0e6c11280811e8d065e23e8f77211641642a4901e818f00b400180f5018e065c3cb80030a8e48f42f885d902aa02441cf81b1001e0b9c36e80f103ca1d84272885708fa30643d98499186d065e001879d018e00b407a876100060a0407ec61706aa155c0cb80fc850306c4018800f0dba0a04078813c850306c4018800f0dba123c246800d0c66462407881e7a1fe43a41898f6e83cb185c942838f00c1031e01680f500060e7c0d883cd09ea031a0edc389021505fe477878b0ec2046a0b4c6332546042a09ecf6f21ba0cdc87f41338f5604667b790dd061e43a2078c00f067d00b600180f5005a03c414a828e81e303c4001861703620aa408c923f02aa04cc09e875503ca169a09ec2450f56046a08cc0f100061e7430b81b10552041c0d1824502e2046407782c7250a0b04161838f0c7e18cc15986930ec6173c2e8834d0e5d04660018107048a003c3ce86dd027a0a0408c833f1de904f6083800f0dba0d6408cc1b10e2903c6001861703620aa432586d10a8e041c08281a3048a4e840b8813f07c20f9401282b90b9a13bc1c780f105c900b600780f50006064436e81b1055204640808107012202143cb815508b607f4438837b027a3ed49698139005a00ec0b482d121f2127425f90dc82d31b741ec82cf093a094c8624139826a4822016c00f0006041c3cb813d012202140aa81b10552040422d81fd06f6064436e813925e600b40fd83630eb60f6416788ec805b003c09e81b119b20b44016413da62a4e5c0ed9394805b4b4c36e813d06c61d6c3a788ed005904e604892d303620aa40808003020e116c0fe8871010a003c0b48139060a04f466c411981ea06440d880030552003c0d1824511de04640bf881900e601c408585470f2e0e341ad81e7056249443e8837d03f63a7c45941e78ec6079c248821905150d6e122875b0afa0d6c145ca2707b20a2a1c6c30702864e841f083e505ca491c8a3914915921e021bec00f0dba06c414582d10eaa3bd4016d107005a305a1bdc02b00fa066a1acc8eb067f0b44167c3590a0904ce001845b0202024404581fd0cfa04ca078c2cf067e1ea407886ee86b3071c27e433d8346091408d81190f090c6691e812885f706c415442f183620332168c1b1001e0a8662985db0659077e015811282cb3fdc0c790c4824f0b4429a852680ff059400187a10396) (q (ReplayFast.packedGroup 6 0x2412f8027036200cc02b918f249e12ac44c80ff03c611e4152825d18322ff45f68f7b05d6347a019c02704be0244004820d03be089c048800903c62282013c1b10116024412f8035056a0b24a0f805703a20024013909f057e424c7df8305016e041c01940b781f642a405b9197054a40cc144825317c5009e045809104be00d415a82c9283e081c0a58451026633542d88026829707440488009015202dc8cb827904e20a941828c528267114460c8cd504b204ca01ac09103a2097c01580a9036200d2054d0b9216a0c3486181f1218a3c7c19640358122097c0158009006a03ec22880a90296436a054c09104be00ac0048035058a03ea01ac09104be00ac164808b00ae00240138107006a02a4162c45105890b2612f81d10122002410681df058e06c416142c7a17242f425990b4858700240ef82c308a207cc86c82c5999e06d419642c3a13e428c259909c85830b0486c90d11302436a160c2c121ca0c3487b42c1896612fc87342bf8122146215ac2b50aae06540cc414b84b23062001c14b000503fe07f8002802f005c00142bd8632000a15cc37b0005003e007800281fb03f400142b59dfe000a159c36100050186030800283330664001419b8336000a157d2f3000503ae075800285570d94001427984f2000a14ac2bd00050a4e8b38002851f4bc4001428d9146000a096c12d00050a2e20b8002850f11640014281860e000a13bc309000509d613b800284d7116c0014263850e000a12fd40100050816102800284b715b400142558ae6000a00dc01b000509463208002849b159c001424986ba000a120c3f7000508fe3b58002846f4e840014233a74a000a118c7e1000508969048002843f48fc0014213a46e000a106c6e10005082e8b58002840f17b400141fd8c32000a0fdc79b000507d631180028277188400141158be6000a013c00301160244a00800925d207c401390ab1f22045484d4027800602440f880090f42022c02b8451004e14646d482a50072314a013c003012207c400487a101164ba466780270fa200e46278be3036a092c8214027800602440f89251001207443d0808b25d202140038807054a0a6414686b50f2e1bec013813b0d1e056486a907f21ea0dbc3e141f3865e0cb20f8c1e3257507ae00180910116006ca00812d0ea607ea0f4c1a103a2067a0f2d09d066e3d420f1c1910fb9044635f823280df01bc08841e180061a642f781e304aa00a20edc691249e0d9c16f41d380061514004811309ae0c220e4c231000504063ca800280bb000c3f08c530a8a0cb42a380090202040c06580c92412454c9d0805d0bb61b741f083e50ada0aac08c410180061f846298545065a151c00481c92412454c9d080410bb61b741f083e505c2040492684908393002408441ab845e07cc51681dd1771067603492f48183030405f419789c2074a0c6c5a30005060e34b817fa312002403483ea82df05fc819816f08dd05fe12682570dbd05f63b081f100a608fc12b8241061e41ba0b7c23904a23cea0b4c2d9021d058e00480450225057e8cc86aa82ab06546c6414b814a45aa063c0c7017d051e14b80be828b13a417482be8277107c153829917f201aa09cc26b0e3a0b6a09ac00904b504ce2d890e6825f424c3ab809e823f0a7c05f41158a020cb2031c063017d042e87c90dd096643a2080c10109b2041e9288002820b151400141018dee0dc406c40ff895618cc00481eb272903c6004811281b3437487f830d21d1031e199832c813b4384876830f1ee5020686c8f69061e4392029c0ff213d005e3118626801f2f3c00787a1055d003e582941f160a1e746818cf90bca0c1c08687130be6443c635840b00121de4464885d050e179400d832d0d9206d419d4009801e005c0048053039a2f3a029c0170362003c66a404982c607340ec8b1a801f06c400480cd036201240078c530322000c30b85f30102500436e9235021a06e430140498322015400186170012003c1738053280248d402481cd17ad01260248bd90a0e10c406c4049886603640e68504805f454c36e402d983207345bf4017805a005c024802f001101466be80730305012600b81ef00a5005e17d8009005a06440e6815f0b16014c024808100a201540048181001e1b74296801706fe0da415a918102020f841f2814b25ca0b92028c0030b16002404e80510a8e40649cf85b121d101460c090191ede064c0c690c51fee1d8409d8050813b000c2c5920911024062040c0030d8e196416840178006003c36e852d0a8a0ad400b4049821a06c4004802d03220f24024812f0011014e1788008809306c4667402d80a6012458f87750102002400782e7005a027428280c70866036608688130659031e02a8bd8813b000c2f9854527ce2f640018369024a003c3ba802d02fa162c00482e7086604a408683af08a6210c32c880f104a1b1c1ed8b7e810301240404083a46a000a040c003246a2c7a029c19117ad01464718078809300240d881d91771005e95d84a700f1002603f8009002e014402480030a8a116c2f780910116143c9fb864080a3003c353404983620aa40018545021623d40658514805b06c45dc4017800600242f78545247a06c400b809105ae0aa40168369026a2064433402d8006005ca0085c90b9602442f78545247a0b5c0d882a9001e) (ReplayFast.packedGroup 6 0x1f740198245276601cc08d803b0eaa129c9aa828a80e700042a5403380021d842a580790236023c72b400183221b1c000809503ea01cc0458033016201ec3b0804d0776029a03dc191275e0254363800900f604ec0198111002e022c05280b10ac200040fa8073048a15e405740b1812a1b1c004807b006600040c881f500e6037c72b80af89be065a019c6c7001201ec04a808b014a064436e82310fba06c4019810300ca05dc06f8d1b015e0bfc0f68043042207c4322876301ee46cc05a40af812a022c01986c7001201ec0528177000206440fa807301d62de2052c13b003e04841b5801681170254045803301ea064436e823105e1022e0008191012a07d4039813b0d8e002403d86dd04624ebc0888017023a022c2b0823b014a15e43318196814b08ec47281970eaa06c40cb8761034603d431780e50091022e0008191012a07d403986c7001201ec06f85ad1cae1d540cb40738d8e002403d86dd04621f7425584a72312044406f800d00e616740bd81a3033e0f340454095832200243ee88a1012a07c4160409582c6495201ac639018e00d2040d1b7091a00ac247863307ce01e201dc08100763d942598f66811f087c2e982ba811314140e682a080cf0c3c7b840418362002401fc3170162051a01ec761048900ee0408311062a4342013c1b10186009c0578141017d00de11180be802700dc00980a4806f00dc0e880651bea01a404480670ebe00ec07d90e680771a8c1ab90b9202241f409b81bf048e2dd2009c1d10186009c009808f008601043af803b1fda40f4112803d21724a143518f9905de06cc51080dd22723f1a01ed0c3250e42e201dc1d1002601040d08225011e1d7c02180c3004e060401d92850b4a4a1c01e803f012a04948418239164e0dbc882412583663ea204ac2531046113c11781dd23b500fe04a82531ff23f8c1b7803e812b3ff47f2836f047200fe5228b75038a2c9a01ec2251f0e3f7c81381b3209e415c123836f164d00ee021904700823fc4047875f007a00ec04a803f03663e8204ac23920f900fe02082250186009c0d8822e807b0104112808f008600dc061802721ce0d040c08ff1208e06cc129822f089e208a009c0c3004e025426784d9007e439c01b90d1030207440ca90b90186009c04a86551fe200f4009907d0cfe091c0928209208e1aac44b889b22ca20cc19c856b21da4cdc19583b706de1d3c87741258caa057a009c1950186009c04a817303a242e47f88655002645f4595898b0cee18cc092904704a6057c8e8412583a200dc85c8eb7024a030c0139395043614348de841f035609640c88763213e0d2c8c5403f806e030c013809509b2133c0e881a1007e4dd409f8133026a42e2099c0c3004e04cc04a413f827e434c32e90f2827f195432990d6826b41f4873867f048e40441488854807f030c0138095099e136409a90e7099e00dc0e88181026642e42d690d1026e00fc417874f21d904de19a9010826b133c8234133837a156a092c0c3004e081c10f85570ffa1ffc1578155012900de0618027006e087c3fe931a806f011401b8675047e09d201bc0c3004e042c82380c3004e042c0e890b905fa030c013810b008a060487381251fe20654030901101e6135498d888d00ce3e84876803720f90496061802702160bf48738253008a074409291d114b6464c180410b808a01a4265809481fb26741b6836f203903ee3aa85ac81df09ec05f40df8186081c0d34037806e0db441740af852e030c01380be814b030c013812b012306c40a3407d80120c5a02dc04d0186009c03e924f0012024495a805b231208c48a9816d283e078c12d8233044a04f4150813f05c604d434180858a56321a03ec0090109016e048804d0186009c3af80092312078c03e859f00b604241fc80af014a005a02dc009113203241fc805b002d024602680c3004e002492791890c66078c10d821702120a6409c88de80fb006c00481e901221eac09e82a50362064403e4091803601340f481a30012050c0a480fd113e0c140d88055026d022e06f8157018604742d54085843e077c08d404d8322006c0cb9197009a09140d188e525aa4ecc31981e706060b8c3b8921d01dd013600d8197232e002402681f9010a029c0f3878b091646943ee91b30dae04243e986c107c20b7446f40858012465c36382a4809b06c400d86dd03ce013403ec2cf0541013600d8197283e096a00dc0850122009c2e280c3095200cc026801b00fa0b0412d8143033501f6042804d0122006c0198027018612a42e281d1011606c497482c7101a0b0a02bc1cf16e1013602b80090066043c02680c9010a024401380c3095207f42dd85c5048201f405b81b10e760c140ac40b7a20243ec4c090ea80fb015c0048033021e01340648027018607f42dd85c503a206c43aa875b00da1cec1468305032a0e6409b4057801200cc087804d0192028c0428091004e030c25481fd011604b40ef81b103220b040f8810b03ae030c0048305018a0b3a026c1b110e2009c06181fd0b761714048808b010a015c096832300fa160c39481eb0099015e43880090066043c05e802701861714048808b010a0ae402b821d03ee29640cc816b016e2d9c58f86f902ce2d8a05bc32d037606d41424057895233540f980358b624392019c13b004f0744048808b010a)))) (q (q (ReplayFast.packedGroup 6 0x9c7338019001a01540528081009600d4019844700c5029610b85b9042901561e683c106a6015418b8063006901566f88f928097000415482610069009e00c924f004e4b4c50c4027800200649278a19004e026200cd24f250e1a4435a86690102245a006cbf10002025c9278a19001a08fc6cc81b1029a019c7c9400d801a0064128404984da02b200cc097249e0ef4077823c801b025c927800d0a160292006c097249e00340528097249e301400c823f0096288c2ff84d306ee0e2401b847a803300642848097249e049c05d82a50092227c16f80c31a7e384c249404998860bb405f4019a49e025c319867506ce310c16f81b104c1003600686350d2e0154377400da56a003400c92c90186493c04b81270926012469f88f91a71029650980a52151025e034810b0996011405180968077137401d40a7830a005452a40a59ea20c2c851405b8146016c04840318236136c0d88497002600c495587f68147002413180008037006c04ec027011f0bcc048406780ce081c1e687530706448426a80e080cf0e0c0a483cd00cd003e0078638811342f485c851b218d02160d8807a810300240d8831722b6051a036d15b1f2500e601c80f500da4a2c0d8801103221d840428115015a022486281890326020480c88811edd021601c80f50362011a040c18f001205947f38451054100be01781c8807300e4004826280db00e40d8800904c603d4118804680cf00040d2804514b5017640280e080b704ac179404d82c232e40ae8bce809313ac2768029094a0092015c0990003000402680110102012478b8001002e011402684910ce21e9402484270462004400d80f5007200ac02d8981011243e202dc08921fd00ae0008017008a013424886710f4a0124213802b0462006c07a92d3011243a2024c011009a005c00d80f500564b4c0d8804901560cbc87240579062070c1a2404d801200440008017008a04b4128810f003606c403f80cd002e006c03f801103620644155802b25a600e4000823106d24544439808b016d00f622382688073005c01580391102005c00d807f005606c43aa876100f6005c00d8001008a4b941cc802b25a20024098809f029e114407e8caa8073000400b82fd104200e42e2875b253100e6000801704be2082017c55702a100ae00b8001018600bc12f802a805f004410f4017802203c2000c01104ee00041134011807200440828371002e01142488055228d005e00b8011005e02941b881e7020a00240848039232e0a940c882e315ee286201cc03d0072005e00b8010807b00bc0084033a49e04e2017c3710305005e1b88106802300f400880170066023c03f810506e2465c0d88009019a08c4017828918a607345c6403d802e00cc008803986e20414026807f036200e401780cc80670dc40bf4017802e1a741b8924f020a078c3198011009a00e424688e509220924022803280730dc4082804d00fe06c401e80d8802f002400b80390206397a01cc011002e0ab401c807f020a078c3198371001204241ba805c807304140f1863303620dc40048181009a006c1f984a50212016c14088df01ae1244051813d006a031402b809d02020a8200bc105002206c41b88009002e060402683f3094a016c1409467020a002400d810906e201341f984a500b603240fb83cd0489005e08281e30c6600440d8837100fe005c08180390196032402e848d0baa033202ec1b106e204f401ec0cd22a6029a01cc103020a078c31981b106e231f401c813d03b22cf41189153010900e6082837106e9005e08281e300220cb400482df17fa00e4641874500120b7c0088bfd020a0dc400480b5232e005a01cc10506e200242d880b5232e0adc00bc0ff142600d2008c10500221a4c34881b106e2002400b810310420b7c00d807f1cbe31f45fe83b30ec202a200bc01100aa1a4c348810506e2002400b8225046e0ac41f083e500ce05f416e81d4802f04ec0d8801100aa002408480bd020a1a4431e8633065a0dc429780390196032400384f1002e154c01e805d1772336c5a981a9087e13a430887690bd220dc3f38865038214a40ad85b101f6335201ec8e500790176004837100ba1a4c348817d165d0176349869106e200240e3817d16fd00e646f92e900ce05641a281c71061004602a803900120dc435a8667002204249a3806d00b902760d88105065a14bc5dc8cdb18fa314c0a28c1880bb019c0be81d480230dc435a86650012201c3348667250e0dc408281f10362002400d807f002201747c782890251017614a80cc807300e4004837103b61ad433388070cca017400482df02122cac22382e107ca08dc0d8801b012901761b8810503e206440d880090206032c0648053013a046416782e30baa0bd44458c710e26029c140810c807300241b881db0362041401c8103032207c435a8667100e0a8408c403983620dc402e8b530012076c16f92c703620dc4082832d001207c41528c53032202cc01c85db1f5e14947be40af836200b2033d0eb00ce437a053c105011208c406640a5820a0dc40004095819a01fa047c10506e20132045c159039a0d12024c5b1009101ee0078048803f007c14a4073a1523d44189909e806b07948544033877608ea017c231005d0006039803303221f742558001006603cc3d282c10eaa072401a40338322) (ReplayFast.packedGroup 6 0x8c490a81b9021a41241148203039a314a006c00721e2028c03f81fb001a02841108057202622041a4400d82f2013480940078362001c0068013022a08c40dc8009016a028c016807e8027028c04a400d814601fc04180cc800f00340d880a300fe0004043822d1662001c03d808b221216548108881070e3fec0c790ce801b0034595869d0362028c03f817904fe01ea006c0a1014601fc03d800300260034016401384564ac48d9827e801b028c03f80cd022a485408683b10a36433a005c011001206740374005802203cc3ab81c88007004400290150022002c001818921790016001800b0022003400780052179003e000808d010e028c008922901860a1c0ba802e801b003400940058022063c7f94003801602bc3b080110eae000c82680f30392002c004866b002a036c04240038eae0004008876100f2021c3de84db001a003c6cc85ff013619d41a38083000a008422a80f30146000c07b40059b32215c1a7800909a60a9c035820f0009004e0088f68801f000400881af035a23746994003851a0c840018494801b01dc00b400b814601fa002c0090022043a001c0050006002c13e80790076199c0d886b1001a006401d807d10ae245a006c0030362002c002827d00f200ec00687610e42004c007826f01aa0b2c57b80e2801f01f414f88571d0d00360058005000609f401d848500f202fc390877309d6006c00787610019003e13680c301f61e3c11a807111ed003600d80050006002c13e803b00f2199c05f86b10032215c006807f0012063400e818700f21d5475e81310eb6003c0a98d7d1d3e4d3c28f401d80463af400e818a8047029c12b824b1e650076125829c80370014001800b04fa00ec03c8667017e1ac400c88570012008a009c255001706c400680010395001e0fe8790800b00340158003003a001c26d8481000a002c0098009003e246a009c00d05e201fa005c00d0056000c00e800501a200dc12a80d500b23f3a003c00d00250016003800d003600140048099003a00ca003c003000a001c0068009003a02643de930f004a13441284007800a117403e800d000a002422e806c800b00d400082a3004e003400e826b000e12040d8801304da00140148512800b00d4013825f0b92003400e80f3000e00fc03f88f511ba12040d88003002600140bc83d1063e048c2ff8351016a00c416a8fb5007a002a018c0b501e60c7c09187d505a63ed4018803d809a093c8034005873e03cc22383c1000a02d400a838102a6003c09785af049e09fa014c00d00fe1d8c0c8803d1c19001e006807f004e06c40098007005200f46cc40298eae11e2003c03f006a003403f801d010e001c01384830362000c00984cd22fa1a74958802900be09bc0748041206642a41298088808309b415e82f50402146c808403f807e009c01a88f511ba111c0028483001a007400981e1016900fe013803511ea2374006801d010e350c0d88013007e05a4002403f801a01fc23c83d1007b07bc0664005800a36645258856806b06c401380450006003400e8099261e024c986848305be019407680490c7600f401a809e807b0b7c31d80c1006b00f4564403184fe0212013c003001a004c00e84db001a00aa009c01d0036004a00ec01104fa026200dc4d70055004e14985c706e600aa006c003003a09f400684db00261c82006c01d04fa000c00d800d0cea215c00e827d0d62006200dc01b00f1007600680a3000600c46778035014606c40138197020e4b1c0208053003a37440314031801a00c401acd9900ce4d8a018c00d0006009c018801b032e4b1c02082de8063000c083801b032d009e05181b10552098400d8052801b028c04e800c803b028c0d8811e801b016c00680a30362000c13e80270062007431d875f02e246c413e808102f90076051801d012100c63aa80a30b5a023a013c76104fa199c35a8693008205ba012c2f9004e0092006c0a300060274006402784a6091c8134025a09e08e4841400d814606c403c819704fa142c01f8197014606c40398379017d000e006827d00b6003401a84830902025c018800304fa009c00c804306e603c41328024808708cc1b980c322e2014403f402783620644006869f093e00d404b8031000609f40138a6d08fa0a1c021807d1886090c141812880870c0c7c9402784da14b4887800d006a025c13e8026806b003413e803384d6082a018c4c90d2a082a013c0f11f25009603e811f1885008e3b0816e8007009c42b800d090609f400c849f0946000a00cc26d00521cf408b4003804e003400c80031b32025c03a92f5079a215c2ff8df11b320d1c242827d004a23ec07880d300463e4a012c025078205e413e80f30245009e0068019000609f40138633093e128c47482130d8e013c10585cd09da046c0e8804301264e5446e8dad063e048c35d838502f1009e006827d002609b4014866f00b9006613e8691099219a4014801389d60a4a001c00d04fa000c00480190026200c2658276803309ac15940138006028c004800d04fa02e439e869f180a09ac00c40038362003413e8497006601a426580430e0a004c955819d22e218cc10c80270062098416f8003019d00ce006827d023601d42428c0514820942013c29b0425006603484cb040a1c12006c1b10002009c00c800d249e399c0408c04801b)) (q (ReplayFast.packedGroup 3 0x4413584d7051e011c08a8287015a07f43b0875b0eaa093400f88dd064e1c8436283e504e606dc045888101d1000e00280a300fe06c400192ab001200b40668115046248540dc80b4800b028c00082a301ea0044061828705e1000e00080a30022000c06182a3015a087c07984db050e03d43e681ff00c207249b78047000a003c398917d03f603e41b180e6800706c4051807f001a001c0018011001201ec0668115046248540dc82251102004c0978189200d004e01682bd049e146c17a820120050036051807f019a028c03f80070012045411892150372427c823824f0059001e003800d014601fc01680cd022a) (q (ReplayFast.packedGroup 2 0x502001c0bf0003028c03f80050006004400082f1022a02b400580090226043c112808d050e07f41208039228e21cc24a84da800b000c178823122a600148a88276800b004412840038012004408981b1014601fc0008003002209ac26b8005000e08140234007800208c40e98266800b028c03f80010006) (ReplayFast.packedGroup 0 0x3000206c40028001000d00160028146800f06c40e540058362)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32669 : (runProg 6 (evenMask 217) (s32669,get4 s32669 0) p32669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h70 h79 h80 h84 h103 h108 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s32669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7313 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z883,Z4703,Z883,Z883⟩,⟨Z1500,(R Z5341 u84 84),Z1500,Z1500⟩,⟨Z2382,Z6280,Z2382,Z2382⟩⟩,⟨⟨Z166,Z3739,Z7606,Z166⟩,⟨Z1108,Z4847,Z1108,Z1108⟩,⟨Z1749,(R (R Z5555 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2586 49),Z6502,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z385,Z4023,(R (R Z7819 u44 44) u108 108),Z385⟩,⟨(R Z1225 u56 56),Z5027,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1943,(R (R Z5853 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2928 113),Z6668,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R Z4258 u84 84),Z565,Z565⟩,⟨Z1388,(R (R Z5207 u79 79) u84 84),Z1388,Z1388⟩,⟨(R Z2184 u108 108),(R Z6086 u70 70),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3209,(R Z6911 u70 70),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,Z7384,(R u65 Z29 65)⟩,⟨Z941,(R Z4752 u84 84),Z941,Z941⟩,⟨(R u93 Z1532 93),(R Z5375 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u128 Z2469 128),Z6384,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3806,Z7655,(R u1 Z200 1)⟩,⟨(R Z1142 u70 70),(R Z4904 u79 79),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1800,(R (R Z5648 u56 56) u120 120),Z1800,Z1800⟩,⟨Z2626,Z6548,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R Z5073 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),Z5980,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2984 124),(R (R Z6741 u44 44) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4336,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1414,(R (R (R Z5243 u56 56) u79 79) u120 120),Z1414,Z1414⟩,⟨Z2231,Z6126,Z2231,Z2231⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R (R Z7002 u44 44) u70 70) u108 108),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7517,(R u65 Z63 65)⟩,⟨Z995,(R Z4784 u84 84),Z995,Z995⟩,⟨(R u93 Z1580 93),Z5432,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3873,Z7710,(R u39 Z309 39)⟩,⟨Z1173,(R Z4926 u79 79),Z1173,Z1173⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z6586,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,⟨Z1330,Z5122,Z1330,Z1330⟩,⟨Z2067,Z6008,Z2067,Z2067⟩,⟨(R u124 Z3031 124),Z6810,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z750,Z4470,Z750,Z750⟩,⟨(R u124 Z1443 124),(R Z5278 u79 79),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2316 109),Z6172,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3679,Z7568,(R u1 Z104 1)⟩,⟨Z1042,Z4812,Z1042,Z1042⟩,⟨Z1659,(R (R Z5477 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z6460,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3978,(R (R Z7751 u44 44) u108 108),(R u16 Z358 16)⟩,⟨Z1198,Z4961,Z1198,Z1198⟩,⟨(R Z1868 u108 108),(R (R Z5770 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2786 u120 120),(R (R Z6630 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z522,(R Z4210 u79 79),Z522,Z522⟩,⟨Z1356,Z5163,Z1356,Z1356⟩,⟨Z2133,(R Z6054 u70 70),Z2133,Z2133⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6833,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u16 Z793 16),Z4595,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1484 93),(R Z5315 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6224,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,Z7215,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7338,(R u1 Z12 1)⟩,⟨Z904,(R (R Z4718 u56 56) u120 120),Z904,Z904⟩,⟨(R u29 Z1504 29),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6354,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z176,Z3762,(R (R Z7616 u44 44) u108 108),Z176⟩,⟨Z1117,(R (R Z4855 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z6512,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z4035 u56 56) u120 120),Z7838,(R (R Z400 u70 70) u80 80)⟩,⟨Z1230,(R (R Z5052 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1951,(R (R Z5865 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2942,Z6690,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z571 16),(R Z4276 u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1395,(R Z5213 u79 79),Z1395,Z1395⟩,⟨(R Z2188 u108 108),(R Z6094 u70 70),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3235 u64 64),(R Z6954 u70 70),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z7495,(R u65 Z34 65)⟩,⟨Z979,Z4763,Z979,Z979⟩,⟨Z1552,(R Z5385 u84 84),Z1552,Z1552⟩,⟨(R u49 Z2493 49),Z6394,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z255,Z3814,(R (R Z7667 u44 44) u108 108),Z255⟩,⟨(R Z1146 u70 70),Z4908,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1813 u103 103),Z5656,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2651 u56 56),Z6556,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z466,Z4087,Z466,Z466⟩,⟨Z1304,(R Z5077 u84 84),Z1304,Z1304⟩,⟨(R u39 Z1999 39),Z5988,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u124 Z2988 124),Z6758,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4356 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1419,(R Z5252 u79 79),Z1419,Z1419⟩,⟨(R Z2237 u108 108),Z6134,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3319,(R (R (R Z7016 u44 44) u70 70) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z7533,(R u65 Z70 65)⟩,⟨Z999,(R Z4789 u84 84),Z999,Z999⟩,⟨(R u93 Z1592 93),Z5443,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6430,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z329,Z3877,(R (R Z7715 u44 44) u108 108),Z329⟩,⟨Z1180,(R Z4932 u79 79),Z1180,Z1180⟩,⟨Z1847,(R (R Z5721 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2754,Z6594,Z2754,Z2754⟩⟩,⟨⟨Z501,Z4164,Z501,Z501⟩,⟨Z1341,Z5138,Z1341,Z1341⟩,⟨(R (R Z2077 u103 103) u120 120),Z6016,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u124 Z3035 124),Z6815,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4520,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1451,(R (R (R Z5294 u56 56) u79 79) u120 120),Z1451,Z1451⟩,⟨(R u109 Z2320 109),Z6186,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3372,Z7126,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,Z7573,(R u65 Z118 65)⟩,⟨Z1065,Z4817,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5494,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6468 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z362 16),(R Z3984 u79 79),(R (R Z7777 u44 44) u108 108),(R u16 Z362 16)⟩,⟨Z1202,Z4980,Z1202,Z1202⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5785 u56 56) u120 120),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2807 39),(R (R Z6638 u44 44) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z533,(R Z4220 u79 79),Z533,Z533⟩,⟨Z1360,Z5182,Z1360,Z1360⟩,⟨Z2153,(R Z6062 u70 70),Z2153,Z2153⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6856 u44 44) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4607 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1488 93),(R Z5320 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6246,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,Z7232,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R (R Z7363 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z926,Z4733,Z926,Z926⟩,⟨(R u29 Z1508 29),(R Z5358 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6362,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z185,Z3769,Z7635,Z185⟩,⟨Z1121,Z4869,Z1121,Z1121⟩,⟨Z1761,Z5606,Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z6524,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4052,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5059 u79 79),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z1973 u70 70),Z5938,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2964,(R Z6714 u70 70),Z2964,Z2964⟩⟩,⟨⟨Z579,(R (R (R Z4298 u56 56) u84 84) u120 120),Z579,Z579⟩,⟨Z1406,(R Z5223 u79 79),Z1406,Z1406⟩,⟨Z2205,Z6106,Z2205,Z2205⟩,⟨Z3263,(R Z6973 u70 70),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,Z7503,(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R Z4770 u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1556 29),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),Z6406,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3830,Z7673,Z263⟩,⟨Z1154,Z4914,Z1154,Z1154⟩,⟨Z1818,(R (R Z5668 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u124 Z2662 124),Z6570,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z478,(R (R Z4107 u56 56) u120 120),Z478,Z478⟩,⟨Z1316,Z5088,Z1316,Z1316⟩,⟨(R u39 Z2031 39),Z5996,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2999,Z6795,Z2999,Z2999⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨Z1427,(R Z5259 u79 79),Z1427,Z1427⟩,⟨Z2241,(R (R Z6142 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3326,(R (R Z7061 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R (R Z7547 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1003,(R Z4797 u84 84),Z1003,Z1003⟩,⟨(R u16 Z1623 16),Z5457,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2523 49),Z6438,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3881,(R (R Z7734 u44 44) u108 108),(R Z349 u103 103)⟩,⟨Z1184,(R Z4938 u84 84),Z1184,Z1184⟩,⟨Z1854,Z5736,Z1854,Z1854⟩,⟨Z2778,Z6606,Z2778,Z2778⟩⟩,⟨⟨Z507,(R (R Z4174 u56 56) u120 120),Z507,Z507⟩,⟨Z1345,Z5143,Z1345,Z1345⟩,⟨(R Z2082 u120 120),(R Z6032 u70 70),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3080 124),(R (R Z6822 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4537 u56 56) u120 120),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1460 u84 84),(R Z5302 u79 79),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2324 109),Z6198,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,(R (R Z7152 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,Z7580,(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4826,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5504 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z6476,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z366,Z3999,Z7783,Z366⟩,⟨Z1207,Z5002,Z1207,Z1207⟩,⟨(R Z1920 u103 103),(R (R Z5803 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2835 u120 120),(R (R Z6646 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z547,(R Z4236 u79 79),Z547,Z547⟩,⟨Z1370,(R (R Z5193 u79 79) u84 84),Z1370,Z1370⟩,⟨(R Z2159 u44 44),(R Z6070 u70 70),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6865 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4659 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5327 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6258,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3470,(R (R Z7258 u44 44) u108 108),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R Z7378 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z4740,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1528 93),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),(R (R Z6376 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3795,Z7639,(R Z192 u84 84)⟩,⟨Z1132,(R (R Z4894 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u39 Z1770 39),(R (R Z5621 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2614 113),Z6540,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4058 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R Z5066 u79 79),Z1254,Z1254⟩,⟨(R u39 Z1978 39),Z5964,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 Z2973 124),(R Z6725 u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z599,Z4315,Z599,Z599⟩,⟨Z1410,(R (R (R Z5231 u56 56) u79 79) u120 120),Z1410,Z1410⟩,⟨(R Z2211 u44 44),Z6118,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z6985 u44 44) u70 70) u108 108),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z7509,(R u1 Z42 1)⟩,⟨Z991,(R Z4779 u79 79),Z991,Z991⟩,⟨(R u29 Z1566 29),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6414,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z3854,(R (R Z7698 u44 44) u108 108),Z270⟩,⟨Z1167,Z4920,Z1167,Z1167⟩,⟨Z1824,(R (R Z5694 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2688 49),Z6578,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z489,(R Z4126 u84 84),Z489,Z489⟩,⟨Z1323,(R (R Z5098 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u39 Z2037 39),(R (R Z6002 u44 44) u108 108),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3018,Z6803,Z3018,Z3018⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4443,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R Z1438 u60 60),(R (R (R Z5264 u56 56) u79 79) u120 120),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2312 45),Z6150,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3337,Z7095,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,Z7552,(R u1 Z100 1)⟩,⟨Z1007,Z4802,Z1007,Z1007⟩,⟨(R u128 Z1645 128),(R (R Z5469 u56 56) u120 120),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2528 49),Z6452,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3885,(R (R Z7741 u44 44) u108 108),Z353⟩,⟨Z1194,(R Z4942 u84 84),Z1194,Z1194⟩,⟨Z1863,(R (R Z5748 u56 56) u120 120),Z1863,Z1863⟩,⟨(R Z2782 u120 120),Z6614,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z511,(R (R Z4192 u79 79) u84 84),Z511,Z511⟩,⟨Z1352,Z5148,Z1352,Z1352⟩,⟨(R u109 Z2116 109),(R Z6046 u70 70),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3087 124),Z6829,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4547,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1475 29),(R (R (R Z5309 u56 56) u79 79) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R (R Z6208 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3417,Z7203,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z162,Z3733,Z7584,Z162⟩,⟨Z1096,Z4838,Z1096,Z1096⟩,⟨Z1733,(R (R Z5528 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z6494,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z370 16),Z4008,(R (R Z7798 u44 44) u108 108),(R u16 Z370 16)⟩,⟨Z1215,(R (R Z5008 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1934,(R (R Z5839 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2839 u103 103),Z6658,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z561 u79 79),(R (R (R Z4240 u56 56) u79 79) u120 120),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1382,(R (R Z5198 u79 79) u84 84),Z1382,Z1382⟩,⟨Z2171,(R Z6078 u70 70),Z2171,Z2171⟩,⟨(R Z3181 u64 64),Z6871,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4680 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5331 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3491,(R (R Z7276 u44 44) u108 108),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7316,(R u1 Z5 1)⟩,⟨Z894,(R (R Z4714 u56 56) u120 120),Z894,Z894⟩,⟨(R u29 Z1501 29),(R Z5342 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6284,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z167,Z3756,(R (R Z7612 u44 44) u108 108),Z167⟩,⟨Z1111,Z4850,Z1111,Z1111⟩,⟨Z1750,(R (R Z5573 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2587 49),(R (R Z6506 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z386,Z4030,(R (R Z7820 u44 44) u108 108),Z386⟩,⟨(R Z1226 u56 56),(R (R Z5038 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1945,(R (R Z5858 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2933 113),Z6674,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4260 u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1391,(R Z5208 u79 79),Z1391,Z1391⟩,⟨(R Z2185 u108 108),(R Z6088 u70 70),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3211,(R Z6948 u70 70),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3551,Z7489,(R u65 Z30 65)⟩,⟨Z957,Z4753,Z957,Z957⟩,⟨(R u93 Z1533 93),(R Z5376 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 Z2475 128),Z6386,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3810,(R (R Z7660 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1143,(R Z4905 u84 84),Z1143,Z1143⟩,⟨Z1801,(R (R Z5649 u56 56) u120 120),Z1801,Z1801⟩,⟨Z2628,Z6550,Z2628,Z2628⟩⟩,⟨⟨Z455,Z4078,Z455,Z455⟩,⟨(R u93 Z1292 93),(R Z5074 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1993 39),Z5982,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2985 124),Z6742,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4343,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1415,(R Z5245 u79 79),Z1415,Z1415⟩,⟨Z2232,Z6128,Z2232,Z2232⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7004 u70 70),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7522,(R u65 Z64 65)⟩,⟨Z996,(R Z4785 u84 84),Z996,Z996⟩,⟨(R u93 Z1581 93),Z5434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3874,(R (R Z7712 u44 44) u108 108),(R u39 Z310 39)⟩,⟨Z1175,(R Z4927 u79 79),Z1175,Z1175⟩,⟨Z1834,(R (R Z5713 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,⟨Z1332,(R (R Z5123 u56 56) u120 120),Z1332,Z1332⟩,⟨Z2069,Z6010,Z2069,Z2069⟩,⟨(R u124 Z3032 124),(R (R Z6811 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z778 16),Z4487,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1445,(R Z5280 u79 79),Z1445,Z1445⟩,⟨(R u109 Z2317 109),Z6178,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3355,Z7113,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7570,(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),Z4814,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5480,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6462,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z3980,(R (R Z7752 u44 44) u108 108),Z359⟩,⟨Z1199,(R (R Z4962 u56 56) u120 120),Z1199,Z1199⟩,⟨(R Z1869 u108 108),(R (R Z5775 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z6632 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z524,(R Z4211 u79 79),Z524,Z524⟩,⟨Z1357,(R (R Z5174 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2136,(R Z6056 u70 70),Z2136,Z2136⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6834,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z794 16),Z4603,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1485 93),(R Z5316 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6228,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R (R Z7220 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z7339,(R u1 Z18 1)⟩,⟨Z906,(R (R Z4719 u56 56) u120 120),Z906,Z906⟩,⟨(R u29 Z1505 29),(R Z5352 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6356,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z178,Z3763,Z7618,Z178⟩,⟨Z1118,Z4857,Z1118,Z1118⟩,⟨Z1758,(R (R Z5594 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u49 Z2591 49),Z6516,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z4036 u56 56) u120 120),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1235,(R (R Z5053 u56 56) u120 120),Z1235,Z1235⟩,⟨Z1962,(R (R Z5871 u56 56) u120 120),Z1962,Z1962⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩,⟨⟨Z573,(R Z4278 u84 84),Z573,Z573⟩,⟨Z1400,(R Z5217 u79 79),Z1400,Z1400⟩,⟨Z2189,(R Z6096 u70 70),Z2189,Z2189⟩,⟨Z3237,(R Z6965 u70 70),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z7496,Z35⟩,⟨Z980,(R (R Z4764 u56 56) u120 120),Z980,Z980⟩,⟨Z1553,(R (R (R Z5386 u56 56) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6396,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z256,Z3816,(R (R Z7668 u44 44) u108 108),Z256⟩,⟨(R Z1147 u70 70),Z4909,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1814 u103 103),(R (R Z5659 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2652 u60 60),Z6558,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,⟨Z1307,(R Z5079 u84 84),Z1307,Z1307⟩,⟨(R u39 Z2001 39),Z5990,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2990,(R (R Z6772 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4382,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1421,(R (R (R Z5254 u56 56) u79 79) u120 120),Z1421,Z1421⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3320,(R (R (R Z7017 u44 44) u70 70) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z7534,(R u65 Z71 65)⟩,⟨Z1000,(R Z4790 u84 84),Z1000,Z1000⟩,⟨(R u93 Z1594 93),Z5449,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z332,Z3878,(R (R Z7716 u44 44) u108 108),Z332⟩,⟨Z1181,(R (R (R Z4933 u56 56) u79 79) u120 120),Z1181,Z1181⟩,⟨Z1848,Z5723,Z1848,Z1848⟩,⟨(R Z2757 u56 56),Z6596,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z503,Z4170,Z503,Z503⟩,⟨Z1342,Z5139,Z1342,Z1342⟩,⟨(R (R Z2079 u103 103) u120 120),Z6020,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3042,Z6818,Z3042,Z3042⟩⟩,⟨⟨(R u16 Z782 16),Z4527,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u124 Z1452 124),(R Z5296 u79 79),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2321 109),Z6190,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3373,(R (R Z7130 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,Z7575,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4819,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5495 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6470,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z363,(R Z3986 u84 84),(R (R Z7778 u44 44) u108 108),Z363⟩,⟨Z1203,(R (R Z4987 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z5788,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R (R Z6640 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z541,(R Z4227 u79 79),Z541,Z541⟩,⟨Z1364,(R (R Z5183 u56 56) u120 120),Z1364,Z1364⟩,⟨Z2156,(R Z6064 u70 70),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6857,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z798 16),(R (R Z4608 u56 56) u120 120),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u93 Z1489 93),(R Z5321 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6250,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,Z7240,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,Z7364,(R u65 Z22 65)⟩,⟨Z927,(R Z4734 u79 79),Z927,Z927⟩,⟨(R u29 Z1509 29),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6366,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3773,(R (R Z7636 u44 44) u108 108),(R Z188 u84 84)⟩,⟨Z1122,(R (R Z4872 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1762,Z5607,Z1762,Z1762⟩,⟨(R u113 Z2605 113),Z6534,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4054 u79 79),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1251 u120 120),(R Z5062 u79 79),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1974 u70 70),(R Z5954 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2965,(R Z6718 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4299 u56 56) u84 84) u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1407,(R Z5224 u79 79),Z1407,Z1407⟩,⟨Z2206,Z6108,Z2206,Z2206⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6974 u70 70),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R (R Z7505 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z986 u84 84),(R Z4772 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1557 29),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6408,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3843,Z7675,Z267⟩,⟨Z1155,Z4916,Z1155,Z1155⟩,⟨Z1819,Z5675,Z1819,Z1819⟩,⟨(R u124 Z2668 124),Z6572,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z483,(R (R Z4108 u56 56) u120 120),Z483,Z483⟩,⟨Z1317,Z5089,Z1317,Z1317⟩,⟨(R u39 Z2032 39),Z5998,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3011,(R (R Z6799 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u16 Z682 16),Z4426,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1430,(R Z5261 u79 79),Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,Z7083,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R (R Z7548 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1004,(R Z4798 u84 84),Z1004,Z1004⟩,⟨(R Z1628 u64 64),(R (R Z5460 u56 56) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3882,Z7735,(R (R Z350 u79 79) u103 103)⟩,⟨Z1186,(R Z4939 u84 84),Z1186,Z1186⟩,⟨Z1856,Z5737,Z1856,Z1856⟩,⟨Z2779,Z6608,Z2779,Z2779⟩⟩,⟨⟨Z508,(R (R Z4175 u56 56) u120 120),Z508,Z508⟩,⟨Z1347,(R (R Z5144 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2083,(R Z6034 u70 70),Z2083,Z2083⟩,⟨(R u124 Z3082 124),Z6823,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4538 u56 56) u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1470 29),(R (R (R Z5303 u56 56) u79 79) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R (R Z7154 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R (R Z7581 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),Z4827,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1712,(R (R Z5505 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z6478,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z367 16),Z4002,Z7784,(R u16 Z367 16)⟩,⟨Z1209,Z5003,Z1209,Z1209⟩,⟨Z1924,(R (R Z5807 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6648 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z548,(R (R (R Z4237 u56 56) u79 79) u120 120),Z548,Z548⟩,⟨Z1374,(R (R Z5194 u79 79) u84 84),Z1374,Z1374⟩,⟨Z2161,(R Z6072 u70 70),Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6866 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4660 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1493 93),(R Z5328 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6260,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3472,(R (R Z7265 u44 44) u108 108),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R (R Z7379 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z4746,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1529 93),(R Z5371 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2420 109),Z6378,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3797,Z7643,(R Z193 u84 84)⟩,⟨Z1134,(R (R Z4899 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1773,(R (R Z5634 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u113 Z2615 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4060 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R Z5067 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1983 39),Z5974,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2975 124),(R Z6726 u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z605,Z4316,Z605,Z605⟩,⟨Z1411,(R Z5234 u79 79),Z1411,Z1411⟩,⟨(R Z2212 u44 44),Z6120,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 Z3300 128),(R Z6987 u70 70),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,Z7510,(R u1 Z43 1)⟩,⟨Z992,(R (R (R Z4780 u56 56) u79 79) u120 120),Z992,Z992⟩,⟨(R u29 Z1567 29),Z5420,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z6416,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z273,Z3861,Z7703,Z273⟩,⟨Z1169,(R (R Z4921 u79 79) u84 84),Z1169,Z1169⟩,⟨Z1825,(R (R Z5698 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2705,Z6580,Z2705,Z2705⟩⟩,⟨⟨Z492,(R Z4128 u84 84),Z492,Z492⟩,⟨Z1327,Z5100,Z1327,Z1327⟩,⟨Z2041,(R (R Z6003 u44 44) u108 108),Z2041,Z2041⟩,⟨(R u124 Z3026 124),Z6806,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4451,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1439 u60 60),(R Z5266 u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R (R Z7100 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,Z7554,(R u1 Z101 1)⟩,⟨Z1008,Z4804,Z1008,Z1008⟩,⟨(R u128 Z1647 128),Z5471,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2529 49),Z6454,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3886,(R (R Z7748 u44 44) u108 108),Z354⟩,⟨Z1195,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1195,Z1195⟩,⟨(R Z1865 u108 108),(R (R Z5749 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2783 u120 120),Z6616,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,(R Z4194 u79 79),Z512,Z512⟩,⟨Z1353,(R (R Z5153 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2121 109),(R Z6048 u70 70),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6830,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u16 Z790 16),Z4553,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1477 29),(R Z5312 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6210,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z163,Z3735,(R (R Z7590 u44 44) u108 108),Z163⟩,⟨Z1098,Z4840,Z1098,Z1098⟩,⟨Z1734,Z5533,Z1734,Z1734⟩,⟨(R u49 Z2577 49),Z6496,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z371 16),Z4013,(R (R Z7799 u44 44) u108 108),(R u16 Z371 16)⟩,⟨Z1218,Z5010,Z1218,Z1218⟩,⟨Z1936,(R (R Z5843 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2893,Z6660,Z2893,Z2893⟩⟩,⟨⟨Z562,(R Z4247 u79 79),Z562,Z562⟩,⟨Z1383,(R (R Z5201 u79 79) u84 84),Z1383,Z1383⟩,⟨Z2179,(R Z6080 u70 70),Z2179,Z2179⟩,⟨(R Z3182 u64 64),(R (R (R Z6894 u44 44) u70 70) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4694 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1497 93),(R Z5333 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z6270,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3493,Z7279,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R (R Z7325 u44 44) u108 108),(R u1 Z8 1)⟩,⟨Z900,(R (R Z4715 u56 56) u120 120),Z900,Z900⟩,⟨(R u29 Z1502 29),(R Z5343 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6350,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z172,Z3758,(R (R Z7613 u44 44) u108 108),Z172⟩,⟨Z1114,Z4852,Z1114,Z1114⟩,⟨Z1751,(R (R Z5577 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u49 Z2588 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z389,Z4032,(R (R Z7821 u44 44) u108 108),Z389⟩,⟨(R Z1227 u56 56),(R (R Z5043 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1948,(R (R Z5859 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2934 113),Z6676,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,(R Z4272 u84 84),Z567,Z567⟩,⟨Z1392,(R Z5209 u79 79),Z1392,Z1392⟩,⟨(R Z2186 u108 108),(R Z6090 u70 70),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3232 u64 64),(R Z6950 u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z7490,(R u65 Z31 65)⟩,⟨Z959,Z4754,Z959,Z959⟩,⟨(R u93 Z1534 93),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6388,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,Z7661,(R u65 Z233 65)⟩,⟨(R Z1144 u70 70),Z4906,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1811,Z5653,Z1811,Z1811⟩,⟨(R (R Z2649 u56 56) u60 60),Z6552,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,⟨(R u93 Z1293 93),(R Z5075 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1996 39),Z5984,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2986 124),Z6743,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4350,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1416,(R Z5246 u79 79),Z1416,Z1416⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨Z3317,(R (R (R Z7009 u44 44) u70 70) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R (R Z7524 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z997,(R Z4787 u84 84),Z997,Z997⟩,⟨(R u93 Z1583 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6426,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3875,(R (R Z7713 u44 44) u108 108),(R u39 Z320 39)⟩,⟨Z1177,(R Z4928 u79 79),Z1177,Z1177⟩,⟨Z1837,Z5718,Z1837,Z1837⟩,⟨Z2731,Z6590,Z2731,Z2731⟩⟩,⟨⟨Z499,Z4148,Z499,Z499⟩,⟨Z1333,Z5127,Z1333,Z1333⟩,⟨Z2071,Z6012,Z2071,Z2071⟩,⟨(R u124 Z3033 124),Z6812,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4498 u56 56) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u124 Z1446 124),(R (R (R Z5281 u56 56) u79 79) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2318 109),Z6180,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,Z7114,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R (R Z7571 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u29 Z1050 29),Z4815,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5489,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6464,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,(R Z3982 u79 79),(R (R Z7769 u44 44) u108 108),Z360⟩,⟨Z1200,(R (R Z4975 u56 56) u120 120),Z1200,Z1200⟩,⟨(R Z1870 u108 108),(R (R Z5779 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u39 Z2801 39),(R (R Z6634 u44 44) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z529,(R Z4212 u79 79),Z529,Z529⟩,⟨Z1358,Z5176,Z1358,Z1358⟩,⟨Z2144,(R Z6058 u70 70),Z2144,Z2144⟩,⟨Z3105,(R (R Z6841 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4605 u56 56) u120 120),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1486 93),(R Z5317 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z6238,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,Z7221,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z7346 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z907,(R (R Z4720 u56 56) u120 120),Z907,Z907⟩,⟨(R u29 Z1506 29),(R Z5353 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),Z6358,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z180,Z3765,Z7620,Z180⟩,⟨Z1119,Z4858,Z1119,Z1119⟩,⟨Z1759,Z5599,Z1759,Z1759⟩,⟨(R u113 Z2602 113),Z6518,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z402 u70 70),Z4043,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1241,(R (R Z5057 u79 79) u84 84),Z1241,Z1241⟩,⟨Z1971,Z5874,Z1971,Z1971⟩,⟨Z2952,Z6694,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z576 16),(R Z4280 u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1401,(R (R (R Z5218 u56 56) u79 79) u120 120),Z1401,Z1401⟩,⟨Z2203,Z6102,Z2203,Z2203⟩,⟨(R u128 Z3242 128),(R Z6966 u70 70),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z7498,(R u1 Z36 1)⟩,⟨(R Z983 u84 84),(R (R Z4768 u79 79) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1554 29),(R Z5398 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z261,Z3817,(R (R Z7669 u44 44) u108 108),Z261⟩,⟨Z1148,Z4910,Z1148,Z1148⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨(R (R Z2653 u56 56) u60 60),Z6560,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z472,Z4102,Z472,Z472⟩,⟨Z1309,(R Z5081 u84 84),Z1309,Z1309⟩,⟨(R u39 Z2003 39),Z5992,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2992,Z6793,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4386,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1424,(R Z5257 u79 79),Z1424,Z1424⟩,⟨(R Z2239 u108 108),Z6138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,(R Z7022 u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z7539 u44 44) u108 108),Z88⟩,⟨Z1001,(R Z4793 u84 84),Z1001,Z1001⟩,⟨(R Z1604 u79 79),(R (R Z5450 u56 56) u120 120),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2521 113),Z6434,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3879,Z7718,(R Z347 u79 79)⟩,⟨Z1182,(R Z4935 u79 79),Z1182,Z1182⟩,⟨Z1850,Z5724,Z1850,Z1850⟩,⟨Z2769,(R (R Z6602 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z504,Z4171,Z504,Z504⟩,⟨Z1343,Z5141,Z1343,Z1343⟩,⟨(R (R Z2080 u103 103) u120 120),Z6024,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3051,Z6819,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z783 16),Z4534,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u124 Z1455 124),(R Z5297 u79 79),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6192,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R (R Z7138 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7578,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4820,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5499 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6472,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3991,(R (R Z7779 u44 44) u108 108),(R u16 Z364 16)⟩,⟨Z1204,Z4991,Z1204,Z1204⟩,⟨(R u109 Z1906 109),(R (R Z5798 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,(R (R Z6642 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z542,(R Z4234 u79 79),Z542,Z542⟩,⟨Z1368,(R (R Z5188 u56 56) u120 120),Z1368,Z1368⟩,⟨(R Z2157 u44 44),(R Z6066 u70 70),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6863 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z799 16),Z4655,(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u93 Z1490 93),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6254,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R Z7241 u44 44) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R (R Z7370 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),(R Z4735 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1510 29),(R Z5363 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),Z6368,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,Z7637,(R Z190 u84 84)⟩,⟨Z1125,(R (R Z4885 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1763,Z5608,Z1763,Z1763⟩,⟨(R u113 Z2612 113),Z6536,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,(R Z4055 u79 79),Z406,Z406⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5063 u79 79),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R Z1975 u70 70),(R Z5956 u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2968 u60 60),(R Z6719 u70 70),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z593,(R (R (R Z4300 u56 56) u84 84) u120 120),Z593,Z593⟩,⟨Z1408,(R Z5225 u79 79),Z1408,Z1408⟩,⟨Z2209,Z6114,Z2209,Z2209⟩,⟨(R u128 Z3293 128),(R (R (R Z6975 u44 44) u70 70) u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7506,(R u1 Z40 1)⟩,⟨Z988,(R Z4773 u79 79),Z988,Z988⟩,⟨(R u29 Z1564 29),(R Z5411 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6410,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z268,Z3847,(R (R Z7690 u44 44) u108 108),Z268⟩,⟨Z1158,(R (R Z4917 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1821,(R (R Z5676 u56 56) u120 120),Z1821,Z1821⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6574 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z486,(R Z4122 u79 79),Z486,Z486⟩,⟨Z1321,Z5093,Z1321,Z1321⟩,⟨(R u39 Z2034 39),Z6000,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3012,Z6800,Z3012,Z3012⟩⟩,⟨⟨Z696,Z4427,Z696,Z696⟩,⟨(R Z1435 u60 60),(R Z5262 u79 79),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2302 45),Z6146,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3333,(R (R Z7088 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R (R Z7549 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1005,Z4799,Z1005,Z1005⟩,⟨(R u128 Z1639 128),Z5463,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2525 49),Z6444,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3883,Z7737,(R (R Z351 u79 79) u103 103)⟩,⟨Z1191,(R Z4940 u84 84),Z1191,Z1191⟩,⟨Z1857,(R (R Z5739 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2780,Z6610,Z2780,Z2780⟩⟩,⟨⟨Z509,(R (R Z4176 u56 56) u120 120),Z509,Z509⟩,⟨Z1348,Z5146,Z1348,Z1348⟩,⟨(R u45 Z2084 45),(R Z6036 u70 70),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6824,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4539 u56 56) u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1473 29),(R Z5305 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6202,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R (R Z7156 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7582,(R u65 Z130 65)⟩,⟨(R u93 Z1088 93),(R (R Z4834 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1723,(R (R Z5517 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6480,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z368 16),Z4006,Z7792,(R u16 Z368 16)⟩,⟨Z1212,Z5005,Z1212,Z1212⟩,⟨Z1925,(R (R Z5812 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2837 u103 103) u120 120),Z6654,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z559 u79 79),(R (R (R Z4238 u56 56) u79 79) u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1380,(R (R Z5196 u79 79) u84 84),Z1380,Z1380⟩,⟨(R Z2162 u44 44),(R (R (R Z6074 u44 44) u70 70) u108 108),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3158,(R (R Z6867 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4667,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5329 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),Z6262,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,(R (R Z7272 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R (R Z7381 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z934,(R (R Z4747 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1530 93),(R Z5372 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6380,Z2435,Z2435⟩⟩,⟨⟨Z194,Z3799,(R (R Z7645 u44 44) u108 108),Z194⟩,⟨Z1136,(R (R Z4900 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1789,(R (R Z5639 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),(R Z5068 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1984 39),Z5976,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2976 124),Z6735,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4333,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1412,(R Z5236 u79 79),Z1412,Z1412⟩,⟨Z2229,Z6122,Z2229,Z2229⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R (R Z6994 u44 44) u70 70) u108 108),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7515 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z993,(R Z4782 u79 79),Z993,Z993⟩,⟨(R u29 Z1568 29),Z5422,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6418,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3866,(R (R Z7705 u44 44) u108 108),Z300⟩,⟨Z1171,(R Z4922 u79 79),Z1171,Z1171⟩,⟨Z1828,(R (R Z5703 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z6582,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,⟨Z1328,(R (R Z5111 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2043,(R (R Z6004 u44 44) u108 108),Z2043,Z2043⟩,⟨(R u124 Z3028 124),Z6807,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),(R (R Z4454 u56 56) u120 120),(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1440,(R Z5267 u79 79),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,Z7558,(R u1 Z102 1)⟩,⟨Z1009,(R (R Z4809 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u128 Z1650 128),Z5474,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2530 49),Z6456,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z3958 u56 56) u120 120),(R (R Z7749 u44 44) u108 108),(R u16 Z355 16)⟩,⟨Z1196,Z4955,Z1196,Z1196⟩,⟨(R Z1866 u108 108),Z5752,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2784 u120 120),Z6618,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z518,(R Z4196 u79 79),Z518,Z518⟩,⟨Z1354,Z5159,Z1354,Z1354⟩,⟨(R u109 Z2122 109),(R Z6050 u70 70),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6831,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u16 Z791 16),Z4556,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1480 29),(R Z5313 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2331 45),Z6212,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,Z7206,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z164,Z3737,(R (R Z7598 u44 44) u108 108),Z164⟩,⟨Z1105,Z4842,Z1105,Z1105⟩,⟨Z1735,(R (R Z5538 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z6498,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z372,Z4015,(R (R Z7801 u44 44) u108 108),Z372⟩,⟨Z1222,(R (R Z5017 u56 56) u120 120),Z1222,Z1222⟩,⟨Z1937,(R (R Z5848 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2895 49),Z6664,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4254 u84 84),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1384,(R (R Z5202 u79 79) u84 84),Z1384,Z1384⟩,⟨Z2182,(R Z6082 u70 70),Z2182,Z2182⟩,⟨Z3183,(R Z6896 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4695 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1498 93),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6272,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,Z7281,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R (R Z7336 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z901,(R (R Z4716 u56 56) u120 120),Z901,Z901⟩,⟨(R u29 Z1503 29),(R Z5345 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6352,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z174,Z3759,(R (R Z7614 u44 44) u108 108),Z174⟩,⟨Z1116,Z4854,Z1116,Z1116⟩,⟨Z1753,(R (R Z5582 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2589 49),Z6510,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z398,(R (R Z4034 u56 56) u120 120),(R (R Z7825 u44 44) u108 108),Z398⟩,⟨Z1229,(R (R Z5047 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1949,(R (R Z5864 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u113 Z2939 113),Z6680,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4274 u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1394,(R Z5211 u79 79),Z1394,Z1394⟩,⟨Z2187,(R Z6092 u70 70),Z2187,Z2187⟩,⟨(R Z3234 u64 64),(R (R (R Z6952 u44 44) u70 70) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R (R Z7494 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z960,Z4757,Z960,Z960⟩,⟨(R u93 Z1536 93),(R Z5380 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2490 49),Z6392,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3813,Z7662,(R Z244 u70 70)⟩,⟨(R Z1145 u70 70),Z4907,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1812 u103 103),Z5654,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6554,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,⟨(R u93 Z1299 93),(R Z5076 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1998 39),Z5986,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2987 124),(R (R Z6757 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4354 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1418,(R Z5247 u79 79),Z1418,Z1418⟩,⟨(R Z2236 u108 108),Z6132,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3318,(R Z7011 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R (R Z7532 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z998,(R Z4788 u84 84),Z998,Z998⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z6428,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z321,Z3876,(R (R Z7714 u44 44) u108 108),Z321⟩,⟨Z1179,(R Z4931 u79 79),Z1179,Z1179⟩,⟨Z1845,Z5719,Z1845,Z1845⟩,⟨Z2734,Z6592,Z2734,Z2734⟩⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,⟨Z1335,(R (R Z5134 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2074,Z6014,Z2074,Z2074⟩,⟨(R u124 Z3034 124),Z6813,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4519,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u124 Z1449 124),(R Z5284 u79 79),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2319 109),Z6182,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R (R Z7121 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7572,(R u65 Z117 65)⟩,⟨(R u29 Z1051 29),Z4816,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5490 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z361 16),(R Z3983 u79 79),(R (R Z7776 u44 44) u108 108),(R u16 Z361 16)⟩,⟨Z1201,Z4979,Z1201,Z1201⟩,⟨Z1871,(R (R Z5784 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2802,(R (R Z6636 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z531,(R Z4219 u79 79),Z531,Z531⟩,⟨Z1359,(R (R Z5179 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2146,(R Z6060 u70 70),Z2146,Z2146⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6849 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4606 u56 56) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1487 93),(R Z5318 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6242,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R (R Z7231 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R (R Z7355 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z908,Z4731,Z908,Z908⟩,⟨(R u29 Z1507 29),(R Z5357 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z6360,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z182,Z3767,Z7633,Z182⟩,⟨Z1120,(R (R Z4864 u56 56) u120 120),Z1120,Z1120⟩,⟨Z1760,(R (R Z5604 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2603 113),Z6520,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4050,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5058 u79 79),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z1972 u70 70),(R (R Z5926 u44 44) u108 108),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2953,Z6696,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4297 u56 56) u84 84) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1403,(R Z5221 u79 79),Z1403,Z1403⟩,⟨Z2204,Z6104,Z2204,Z2204⟩,⟨(R u128 Z3246 128),(R Z6971 u70 70),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,Z7501,(R u1 Z37 1)⟩,⟨(R Z984 u84 84),(R Z4769 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1555 29),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6404,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z262,Z3823,(R (R Z7671 u44 44) u108 108),Z262⟩,⟨Z1149,Z4911,Z1149,Z1149⟩,⟨(R Z1817 u103 103),Z5662,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2654 u56 56) u60 60),Z6564,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z475,(R (R Z4106 u56 56) u120 120),Z475,Z475⟩,⟨Z1311,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1311,Z1311⟩,⟨Z2030,Z5994,Z2030,Z2030⟩,⟨Z2997,Z6794,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4406 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1425,(R Z5258 u79 79),Z1425,Z1425⟩,⟨(R Z2240 u108 108),Z6140,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3325,(R Z7027 u70 70),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R (R Z7546 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1002,(R (R (R Z4795 u56 56) u84 84) u120 120),Z1002,Z1002⟩,⟨Z1606,Z5455,Z1606,Z1606⟩,⟨Z2522,Z6436,Z2522,Z2522⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3880,Z7719,(R (R Z348 u79 79) u103 103)⟩,⟨Z1183,(R Z4937 u84 84),Z1183,Z1183⟩,⟨Z1851,(R (R Z5734 u56 56) u120 120),Z1851,Z1851⟩,⟨Z2770,(R (R Z6604 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨Z506,Z4172,Z506,Z506⟩,⟨Z1344,Z5142,Z1344,Z1344⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6030 u70 70),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6821,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u16 Z784 16),Z4536,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u124 Z1458 124),(R (R (R Z5299 u56 56) u79 79) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2323 109),Z6194,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3376,(R (R Z7145 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,Z7579,(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),(R (R Z4822 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5502,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6474,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z365,Z3998,(R (R Z7780 u44 44) u108 108),Z365⟩,⟨Z1206,(R (R Z4998 u56 56) u120 120),Z1206,Z1206⟩,⟨(R u109 Z1917 109),Z5800,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6644 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z546,(R Z4235 u79 79),Z546,Z546⟩,⟨Z1369,(R (R Z5189 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2158 u44 44),(R Z6068 u70 70),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6864 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z802 16),(R (R Z4658 u56 56) u120 120),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1491 93),(R Z5326 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6256,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R (R Z7250 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R Z7377 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z931 u84 84),Z4737,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1527 93),(R Z5367 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R (R Z6374 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3794,Z7638,(R Z191 u84 84)⟩,⟨Z1128,(R (R Z4890 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1765,(R (R Z5613 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6538,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4056 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5064 u79 79),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R Z1976 u70 70),Z5958,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2970 u60 60),(R Z6723 u70 70),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z594,Z4314,Z594,Z594⟩,⟨Z1409,(R Z5229 u79 79),Z1409,Z1409⟩,⟨(R Z2210 u44 44),Z6116,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6977 u70 70),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7507,(R u1 Z41 1)⟩,⟨Z990,(R Z4775 u79 79),Z990,Z990⟩,⟨(R u29 Z1565 29),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z6412,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z269,Z3848,Z7693,Z269⟩,⟨Z1164,Z4919,Z1164,Z1164⟩,⟨Z1822,(R (R Z5689 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z488,(R Z4124 u79 79),Z488,Z488⟩,⟨Z1322,Z5097,Z1322,Z1322⟩,⟨(R u39 Z2035 39),(R (R Z6001 u44 44) u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3016,Z6801,Z3016,Z3016⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4435,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R Z1437 u60 60),(R Z5263 u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2303 45),Z6148,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R (R Z7550 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z1006,Z4800,Z1006,Z1006⟩,⟨(R u128 Z1641 128),Z5464,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u49 Z2526 49),Z6450,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3884,Z7738,(R (R Z352 u79 79) u103 103)⟩,⟨Z1193,(R Z4941 u84 84),Z1193,Z1193⟩,⟨Z1860,(R (R Z5743 u56 56) u120 120),Z1860,Z1860⟩,⟨(R Z2781 u120 120),Z6612,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z510,(R (R Z4190 u79 79) u84 84),Z510,Z510⟩,⟨Z1350,Z5147,Z1350,Z1350⟩,⟨(R u109 Z2110 109),(R Z6038 u70 70),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6826,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4540 u56 56) u120 120),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z5308 u56 56) u79 79) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R Z6206 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3386,(R (R Z7181 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z141,Z3722,Z7583,Z141⟩,⟨Z1095,Z4836,Z1095,Z1095⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨Z2575,Z6488,Z2575,Z2575⟩⟩,⟨⟨Z369,Z4007,(R (R Z7797 u44 44) u108 108),Z369⟩,⟨Z1213,Z5007,Z1213,Z1213⟩,⟨Z1928,(R (R Z5813 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2838 u103 103) u120 120),Z6656,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z560 u79 79),(R (R (R Z4239 u56 56) u79 79) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1381,(R (R Z5197 u79 79) u84 84),Z1381,Z1381⟩,⟨Z2170,(R (R (R Z6076 u44 44) u70 70) u108 108),Z2170,Z2170⟩,⟨(R Z3180 u64 64),Z6869,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4679 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5330 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3489,(R (R Z7273 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,Z7383,(R u65 Z28 65)⟩,⟨Z936,(R Z4751 u79 79),Z936,Z936⟩,⟨(R u93 Z1531 93),(R Z5373 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6382,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R (R Z7653 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1139,Z4903,Z1139,Z1139⟩,⟨Z1799,(R (R Z5643 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6546,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5069 u56 56) u79 79) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z5978,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2979,Z6736,Z2979,Z2979⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4334,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1413,(R Z5242 u79 79),Z1413,Z1413⟩,⟨Z2230,Z6124,Z2230,Z2230⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z6996 u70 70),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7516,(R u1 Z45 1)⟩,⟨Z994,(R Z4783 u79 79),Z994,Z994⟩,⟨(R u29 Z1569 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),Z6420,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z308,Z3868,Z7706,Z308⟩,⟨Z1172,(R Z4923 u79 79),Z1172,Z1172⟩,⟨Z1830,(R (R Z5704 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z6584,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,Z4132,Z496,Z496⟩,⟨Z1329,Z5116,Z1329,Z1329⟩,⟨Z2045,Z6006,Z2045,Z2045⟩,⟨(R u124 Z3029 124),Z6808,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4455 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1442,(R (R (R Z5273 u56 56) u79 79) u120 120),Z1442,Z1442⟩,⟨(R u109 Z2315 109),Z6164,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7111 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,Z7567,(R u1 Z103 1)⟩,⟨Z1011,Z4811,Z1011,Z1011⟩,⟨(R Z1653 u80 80),Z5475,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),Z6458,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z3975,(R (R Z7750 u44 44) u108 108),Z356⟩,⟨Z1197,Z4957,Z1197,Z1197⟩,⟨Z1867,(R (R Z5757 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2785,Z6620,Z2785,Z2785⟩⟩,⟨⟨Z519,(R Z4203 u79 79),Z519,Z519⟩,⟨Z1355,(R (R Z5161 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u109 Z2128 109),(R Z6052 u70 70),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3093 124),(R (R Z6832 u44 44) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4576 u56 56) u120 120),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1483 29),(R Z5314 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z6218,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3452,(R (R Z7208 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z165,Z3738,Z7601,Z165⟩,⟨Z1107,(R (R Z4845 u56 56) u120 120),Z1107,Z1107⟩,⟨Z1736,(R (R Z5547 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z6500,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z373 16),Z4016,(R (R Z7818 u44 44) u108 108),(R u16 Z373 16)⟩,⟨(R Z1224 u56 56),(R (R Z5025 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1940,(R (R Z5849 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u113 Z2927 113),Z6666,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4256 u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1385,(R (R (R (R Z5204 u56 56) u79 79) u84 84) u120 120),Z1385,Z1385⟩,⟨(R Z2183 u108 108),(R Z6084 u70 70),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 Z3195 128),(R Z6906 u70 70),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4696 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5340 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2365 109),Z6278,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3496,Z7308,Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32669 ok32669)
