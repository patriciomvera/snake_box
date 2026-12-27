import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s41513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 135256306679992) (lf 127550328864800) (lf 57349)) (node (lf 221203) (lf 819744752848519196) (lf 221203) (lf 221203)) (node (lf 135801968418967) (lf 7527046286976412385308) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 114361021562888) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 11208417415) (lf 3293461) (lf 1153052357497307172) (lf 11208417415)) (node (lf 127005338443943) (lf 1008913531129298998) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559197) (lf 7895990184446622285868) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 882802293383659532) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720901) (lf 3260741) (lf 13960085592) (lf 86321394720901)) (node (lf 11068532857727317475340) (lf 7895909104260166680592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8412634141899923931268) (lf 7822284277342989189172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 7305649324896429572116) (lf 7047274535) (lf 7047274535))) (node (node (lf 945853788350218387) (lf 3506545) (lf 1153049061109858372) (lf 945853788350218387)) (node (lf 864788446912512144) (lf 774711505085366312) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 121509793800333) (lf 114360216150052) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 1153029266813255702) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335431) (lf 140204310388927) (lf 747687704002871332) (lf 1335431)) (node (lf 14966513807) (lf 139648916750364) (lf 14966513807) (lf 14966513807)) (node (lf 106115288719541) (lf 7527082315773431414812) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549287205854937160) (lf 936856483759947784) (lf 1549287205854937160) (lf 1549287205854937160))) (node (node (lf 92918464454791) (lf 3309861) (lf 9002839861568947552294) (lf 92918464454791)) (node (lf 57728185999399) (lf 1008916280780783688) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 9076861010750892507148) (lf 942181) (lf 942181))) (node (node (lf 1171471) (lf 3440975) (lf 140753327489132) (lf 1171471)) (node (lf 130303739076749) (lf 7822203192758487072784) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 1144019870682710070) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1153012774004375572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657349) (lf 3219847) (lf 129756331606104) (lf 86321931657349)) (node (lf 33538930286629) (lf 963864888458526764) (lf 33538930286629) (lf 33538930286629)) (node (lf 1504262754990080014) (lf 17180876888) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 2007283) (lf 828753594659684384) (lf 2007283) (lf 2007283)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 7305739405685070168100) (lf 2483200005)) (node (lf 1466531) (lf 139649252352040) (lf 1466531) (lf 1466531)) (node (lf 106115288604825) (lf 7896107269240841109532) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 140751448113160) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793297612932) (lf 3408175) (lf 1062940778773020710) (lf 7379454317793297612932)) (node (lf 128104447402121) (lf 139652204494915) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728433) (lf 7084360467899201519662) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925315) (lf 78071231414286) (lf 1925315) (lf 1925315))) (node (node (lf 18143082831881) (lf 3293529) (lf 1153030368606601272) (lf 18143082831881)) (node (lf 11142328850567594819598) (lf 7379562399781945344016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912455598217) (lf 1144026468423663680) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458493610) (lf 936857584076898324) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1237015) (lf 1008885487811190800) (lf 9076897092324469669996) (lf 1237015)) (node (lf 134702591025317) (lf 1008905282778824756) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1153003977105915912) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 130853695766560) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 1153030367264423972) (lf 1543577607)) (node (lf 125905692565637) (lf 139651064381486) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564861) (lf 7379517376979811090472) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 828739301008474124) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957921293) (lf 3391803) (lf 1107986675215024184) (lf 24740957921293)) (node (lf 8560118009301034107016) (lf 864774701003046928) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 828740402667782158) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 3162467) (lf 936857587298123844) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 1144030863249014800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 140746615382024) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 7305649325995941199894) (lf 909419) (lf 909419))) (node (node (lf 14429642899) (lf 116559172534356) (lf 14429642899) (lf 14429642899)) (node (lf 65424767508519) (lf 1008916277895102536) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 936838891573641224) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 1062957271447273504) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 286727) (lf 17248985325) (lf 17180590112) (lf 286727)) (node (lf 85835946946058649289785356) (lf 878307490923020316) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9076653869361651925158) (lf 1144008873821437980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1098975075229401096) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1122313) (lf 3326231) (lf 891809494383247398) (lf 1122313)) (node (lf 127005875364007) (lf 918841539252813888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548469) (lf 7084360466799689891884) (lf 1548469) (lf 1548469)) (node (lf 12986944728738600517664) (lf 7305739392490930634764) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 112710479126669) (lf 3211591) (lf 134154378674292) (lf 112710479126669)) (node (lf 97318390292621) (lf 7379454313390888255504) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839069255) (lf 7527172400960118521908) (lf 5839069255) (lf 5839069255)) (node (lf 7986798631) (lf 8781388850795878055956) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 3195253) (lf 114362497564742) (lf 46732801187861)) (node (lf 3691405331) (lf 900812294651969576) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 130853695873134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 9076861016248450646038) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597579) (lf 1153061708313116862) (lf 828759099465728036) (lf 1597579)) (node (lf 14899724430) (lf 783718705078321192) (lf 14899724430) (lf 14899724430)) (node (lf 106115288719529) (lf 7084369465202851627036) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 9076680864566774104072) (lf 761931) (lf 761931))) (node (node (lf 84122371432581) (lf 3227943) (lf 882796792335859750) (lf 84122371432581)) (node (lf 57727112224777) (lf 954875276826345539) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114325167) (lf 1144019870011621420) (lf 17114325167) (lf 17114325167)) (node (lf 942187) (lf 6124985643284297842702) (lf 942187) (lf 942187))) (node (node (lf 3154239495) (lf 3375445) (lf 7305793459875714990136) (lf 3154239495)) (node (lf 8707709976289488486540) (lf 7084360451406527102992) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 8265060179407863906358) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 1098975076034707476) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235077) (lf 89620399390736) (lf 1108015264664830060) (lf 117108257235077)) (node (lf 64324987297813) (lf 819750799894036526) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556881) (lf 630578720528236552) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662517) (lf 91265370996768) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 9002839860469435924516) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 918828892922937388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084382990303170461848) (lf 8265060165114212745244) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 122060556353738) (lf 1107960283043397640) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 1006739467) (lf 3522863) (lf 140748629147686) (lf 1006739467)) (node (lf 101716168319113) (lf 139652338729027) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231151800) (lf 1144013273075974190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1597603) (lf 1107963581577822222) (lf 1597603) (lf 1597603))) (node (node (lf 1224996691971768328) (lf 3440987) (lf 1062950674377670712) (lf 1224996691971768328)) (node (lf 97318524477583) (lf 1144019868132573200) (lf 97318524477583) (lf 97318524477583)) (node (lf 936859236700815496) (lf 1144031965981884480) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693613) (lf 9076861015148939018260) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777044238822162438) (lf 139651064135696) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702859460757) (lf 954863186761908278) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133264076869) (lf 828737101985218568) (lf 51133264076869) (lf 51133264076869)) (node (lf 1684411689229533238) (lf 891813885987192864) (lf 1684411689229533238) (lf 1684411689229533238)))) (node (node (node (lf 2617368583) (lf 3260685) (lf 1071971071530221604) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 900827139937992756) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564843) (lf 1144019869743185960) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1044912086343483404) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3522875) (lf 107763951403076) (lf 42334217805837)) (node (lf 11611234443) (lf 963853892805378064) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 1144026467215704110) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 1044913185855569934) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248239752) (lf 3342691) (lf 9076689904751377694788) (lf 936845489248239752)) (node (lf 97318524526737) (lf 756690509506084892) (lf 97318524526737) (lf 97318524526737)) (node (lf 12249124504285601153036) (lf 11811422235) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139654017663206) (lf 792724803948953622) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7896026202252887867526) (lf 123156242301024) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 1008918476918358092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 792724803009429512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 108857557303328) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140753864851644) (lf 1099009158747635744) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 954848888547205148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1515577) (lf 7379481341585722294300) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 7305739390291907379208) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 40134926016521) (lf 3473693) (lf 1071953479478394918) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 963877535526600768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564735) (lf 7896017206044386557996) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 1153022669072302092) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552835717) (lf 3342663) (lf 129754184122456) (lf 112711552835717)) (node (lf 130303739125901) (lf 7379472327789397770256) (lf 130303739125901) (lf 130303739125901)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 792724803814735892) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645083369476) (lf 3162487) (lf 1044943972181147718) (lf 10182981059645083369476)) (node (lf 16308936883) (lf 1008898685709058088) (lf 16308936883) (lf 16308936883)) (node (lf 7449698375) (lf 891820483057057819) (lf 7449698375) (lf 7449698375)) (node (lf 1108019665060905138) (lf 891802890870751264) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1089541) (lf 17249067201) (lf 96768029818916) (lf 1089541)) (node (lf 53330676293661) (lf 864783498371137576) (lf 53330676293661) (lf 53330676293661)) (node (lf 12416639145) (lf 8264961085922410414108) (lf 12416639145) (lf 12416639145)) (node (lf 1007711) (lf 8560181037701221892104) (lf 1007711) (lf 1007711))) (node (node (lf 110512261111941) (lf 3457321) (lf 891803991590617126) (lf 110512261111941)) (node (lf 101716168335525) (lf 1008918479804039244) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238779568160) (lf 8265060173910305767468) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990885) (lf 6789077437138304417806) (lf 1990885) (lf 1990885))) (node (node (lf 9731956871) (lf 3539285) (lf 9076680890955053170744) (lf 9731956871)) (node (lf 25841409253391) (lf 7896017190651223769104) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745161) (lf 1144037462869016630) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638012073) (lf 7305739396888977145876) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136348821) (lf 756694357259911184) (lf 1071984262045827160) (lf 117110136348821)) (node (lf 101716973740197) (lf 963865987970154542) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329702032) (lf 6124985639985762959368) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007221) (lf 1107976775717404704) (lf 2007221) (lf 2007221)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 936856485638996004) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 139649520787500) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1007677) (lf 8265105201110486532124) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 9003083039456151584776) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476787339) (lf 3359031) (lf 9076897053841562697766) (lf 11476787339)) (node (lf 128105521225897) (lf 139653009899587) (lf 128105521225897) (lf 128105521225897)) (node (lf 1597507) (lf 1144014372587618350) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 792724803412082702) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015049) (lf 3318163) (lf 140749837107256) (lf 97316511015049)) (node (lf 96218744414351) (lf 8265042144118633463824) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249731208) (lf 1144037464076976200) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726061) (lf 747680004065984534) (lf 15906726061) (lf 15906726061))) (node (node (lf 118207768879251) (lf 92369916723240) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 900825488791502912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1044909887320227848) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1062950674377408544) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 1062939679261392932) (lf 4765048839)) (node (lf 30239724216359) (lf 1008913530995081268) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575925) (lf 1144024267789762600) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 140746883858444) (lf 794719) (lf 794719))) (node (node (lf 81000834017453136196747268) (lf 3440961) (lf 1107993272284790852) (lf 81000834017453136196747268)) (node (lf 8633859947400709554314) (lf 6346382602065745772560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747322053) (lf 8265105211006091182126) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 828743699054985236) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570224147) (lf 3309929) (lf 1062963874422947908) (lf 5570224147)) (node (lf 106114751766697) (lf 819740904289386524) (lf 106114751766697) (lf 106114751766697)) (node (lf 130305886871693) (lf 13959651360) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654017630382) (lf 9076545764274534137878) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 101715094446217) (lf 17046986904) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957911) (lf 1008923974476496982) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 747672310840082440) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001657) (lf 1107994367903711264) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1335429) (lf 141304358953199) (lf 792724804888477732) (lf 1335429)) (node (lf 120958896808084) (lf 963877533110681628) (lf 120958896808084) (lf 120958896808084)) (node (lf 35737953542185) (lf 8264925057125391384604) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106603593) (lf 9002839845076273135624) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 9740205152082650513412) (lf 3178789) (lf 7231952430489609371686) (lf 9740205152082650513412)) (node (lf 31338833174565) (lf 139650862178368) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 7896026213243641315372) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 1098992667683880972) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 17181311064) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 1144008873016131600) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 1144031965176578100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 747678907909849108) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235091) (lf 3309943) (lf 1153049061244076102) (lf 117108257235091)) (node (lf 1482805) (lf 819749700382408748) (lf 1482805) (lf 1482805)) (node (lf 1504262754990112838) (lf 140750776918086) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 1675403390463148084) (lf 1071946878649925664) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 4630585349) (lf 2105537) (lf 1098975077108449316) (lf 4630585349)) (node (lf 319523) (lf 1008898681950502947) (lf 319523) (lf 319523)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 1153030365385375752) (lf 614427) (lf 614427))) (node (node (lf 110512261243017) (lf 3457325) (lf 1153030367398641702) (lf 110512261243017)) (node (lf 97318121824393) (lf 963886881576763476) (lf 97318121824393) (lf 97318121824393)) (node (lf 1441187619047669792) (lf 8265105209906579554348) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1990887) (lf 828740400520101902) (lf 1990887) (lf 1990887))) (node (node (lf 783705509597364358) (lf 3473751) (lf 8707755016679445807160) (lf 783705509597364358)) (node (lf 11142112669538808283150) (lf 7822239221555506102288) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107132035271) (lf 1144024269400375360) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 9002839851673342902292) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 900827137522073616) (lf 1108019656671527000) (lf 7822230220957885309074)) (node (lf 134702322573461) (lf 864790094702706740) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 666607517547266056) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 13960085536) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 3178761) (lf 936857585150640164) (lf 13221798021)) (node (lf 99517145063557) (lf 954858784151855150) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007679) (lf 8264916056523206393896) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 666609712812425228) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559947) (lf 3211577) (lf 101166881636408) (lf 15944059559947)) (node (lf 8560118009301034123428) (lf 774702708455473168) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 680003) (lf 7896071250339426730030) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 96766553423886) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 3473761) (lf 9076870042139403075640) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 8265060158517142978576) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 614411) (lf 1144037464345411660) (lf 614411) (lf 614411)) (node (lf 130307497500845) (lf 82469277925398) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834823) (lf 100066498117686) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 1008911879848591424) (lf 1499191) (lf 1499191)) (node (lf 134704470319301) (lf 6125057697579801018376) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783927) (lf 140749836845088) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355786375) (lf 3522835) (lf 140748494929956) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 954863182198366262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094074909) (lf 8265105207707556298792) (lf 4094074909) (lf 4094074909)) (node (lf 1843423) (lf 8707601870102859120652) (lf 1843423) (lf 1843423))) (node (node (lf 112709673787531) (lf 3547567) (lf 1044943977013116998) (lf 112709673787531)) (node (lf 33538124849165) (lf 7084252365015470014480) (lf 33538124849165) (lf 33538124849165)) (node (lf 125908377247941) (lf 8264961099116549947444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 6125057704176870785044) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 3375473) (lf 1071964470836396100) (lf 14161191059)) (node (lf 7084346957107568115856) (lf 954848893110747164) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306960662733) (lf 135247849324571) (lf 130306960662733) (lf 130306960662733)) (node (lf 24696963180) (lf 1107982275423682582) (lf 24696963180) (lf 24696963180))) (node (node (lf 828746454143238280) (lf 774708756574732316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 1144006674798149660) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 1153012773199069192) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 130855843250208) (lf 16443580601) (lf 16443580601)))))) (node (node (node (node (node (lf 155653) (lf 140753999036600) (lf 130849266401312) (lf 155653)) (node (lf 1286173) (lf 819740898585133084) (lf 1286173) (lf 1286173)) (node (lf 105015642742935) (lf 7822194192156302082076) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 96766150770696) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 13355901063) (lf 3326229) (lf 9076897052742051069988) (lf 13355901063)) (node (lf 100616656707719) (lf 139650191876150) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581245) (lf 8264925065921484406828) (lf 1581245) (lf 1581245)) (node (lf 53332690018337) (lf 891809492638416908) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 95117487743109) (lf 3293509) (lf 127557308907624) (lf 95117487743109)) (node (lf 11068532865973856059404) (lf 8264843985735028801552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8412670170696942895236) (lf 7896071253637961613364) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 936838892378947604) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 3539313) (lf 9076861041537218084932) (lf 1220629)) (node (lf 864788446778294416) (lf 810740302104395816) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 130305886822541) (lf 1071946879522947108) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679251) (lf 1153030366324899862) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1597575) (lf 1153061708850118878) (lf 8781397866791225835556) (lf 1597575)) (node (lf 12751913102) (lf 139648446259228) (lf 12751913102) (lf 12751913102)) (node (lf 101717107974313) (lf 7822230220953321111580) (lf 101717107974313) (lf 101717107974313)) (node (lf 1549291054346977352) (lf 882780299661443080) (lf 1549291054346977352) (lf 1549291054346977352))) (node (node (lf 92919001325703) (lf 3326245) (lf 9076626837863919976486) (lf 92919001325703)) (node (lf 57727112241161) (lf 139651399835720) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564855) (lf 7822284272944942678060) (lf 1564855) (lf 1564855)) (node (lf 827459) (lf 1153051256375050252) (lf 827459) (lf 827459))) (node (node (lf 1140973575) (lf 3457359) (lf 1108019660563857524) (lf 1140973575)) (node (lf 6936768500368374268044) (lf 8264925050528321617936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 40136939708425) (lf 1144024268729286710) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 828759098391986196) (lf 1908841) (lf 1908841))) (node (node (lf 99516339658901) (lf 3416479) (lf 130855843250264) (lf 99516339658901)) (node (lf 31339638464533) (lf 1008900884732313644) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879004368910) (lf 1108015258624950299) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662549) (lf 882796790993436704) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630683653) (lf 3195139) (lf 936849888569131044) (lf 4630683653)) (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 12953526441) (lf 1144024266984456220) (lf 12953526441) (lf 12953526441)) (node (lf 1827027) (lf 1044909887320686600) (lf 1827027) (lf 1827027))) (node (node (lf 7379454317793767399558) (lf 3440943) (lf 1071947978161979430) (lf 7379454317793767399558)) (node (lf 101716705222821) (lf 139652205404244) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197695665) (lf 7379508373079091216430) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 1044913185855111182) (lf 1925283) (lf 1925283))) (node (node (lf 18143082815497) (lf 3342681) (lf 114361558040632) (lf 18143082815497)) (node (lf 97318524510375) (lf 7822284257551779889168) (lf 97318524510375) (lf 97318524510375)) (node (lf 128106595131529) (lf 7896161332227578953792) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 140751448211476) (lf 1941613) (lf 1941613))) (node (node (lf 47832446984211) (lf 1008913528579162128) (lf 1153055660864077932) (lf 47832446984211)) (node (lf 134702591025301) (lf 139650057568308) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 738665108095631368) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65428660084791) (lf 134152230699040) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 114360215863332) (lf 2617319431)) (node (lf 125906229436549) (lf 819754099167117364) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548467) (lf 8264961092519480180776) (lf 1548467) (lf 1548467)) (node (lf 1810645) (lf 891789696731185164) (lf 1810645) (lf 1810645))) (node (node (lf 42333143965709) (lf 3440955) (lf 140749837828152) (lf 42333143965709)) (node (lf 1400875) (lf 900803498022076432) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 9076626824669780443150) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638247921714299016) (lf 3195235) (lf 891820484265033796) (lf 7674638247921714299016)) (node (lf 8781505959233624260750) (lf 8265105194513416765456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 140746616168456) (lf 59928551661581) (lf 59928551661581)) (node (lf 909359) (lf 936838892513165334) (lf 909359) (lf 909359))) (node (node (lf 12282159239) (lf 116558433779779) (lf 12282159239) (lf 12282159239)) (node (lf 65424767508503) (lf 139651399745608) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 738665111585325064) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323383) (lf 1071964470836232224) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 548871) (lf 17248919741) (lf 1071984262045827104) (lf 548871)) (node (lf 85837127537679366701088780) (lf 900827138327379996) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9076653869361651925142) (lf 6641611578635998052380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1107982274484158472) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 22541129293831) (lf 3375389) (lf 114361021808678) (lf 22541129293831)) (node (lf 127005338427527) (lf 954868679756505152) (lf 127005338427527) (lf 127005338427527)) (node (lf 12684992669) (lf 7379508371979579588652) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348640) (lf 936849886958518284) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 112711552868493) (lf 3227975) (lf 135253890302070) (lf 112711552868493)) (node (lf 130304007577771) (lf 1144006673992843280) (lf 130304007577771) (lf 130304007577771)) (node (lf 6912811079) (lf 7822320306140008218676) (lf 6912811079) (lf 6912811079)) (node (lf 6912794663) (lf 9002749779680795328532) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182836931262867980292) (lf 3277173) (lf 1044949476047650886) (lf 10182836931262867980292)) (node (lf 7717969971) (lf 918826693161484328) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 17181311003) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 747687700647411744) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 882802294994272292) (lf 1335443)) (node (lf 122058542596238) (lf 810740295393411107) (lf 122058542596238) (lf 122058542596238)) (node (lf 106115288719513) (lf 7527091322972686172188) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007709) (lf 1153029265873731592) (lf 1007709) (lf 1007709))) (node (node (lf 110510650499205) (lf 3260711) (lf 9002893904764476096550) (lf 110510650499205)) (node (lf 57728185999369) (lf 954875284275494988) (lf 57728185999369) (lf 57728185999369)) (node (lf 2089151) (lf 7896107278036934131756) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 6789068429939049660430) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961448974183116652550) (lf 3391829) (lf 936856486981173304) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 7379508356586416799760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745221) (lf 1144026467752575030) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257833) (lf 1107982275289464852) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136316053) (lf 734172510832263184) (lf 140753327751276) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 864786796167823406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 9076428662987640897544) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 1044926379994693664) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 9076626836764408348708) (lf 11074084997)) (node (lf 88255274414894044227608610) (lf 1008900885470511148) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516157) (lf 1144026466007744540) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 140746615881736) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3391797) (lf 9076861025044543668262) (lf 9597722763)) (node (lf 128105521160357) (lf 139652339621974) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620231151792) (lf 7822239238048180518958) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8929278100447367282850) (lf 792723703900438542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724190736521) (lf 3473755) (lf 1071957873766629432) (lf 79724190736521)) (node (lf 131403519221927) (lf 7527172381168909221904) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560226109437932765320) (lf 1144037463540105280) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315497005) (lf 9076870022348193775636) (lf 7315497005) (lf 7315497005))) (node (node (lf 1252047979033059334) (lf 89620667891740) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 134702322458773) (lf 963870386016665654) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 891787497707929608) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798700558169410289718) (lf 114361557778464) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 1098992669294493732) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 954862082686738484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1466539) (lf 7527172394363048755240) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 1071933684510359564) (lf 1810589) (lf 1810589))) (node (node (lf 80999653353768227677749252) (lf 3350935) (lf 1044942877501489220) (lf 80999653353768227677749252)) (node (lf 15772000427) (lf 1008889889079164944) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 7896161322331974303790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 9076861011850404134926) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3178857) (lf 1153030369411907652) (lf 1204243)) (node (lf 106114751783081) (lf 774704908015599644) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724082885) (lf 11812167712) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983726) (lf 7305658333195195957270) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84122774184073) (lf 123155503644739) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 139651668181068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 6789149491433807593480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 1044943972181000224) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1106053) (lf 140753864720572) (lf 1108016358136594464) (lf 1106053)) (node (lf 103914386137229) (lf 954870333855924252) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558581) (lf 7527055294175667142684) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 936849886690082824) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9740061023700435124228) (lf 3490077) (lf 1098975077242667046) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 1008911880586788928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592311) (lf 8264952087519248678956) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 8707745985290935238668) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112711552966797) (lf 3375437) (lf 130853695766616) (lf 112711552966797)) (node (lf 103915728511141) (lf 7822194185559232315408) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575462789314) (lf 1144026467618357300) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 6789149498030877360148) (lf 15638257831) (lf 15638257831))) (node (node (lf 10182981059645553156100) (lf 3211639) (lf 1098987168514900038) (lf 10182981059645553156100)) (node (lf 12282388627) (lf 139649252261928) (lf 12282388627) (lf 12282388627)) (node (lf 5033746447) (lf 891820486613844036) (lf 5033746447) (lf 5033746447)) (node (lf 2007157) (lf 114360215437344) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 17249067233) (lf 1044931881579905060) (lf 872488965)) (node (lf 53330676293649) (lf 900812289283219496) (lf 53330676293649) (lf 53330676293649)) (node (lf 12416639129) (lf 1144014371379658780) (lf 12416639129) (lf 12416639129)) (node (lf 778267) (lf 8781541966586139164680) (lf 778267) (lf 778267))) (node (node (lf 92919001391241) (lf 3375405) (lf 8781541983078813581350) (lf 92919001391241)) (node (lf 92919941079177) (lf 139651668271180) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 1144026467081486380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 738668406630514702) (lf 1876163) (lf 1876163))) (node (node (lf 11745239183) (lf 3359063) (lf 1153029269094957112) (lf 11745239183)) (node (lf 61026049810471) (lf 8264952072126085890064) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614661) (lf 7527172407557188288576) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 828743701202665492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283269) (lf 819744752043212816) (lf 140753058463832) (lf 117110136283269)) (node (lf 101716973740181) (lf 1008901984243941422) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229187940496) (lf 792714907404632072) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547861) (lf 101166881374240) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 882795692824231972) (lf 13221601413)) (node (lf 99517413531813) (lf 139651064365100) (lf 99517413531813) (lf 99517413531813)) (node (lf 516147) (lf 1144031963565965340) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1153052355618258952) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624270987) (lf 3424567) (lf 882806693846089784) (lf 13624270987)) (node (lf 128104984289417) (lf 139653010710624) (lf 128104984289417) (lf 128104984289417)) (node (lf 565315) (lf 7379562416274619760686) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 6789149494732342476814) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059465) (lf 3375457) (lf 9076861034940148318264) (lf 114908697059465)) (node (lf 131403384971407) (lf 1144024266179149840) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 8265096220299510841420) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 96767089836054) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268893319) (lf 107213659242536) (lf 10268893319) (lf 10268893319)) (node (lf 9002839869819446395028) (lf 918839887301017664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 1071931485487104008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 1071957873766367264) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 1071946878650351652) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 139650057658420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362575917) (lf 8265060171711282511912) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 792723703766220812) (lf 778327) (lf 778327))) (node (node (lf 81000834017453136398098436) (lf 3473729) (lf 140750643134532) (lf 81000834017453136398098436)) (node (lf 1417261) (lf 6420169578360718196752) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 1144031964773924910) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 114359141662740) (lf 16443547813) (lf 16443547813))) (node (node (lf 82814444134824463330082835) (lf 3342697) (lf 140751448604740) (lf 82814444134824463330082835)) (node (lf 97318390276241) (lf 864776900563173404) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510062301381) (lf 5905842203) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983726) (lf 828759098526203926) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 828746454143238280) (lf 17046896707) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669491) (lf 139652339269718) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254343) (lf 8781397851398063046664) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 140750776483872) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1597573) (lf 141304358953183) (lf 7231871364596804927524) (lf 1597573)) (node (lf 120958896808076) (lf 1008895937198424092) (lf 120958896808076) (lf 120958896808076)) (node (lf 1405154423445291048) (lf 1144009973333082140) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 53332287348809) (lf 9076626821371245559816) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9740205152083120300038) (lf 3195173) (lf 7305739406784581795878) (lf 9740205152083120300038)) (node (lf 22542605918217) (lf 139651064528960) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 8264961094718503436332) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668560) (lf 140751448145932) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 1099005864239333480) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 6641611572038928285712) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575395639430) (lf 1144037462734798900) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 8781397857995132813332) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626131) (lf 3342711) (lf 9076861042636729712710) (lf 99516339626131)) (node (lf 31339638579237) (lf 864785696656195628) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504253957554880526) (lf 130855843250203) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 13724904574675183108148) (lf 1107975676205760544) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409392645) (lf 17248821441) (lf 1107982276363206692) (lf 1409392645)) (node (lf 1351843) (lf 1008898686447255592) (lf 1351843) (lf 1351843)) (node (lf 101716973658265) (lf 7896071240443822080028) (lf 101716973658265) (lf 101716973658265)) (node (lf 104576584825608356753915930) (lf 114358336815112) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 6198790635083801870468) (lf 3506477) (lf 1071971071664439334) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 1008922871206674499) (lf 128104984289447) (lf 128104984289447)) (node (lf 1441187618913452064) (lf 1144031964639707180) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1892547) (lf 882783596853854222) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 3178841) (lf 8781541992974418231352) (lf 1187857)) (node (lf 11142328850567594852390) (lf 7896026197850478526480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912455614601) (lf 7822338327135587500096) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 9076626827968315326484) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 918813493921603600) (lf 140753863868504) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 900818891721736244) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 9002677715489687502856) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 11811880992) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7231862348606289805445) (lf 3211529) (lf 891802892078989348) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 1008901980485607470) (lf 125906229469349) (lf 125906229469349)) (node (lf 417835) (lf 8264925063722461151272) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 738667307118886924) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888523) (lf 3277113) (lf 1044936280431722552) (lf 24740957888523)) (node (lf 8560081976655523119240) (lf 783709907710230544) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1614019) (lf 8265006131814288850990) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1044931880103510030) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 3490145) (lf 1153052358839484472) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 1144026465202438160) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 1144031967324061780) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 1071939182068498454) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879239) (lf 105564056256576) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772796967) (lf 139650862874688) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 792723703497785352) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 891820483057057824) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10134610055) (lf 3178773) (lf 9076861023945032040484) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 954870335600754742) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4094009373) (lf 1144037461929492520) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 747674509863337996) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3178821) (lf 1098987172541661254) (lf 95118293049483)) (node (lf 59926403915789) (lf 7379400270195359711248) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 1144014372990271540) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 792723704303091732) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013723795) (lf 3408241) (lf 1098986069003272260) (lf 12013723795)) (node (lf 864788446912544936) (lf 963856092365504540) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 121510062301325) (lf 135248185573408) (lf 121510062301325) (lf 121510062301325)) (node (lf 24696963176) (lf 140749300744214) (lf 24696963176) (lf 24696963176))) (node (node (lf 101165338640520) (lf 783715955829489692) (lf 101165338640520) (lf 101165338640520)) (node (lf 135802102669479) (lf 6641602571436743295004) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 828759097586679816) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248886969) (lf 134154378182688) (lf 17248886969) (lf 17248886969)))))) (node (node (node (node (node (lf 548869) (lf 140753864818872) (lf 134148203937824) (lf 548869)) (node (lf 18143888187405) (lf 864780749122306076) (lf 18143888187405) (lf 18143888187405)) (node (lf 135801968320663) (lf 7895981168451274506268) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1044931879700856840) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13356032135) (lf 3162391) (lf 828759099599945766) (lf 13356032135)) (node (lf 127005875314855) (lf 139651064447030) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058221) (lf 1144009974406823980) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 114361021595660) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112709673787525) (lf 3342661) (lf 129756332163180) (lf 112709673787525)) (node (lf 11068532865973856010252) (lf 1144000076922978320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8412670172895966150788) (lf 8265006135112823734324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 738671708655091732) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004465171) (lf 3539315) (lf 1153051260133146692) (lf 29139004465171)) (node (lf 1466419) (lf 819747501359153192) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 13960085627) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395719213236274) (lf 140751448227862) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1204363) (lf 1153061708850118846) (lf 9002758795676143108132) (lf 1204363)) (node (lf 14899396750) (lf 139651064234012) (lf 14899396750) (lf 14899396750)) (node (lf 101717107974297) (lf 8264952078723155656732) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549291054346960968) (lf 8560172030501967134728) (lf 1549291054346960968) (lf 1549291054346960968))) (node (node (lf 110511187370119) (lf 3162407) (lf 1153022670817132582) (lf 110511187370119)) (node (lf 31338833158153) (lf 139651399090243) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325175) (lf 7896071249239915102252) (lf 17114325175) (lf 17114325175)) (node (lf 827427) (lf 1153052355886694412) (lf 827427) (lf 827427))) (node (node (lf 3154255887) (lf 3490127) (lf 140753864360052) (lf 3154255887)) (node (lf 8707709976289488486564) (lf 1144009972527775760) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745223) (lf 7822338321638029361206) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 96766956077076) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525703317) (lf 3383707) (lf 134154378182744) (lf 117108525703317)) (node (lf 64325255864357) (lf 139649520697388) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 1108015258960576620) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662517) (lf 891803990382395424) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 828752497295687716) (lf 4630814725)) (node (lf 29140078370853) (lf 819749701120606252) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953526425) (lf 7822338307344378200092) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 1071931485487562760) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793767399556) (lf 3457327) (lf 1098969576328855590) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 1008923970718318659) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194305118384) (lf 7896017207143898185774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1062927584633028622) (lf 1990851) (lf 1990851))) (node (node (lf 1224996691971784716) (lf 3359067) (lf 1107999869891428408) (lf 1224996691971784716)) (node (lf 97318524510351) (lf 7896071233846752313360) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035209) (lf 1144030866470240320) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 1044916484390453268) (lf 7315742765) (lf 7315742765))) (node (node (lf 1252030384766599174) (lf 139648916652048) (lf 1153056760375722092) (lf 1252030384766599174)) (node (lf 103915996881045) (lf 900819991233364022) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 747672307484590088) (lf 1744981) (lf 1744981)) (node (lf 1684411689229664342) (lf 135251742343200) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 4764803079) (lf 3195149) (lf 1044949473765949476) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 864790095440904244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548459) (lf 7379562412976084877352) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 114358604791820) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3473723) (lf 891820490170613828) (lf 42334217707533)) (node (lf 3154485291) (lf 918817896531591184) (lf 3154485291) (lf 3154485291)) (node (lf 46734412161093) (lf 1144024268192415790) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1153022669206519822) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845489248256140) (lf 3260771) (lf 8560181070686570725444) (lf 936845489248256140)) (node (lf 97318524526761) (lf 1144031962760658960) (lf 97318524526761) (lf 97318524526761)) (node (lf 12249124504285601153092) (lf 96766419492876) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140203773485231) (lf 738672808166719510) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 116561320018004) (lf 14429642887) (lf 14429642887)) (node (lf 30239992635415) (lf 954875281389813836) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 9076536749378697986056) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 1107993268392067104) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 155659) (lf 16443613373) (lf 1108013059601661984) (lf 155659)) (node (lf 85837127663781805736280084) (lf 918823944650850332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9076626847213796245654) (lf 6715398554930970476572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 140749300629512) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 40133315338247) (lf 3391773) (lf 96768164036646) (lf 40133315338247)) (node (lf 6715398561535624495238) (lf 954870336271843392) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1548461) (lf 7527082324569524437036) (lf 1548461) (lf 1548461)) (node (lf 1585320401457315872) (lf 8781478918390379118604) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 95118293049477) (lf 3260743) (lf 17181573296) (lf 95118293049477)) (node (lf 95119232770189) (lf 6420241635954756255760) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 7896107282434980642868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 9076536755975767752724) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981046450943836164) (lf 3309941) (lf 1098992671576195142) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 954855490180513832) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 17181311099) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 96768029392928) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 2105599) (lf 891809494249029668) (lf 1597587)) (node (lf 35736342732817) (lf 810740302842593320) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953526455) (lf 7822239228152575868956) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 936857583271591944) (lf 761883) (lf 761883))) (node (node (lf 92919001325701) (lf 3309863) (lf 1153029267886997542) (lf 92919001325701)) (node (lf 10920724715757726105608) (lf 1008918477656555596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1581121) (lf 1144024268058198060) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9076464695083194810382) (lf 1892581) (lf 1892581))) (node (node (lf 9731956875) (lf 3424597) (lf 882806687940509752) (lf 9731956875)) (node (lf 8707709976289488437388) (lf 7527082309176361648144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166948361) (lf 1144030865799151670) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 140749300727828) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626117) (lf 702640711203520528) (lf 140753461969006) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 900815593186852910) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912656949392) (lf 1152998479547695112) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007269) (lf 1062940778772611104) (lf 2007269) (lf 2007269)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1153022670682914852) (lf 13221568645)) (node (lf 88255274378863047984037892) (lf 1008900880973979692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 499755) (lf 8265096193911231774748) (lf 499755) (lf 499755)) (node (lf 6510321749) (lf 9076861008551869251592) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476770955) (lf 3424565) (lf 9076870032243798425638) (lf 11476770955)) (node (lf 128104447385737) (lf 139653009899555) (lf 128104447385737) (lf 128104447385737)) (node (lf 1153027620231119024) (lf 7896026214343152943150) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 936838891976294414) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015053) (lf 3490139) (lf 1098979471933505592) (lf 97316511015053)) (node (lf 105015240155279) (lf 7822320286348798918672) (lf 105015240155279) (lf 105015240155279)) (node (lf 1044945627757707400) (lf 1144026468960534600) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429720636300764741676) (lf 9076897043945958047764) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10268893331) (lf 85772108062748) (lf 10268893331) (lf 10268893331)) (node (lf 6936804533563976614036) (lf 1008906382290452534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 114358336356360) (lf 48933972254741) (lf 48933972254741)) (node (lf 1684411688424226870) (lf 101160975794208) (lf 1684411688424226870) (lf 1684411688424226870)))) (node (node (node (lf 2617434119) (lf 3260687) (lf 1107999868549251108) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 963877534721294388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 104466222563498) (lf 7822320299542938452008) (lf 104466222563498) (lf 104466222563498)) (node (lf 1826911) (lf 1098955282677235724) (lf 1826911) (lf 1826911))) (node (node (lf 81000833945388945089052676) (lf 3375425) (lf 1062957276011003972) (lf 81000833945388945089052676)) (node (lf 11745452171) (lf 139648178454544) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 8265096203806836424750) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 9076897040647423164430) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3211625) (lf 114362363347012) (lf 1543675923)) (node (lf 97318524493969) (lf 783712107270357020) (lf 97318524493969) (lf 97318524493969)) (node (lf 130305886871749) (lf 101163324604448) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 747680007421476886) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462613) (lf 123158389784672) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 1008922874964869204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653250196) (lf 7231871349203642138632) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896633) (lf 1062958370958917664) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1138821) (lf 140753327849660) (lf 1108019656671526944) (lf 1138821)) (node (lf 103364630315148) (lf 963859940924637212) (lf 103364630315148) (lf 103364630315148)) (node (lf 31339772813353) (lf 7822203199355556839452) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553853078) (lf 828737104132898824) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 9740205138888510980100) (lf 3522845) (lf 1107982276497424422) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 1008913531800387648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592303) (lf 1144013272941756460) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 1153030365653811212) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 6346382602072256233604) (lf 3391821) (lf 134152230699096) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 7895981161854204739600) (lf 97318390243469) (lf 97318390243469)) (node (lf 963880284776317062) (lf 8265096207105371308084) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 7231871355800711905300) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657363) (lf 3252619) (lf 1107994367903858758) (lf 86321931657363)) (node (lf 16308953267) (lf 783720903363379244) (lf 16308953267) (lf 16308953267)) (node (lf 7449698319) (lf 114362363183131) (lf 7449698319) (lf 7449698319)) (node (lf 1675403390463279188) (lf 90165859352608) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1409359877) (lf 17249067201) (lf 1062946280089419812) (lf 1409359877)) (node (lf 1297071879269613584) (lf 954870334661230632) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 106115288703145) (lf 7379562406379015110684) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007699) (lf 9002902895471056437256) (lf 1007699) (lf 1007699))) (node (node (lf 110511187435657) (lf 3391789) (lf 9002902911963730853926) (lf 110511187435657)) (node (lf 128104447402149) (lf 139651667558467) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238779568160) (lf 8265096202707324796972) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 747675606019473422) (lf 1876131) (lf 1876131))) (node (node (lf 11745222795) (lf 3408215) (lf 936857586492817464) (lf 11745222795)) (node (lf 34637770711055) (lf 1144013271062708240) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 8707691946493453205524) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 864780748316999696) (lf 1108015258624950360) (lf 6641530511650192507012)) (node (lf 99517816152213) (lf 139649654915118) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 6789068426640514777096) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 107763951239200) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8707745998485074772004) (lf 11074183301)) (node (lf 95119098552453) (lf 864786796906020910) (lf 95119098552453) (lf 95119098552453)) (node (lf 516139) (lf 1144037461124186140) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 9076897037348888281096) (lf 6241820701) (lf 6241820701))) (node (node (lf 909820592747806859) (lf 3473719) (lf 891813893100847160) (lf 909820592747806859)) (node (lf 128105521160329) (lf 702645114417414160) (lf 128105521160329) (lf 128105521160329)) (node (lf 581699) (lf 7527136368864564609070) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 747675609374965774) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559503) (lf 3408225) (lf 1153051259327840312) (lf 114910844559503)) (node (lf 131403384938639) (lf 7822338300747308433424) (lf 131403384938639) (lf 131403384938639)) (node (lf 630859) (lf 1144030867275546700) (lf 630859) (lf 630859)) (node (lf 15906676941) (lf 891795194289324054) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282175639) (lf 94568939978796) (lf 12282175639) (lf 12282175639)) (node (lf 9002857884217955877012) (lf 954868684320047168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 1107960283042938888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 1098979471933243424) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 1098968476817227812) (lf 10134560903)) (node (lf 88859811120685952419553314) (lf 139651064430644) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575901) (lf 1144026466813050920) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 7305649320498383061004) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720907) (lf 3506497) (lf 114362498285638) (lf 86321394720907)) (node (lf 24741897609229) (lf 6641530507245635469328) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713432342661) (lf 1144037462332145710) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1107966880112705556) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 3244397) (lf 1044942872669519940) (lf 10134659219)) (node (lf 106114751766673) (lf 900805697582202908) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323589) (lf 8255111200) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976937) (lf 114361021677590) (lf 7449976937) (lf 7449976937))) (node (node (lf 84122707067016) (lf 17047249048) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015777091751) (lf 139653010358368) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 9002758780282980319240) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985321) (lf 13959364640) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1138823) (lf 141304358887647) (lf 7305658340891777351716) (lf 1138823)) (node (lf 990895282651824268) (lf 1008892084880957468) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1405158271937331240) (lf 6715425576528734748700) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 53332287332425) (lf 1153022668803866632) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 9740205152083120300036) (lf 3227941) (lf 828753596807315494) (lf 9740205152083120300036)) (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 1581247) (lf 1144014372453400620) (lf 1581247) (lf 1581247)) (node (lf 140752589652176) (lf 1044912086343942156) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7527046286980775231620) (lf 3539277) (lf 140753059053672) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 7084333429808762830864) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9002758786880050085908) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525670547) (lf 3449251) (lf 1153055658313941062) (lf 117108525670547)) (node (lf 29140480991253) (lf 918828892184739884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1504262753647902734) (lf 130855843356782) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 13724904574675183108148) (lf 140748494503968) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483134469) (lf 17248821441) (lf 140749300858916) (lf 2483134469)) (node (lf 1368227) (lf 1008898681950724136) (lf 1368227) (lf 1368227)) (node (lf 12416622761) (lf 8265006121918684200988) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 1044949471886901256) (lf 1827037) (lf 1827037))) (node (node (lf 7379382255801213173892) (lf 3522861) (lf 140751448358950) (lf 7379382255801213173892)) (node (lf 101716168335497) (lf 1008922877850550356) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691389105) (lf 1144037462197927980) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892515) (lf 891790796242812942) (lf 1892515) (lf 1892515))) (node (node (lf 9346855575561) (lf 3211609) (lf 9002902921859335503928) (lf 9346855575561)) (node (lf 11142328842320922066958) (lf 8264961079325340647440) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595147913) (lf 7896125303430559924288) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1153022669609173012) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 954842291477438480) (lf 9076861061328427384936) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 918833290231250996) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 9076464691784659927048) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 127555160834080) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1105927) (lf 3227913) (lf 9002902910864219226148) (lf 1105927)) (node (lf 99517413499013) (lf 1008913530592428078) (lf 99517413499013) (lf 99517413499013)) (node (lf 1007659) (lf 7379508369780556333096) (lf 1007659) (lf 1007659)) (node (lf 1843421) (lf 747674506507845644) (lf 1843421) (lf 1843421))) (node (node (lf 42334217674763) (lf 3309881) (lf 1071957878195994680) (lf 42334217674763)) (node (lf 8560118005452542083208) (lf 810731505474502672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630403) (lf 1144019870145839150) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1071953477867782158) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559497) (lf 3514795) (lf 9076897063737167347768) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 7896161305839299887120) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1144037464882282580) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 1107967979624333334) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118209782161559) (lf 105563317362752) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930791) (lf 954873082366558280) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 7231862342004387381256) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 114362363183136) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208351879) (lf 3195157) (lf 1153051257985663012) (lf 11208351879)) (node (lf 100617059377319) (lf 963877534855512118) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559221) (lf 6641611587432091074604) (lf 12953559221) (lf 12953559221)) (node (lf 1827031) (lf 9076545758776975998988) (lf 1827031) (lf 1827031))) (node (node (lf 112710479093899) (lf 3195205) (lf 1107994371796418630) (lf 112710479093899)) (node (lf 11068316684945203691532) (lf 7526974222785304559632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8412670172896167502018) (lf 7379562419573154644020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 6789140490831622602772) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161207443) (lf 3457393) (lf 1107993268392230980) (lf 14161207443)) (node (lf 797232803100295312) (lf 1008892088639291420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306155323533) (lf 17180876832) (lf 130306155323533) (lf 130306155323533)) (node (lf 24696946792) (lf 8781478923887937257494) (lf 24696946792) (lf 24696946792))) (node (node (lf 101165338624136) (lf 783712101566103580) (lf 101165338624136) (lf 101165338624136)) (node (lf 135802102669463) (lf 6715389547731715719196) (lf 135802102669463) (lf 135802102669463)) (node (lf 103366625961301253300994070) (lf 882802293115224072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153056760913526968) (lf 135253889826848) (lf 1153056760913526968) (lf 1153056760913526968)))))) (node (node (node (node (node (lf 155655) (lf 1007731) (lf 135247849783328) (lf 155655)) (node (lf 33537050976269) (lf 864776894858919964) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010591510958326464662) (lf 8264916049926136627228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1071953477465128968) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 7305658333200028598407) (lf 3277079) (lf 882802295128490022) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 900827140743299136) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058205) (lf 6715425585324827770924) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517664) (lf 140749300662284) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 95118293082253) (lf 3162439) (lf 130855843790958) (lf 95118293082253)) (node (lf 97318390292645) (lf 6641584550441164013584) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 1144019870548492340) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 8707601874500905631764) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190509587) (lf 3178869) (lf 1153055658179723332) (lf 46731190509587)) (node (lf 3691421747) (lf 864783497632940072) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 130853695766555) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 140747555405846) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1335435) (lf 1153061708849987774) (lf 9076545771971115532324) (lf 1335435)) (node (lf 14899724438) (lf 774711505823563816) (lf 14899724438) (lf 14899724438)) (node (lf 12416639157) (lf 1144013271868014620) (lf 12416639157) (lf 12416639157)) (node (lf 778333) (lf 9002893888271801679880) (lf 778333) (lf 778333))) (node (node (lf 110512261111943) (lf 3211559) (lf 7305793449980110340134) (lf 110512261111943)) (node (lf 57728185999397) (lf 139651400097864) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564847) (lf 8265006130714777223212) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 666610812324053006) (lf 942183) (lf 942183))) (node (node (lf 3154239499) (lf 3539279) (lf 140753998577782) (lf 3154239499)) (node (lf 8707655931444491223180) (lf 6715425569931664982032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166964745) (lf 7896125297933001785398) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282128667113555558440) (lf 1044931880506163220) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190661) (lf 17047248931) (lf 17181573208) (lf 99516071190661)) (node (lf 64325255864341) (lf 810743600639279150) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724066449) (lf 630578716770140168) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662549) (lf 114360349671456) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 8781478931584518651940) (lf 9463472261)) (node (lf 29139809902597) (lf 864785697394393132) (lf 29139809902597) (lf 29139809902597)) (node (lf 12416524441) (lf 7896125283639350624284) (lf 12416524441) (lf 12416524441)) (node (lf 1728715) (lf 1098953083654438920) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3506479) (lf 1107976775717814310) (lf 1138699)) (node (lf 128104984289445) (lf 1008923977362178134) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595545776) (lf 8264952088618760306734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990819) (lf 1071934784021987342) (lf 1990819) (lf 1990819))) (node (node (lf 1224996691971784712) (lf 3391835) (lf 140751448506424) (lf 1224996691971784712)) (node (lf 105015240155303) (lf 8265006115321614434320) (lf 105015240155303) (lf 105015240155303)) (node (lf 1044949476249747652) (lf 8265105220901695832128) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 59930564993069) (lf 140747421188116) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1252047976952643590) (lf 139647640952848) (lf 9076897093423981297774) (lf 1252047976952643590)) (node (lf 134702859460773) (lf 918834389742878774) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 96766150311944) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684411689229664310) (lf 17181311008) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 1543626759) (lf 3244301) (lf 1062963872275464228) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 900818892459933748) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 76971719786508) (lf 1810637) (lf 1810637))) (node (node (lf 24740957888517) (lf 3506491) (lf 114362364067908) (lf 24740957888517)) (node (lf 11745468587) (lf 954846693550620688) (lf 11745468587) (lf 11745468587)) (node (lf 55531042086981) (lf 8265060175009817395246) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 882783598196326414) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845489248256136) (lf 3309923) (lf 9002902928456405270596) (lf 936845489248256136)) (node (lf 106114751783085) (lf 1144037460318879760) (lf 106114751783085) (lf 106114751783085)) (node (lf 12249052438445024641036) (lf 114358605537292) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773452463) (lf 9076536757075279380502) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905047) (lf 117657945423939) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 963882480644571212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 1153011673687425032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 114362497417248) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 286739) (lf 140753864851676) (lf 1108015258624950304) (lf 286739)) (node (lf 85837127663781805736280076) (lf 918820090991370268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9076653869361651826838) (lf 7084333436405832597532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 7231952413996934955016) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 40133315338245) (lf 3440925) (lf 1044931881714122790) (lf 40133315338245)) (node (lf 8486322024707362447522) (lf 963875879145463872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548445) (lf 7822230229749414133804) (lf 1548445) (lf 1548445)) (node (lf 1585320401323098144) (lf 9076626823570268815372) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 112710479093893) (lf 3293511) (lf 127555160834136) (lf 112710479093893)) (node (lf 130303739125925) (lf 6641602564839673528336) (lf 130303739125925) (lf 130303739125925)) (node (lf 127008023060679) (lf 7822338320538517733428) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1153011674492731412) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981059645553156114) (lf 3342709) (lf 140751448621126) (lf 10182981059645553156114)) (node (lf 12148170899) (lf 963862689435271208) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1071957874639224888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16309182643) (lf 828752495148040224) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7158066364012550996100) (lf 17249067233) (lf 114361021792292) (lf 7158066364012550996100)) (node (lf 53328528777233) (lf 819747502097350696) (lf 53328528777233) (lf 53328528777233)) (node (lf 101717107875993) (lf 7896026204447548293148) (lf 101717107875993) (lf 101717107875993)) (node (lf 778315) (lf 891787498916200456) (lf 778315) (lf 778315))) (node (node (lf 110511187370117) (lf 3326247) (lf 936857585284857894) (lf 110511187370117)) (node (lf 97318121824421) (lf 1008918473160097859) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738356228129) (lf 7896125292435443646508) (lf 35738356228129) (lf 35738356228129)) (node (lf 1925349) (lf 675618011578810382) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387275) (lf 3473749) (lf 9002893914660080746552) (lf 96216999387275)) (node (lf 1433647) (lf 7822230214356251344912) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 1144031965310795830) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 7231952420594004721684) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108525670533) (lf 878287698908119056) (lf 140753864622196) (lf 117108525670533)) (node (lf 93091568025198314593337364) (lf 918829991696367662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734800) (lf 1152999579059339272) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007253) (lf 1071947978161569824) (lf 2007253) (lf 2007253)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 1008913530458210348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 499739) (lf 1144030864054321180) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 1153051256106614792) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624254603) (lf 3522869) (lf 1153052357631524902) (lf 13624254603)) (node (lf 101716705222793) (lf 139653010448480) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620096901296) (lf 8264961095818015064110) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315726437) (lf 738668410120208398) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059469) (lf 3539291) (lf 1107986671322464312) (lf 114908697059469)) (node (lf 131403519221903) (lf 7896107262643771342864) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747592) (lf 1144030867007111240) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726093) (lf 1153055654958497812) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615582834835) (lf 107212853936156) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 139650191786038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 74772696530952) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783987) (lf 1044936275599491104) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 140751448342564) (lf 4764917767)) (node (lf 1368103) (lf 1008905283517022260) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 7896107275837910876200) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1107962482066194444) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 1098986073030033476) (lf 81000834017446539126980612)) (node (lf 15772016811) (lf 6198808649475800924176) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 1144030865262280750) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 96766955618324) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422740499) (lf 3260777) (lf 1044949475913433156) (lf 3422740499)) (node (lf 106114751783057) (lf 810733705034629148) (lf 106114751783057) (lf 106114751783057)) (node (lf 112713566560397) (lf 13958905883) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663150) (lf 8781397859094644441110) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 101715094462601) (lf 17046896675) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 139652205051988) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 1071965570347876384) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1204357) (lf 134156258083004) (lf 140753998102560) (lf 1204357)) (node (lf 120956816359564) (lf 963856087936163868) (lf 120956816359564) (lf 120956816359564)) (node (lf 35737953558569) (lf 7895990175650529263644) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 8781478916191355863048) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 79791760605864921497911300) (lf 3244321) (lf 140749300875302) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 139650862964800) (lf 1384489) (lf 1384489)) (node (lf 4228309039) (lf 7822239236948668891180) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668572) (lf 114358605250572) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7526974222789667537028) (lf 3440973) (lf 135251742343256) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 8264916043329066860560) (lf 130304007577765) (lf 130304007577765)) (node (lf 1035937878814244998) (lf 1144030865664933940) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 7305658332095684329492) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190675) (lf 3277175) (lf 140750776631366) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 810742501127651372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 114362363633732) (lf 7449665551) (lf 7449665551)) (node (lf 1675403390463279156) (lf 1044925280483049504) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 2483101701) (lf 2105569) (lf 1071953479344177188) (lf 2483101701)) (node (lf 303139) (lf 963877533915988008) (lf 303139) (lf 303139)) (node (lf 106115288703129) (lf 7527136358968959959068) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007691) (lf 9076689871766028861448) (lf 1007691) (lf 1007691))) (node (node (lf 110512261177481) (lf 3440941) (lf 9076689888258703278118) (lf 110512261177481)) (node (lf 101716705222823) (lf 139651668533324) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187619047702560) (lf 1144030865128063020) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925351) (lf 96766552965134) (lf 1925351) (lf 1925351))) (node (node (lf 11745222791) (lf 3424599) (lf 891813887195267128) (lf 11745222791)) (node (lf 61026049777679) (lf 7379517363785671557136) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 7896107289032050409536) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 8781478922788425629716) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 900809545336029200) (lf 140753326932056) (lf 7822122132367603810436)) (node (lf 134702322573477) (lf 819754098428919860) (lf 134702322573477) (lf 134702322573477)) (node (lf 5704933395) (lf 7231790284410349322248) (lf 5704933395) (lf 5704933395)) (node (lf 16443416757) (lf 108863462883360) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 1153029267752779812) (lf 13221666949)) (node (lf 125905692598437) (lf 900815587818102830) (lf 125905692598437) (lf 125905692598437)) (node (lf 516123) (lf 7379472340983537303592) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 1153055654153191432) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3178809) (lf 114361558761528) (lf 1155085)) (node (lf 6789194545579406164104) (lf 756688309945958416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 614467) (lf 7822284274044454305838) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 114361021612046) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316510998665) (lf 3440993) (lf 9003083065844430651448) (lf 97316510998665)) (node (lf 131404458745999) (lf 7896125277042280857616) (lf 131404458745999) (lf 131404458745999)) (node (lf 876619) (lf 1144031966787190860) (lf 876619) (lf 876619)) (node (lf 15906676909) (lf 114359275880470) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429659287) (lf 98966986489908) (lf 14429659287) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 963875883574804544) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 140746615422984) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 1107986671322202144) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208302727) (lf 3424531) (lf 1107975676206186532) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 864791194952532022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4094074925) (lf 1144030864859627560) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 936838891842076684) (lf 17114603743) (lf 17114603743))) (node (node (lf 95117487743115) (lf 3522881) (lf 108863463030854) (lf 95117487743115)) (node (lf 59926403964965) (lf 6715317483540607893520) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111478853765) (lf 7084369478396991160372) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 140747420729364) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 3285391) (lf 1062957271447437380) (lf 12013707411)) (node (lf 106114751733905) (lf 918820096091717660) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912724033677) (lf 130850138996768) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370664) (lf 96767090294806) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 101165338640532) (lf 756694358065217564) (lf 101165338640532) (lf 101165338640532)) (node (lf 105015777091735) (lf 8264898035527627112476) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426915254295) (lf 9076545756577952743432) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985273) (lf 127557308317728) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1204359) (lf 140204310388959) (lf 936839992964333604) (lf 1204359)) (node (lf 12819030159) (lf 1008913529384468508) (lf 12819030159) (lf 12819030159)) (node (lf 1405158271937314856) (lf 7084360458003596869660) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1549291054346977364) (lf 7305793433487435923464) (lf 1549291054346977364) (lf 1549291054346977364))) (node (node (lf 84122371432583) (lf 3260709) (lf 8781478932684030279718) (lf 84122371432583)) (node (lf 31338833174537) (lf 963880284506996808) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114341567) (lf 7379562415175108132908) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 140746884317196) (lf 843877) (lf 843877))) (node (node (lf 7527046286980976582788) (lf 3359055) (lf 1108015262517346412) (lf 7527046286980976582788)) (node (lf 130304812884133) (lf 7527055287578597376016) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964805) (lf 8265006136212335362102) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 9076545763175022510100) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283283) (lf 3187075) (lf 127557308317784) (lf 117110136283283)) (node (lf 64324987412517) (lf 954857689203769388) (lf 64324987412517) (lf 64324987412517)) (node (lf 1504262754990112782) (lf 130850138996824) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 1675403389523623988) (lf 96768163627040) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 7231952429390097743908) (lf 4630618117)) (node (lf 1400995) (lf 1008913530189774888) (lf 1400995) (lf 1400995)) (node (lf 12416622745) (lf 1144019868937879580) (lf 12416622745) (lf 12416622745)) (node (lf 1810643) (lf 1098992667415445512) (lf 1810643) (lf 1810643))) (node (node (lf 7379454313395251101828) (lf 3359023) (lf 1044926379995103270) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 139652205142100) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115557171377) (lf 6715425586424339398702) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 114358739009550) (lf 1990891) (lf 1990891))) (node (node (lf 18143082831885) (lf 3277145) (lf 9076689898154307928120) (lf 18143082831885)) (node (lf 11142328850567594852366) (lf 1144014370574352400) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 8265060184905422045248) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 9076680871163843870740) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 1008895936393117712) (lf 9076870070726705397868) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 963869286505037876) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 1153002877594271752) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 129754184122400) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1006706695) (lf 3260681) (lf 9076689887159191650340) (lf 1006706695)) (node (lf 125906229502117) (lf 139649655005230) (lf 125906229502117) (lf 125906229502117)) (node (lf 94905178124558540946620442) (lf 8264952085320225423400) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 96766418747404) (lf 15101304989) (lf 15101304989))) (node (node (lf 15944059559941) (lf 3359035) (lf 1098979475960266808) (lf 15944059559941)) (node (lf 8560118009301034123400) (lf 819738704729260048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663171) (lf 7822320302841473335342) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 140749300678670) (lf 7852564517) (lf 7852564517))) (node (node (lf 792713258540826760) (lf 3539297) (lf 1153055657374416952) (lf 792713258540826760)) (node (lf 8781505959783715651726) (lf 8265096187314162008080) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 1144037465016500310) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 792723704437309462) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 107215269855296) (lf 12282159251) (lf 12282159251)) (node (lf 31339772698647) (lf 963880281621315656) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 7305649318299359805448) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 107758045659168) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355835527) (lf 3277077) (lf 9076870031144286797860) (lf 13355835527)) (node (lf 96218610196615) (lf 1008906383028650038) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559213) (lf 7822203208151649861676) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 828759097855115276) (lf 2089183) (lf 2089183))) (node (node (lf 112711552835723) (lf 3227973) (lf 140750777352262) (lf 112711552835723)) (node (lf 11068532865973856059428) (lf 7822122127965194256400) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7822338331541218279556) (lf 7527136372163099492404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 7231862348601457147924) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161436819) (lf 3482023) (lf 140750642413636) (lf 14161436819)) (node (lf 864788446912544912) (lf 139648446955548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960629957) (lf 114360215437339) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 1153022669743390742) (lf 1990771) (lf 1990771))) (node (node (lf 237595) (lf 810737553593761820) (lf 237595) (lf 237595)) (node (lf 100617327796375) (lf 7084324429206577840156) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 891809492369981448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999134904) (lf 17181573152) (lf 140753999134904) (lf 140753999134904)))))))
set_option maxRecDepth 524288 in
private def p41513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe415786fb1f963e4c451c6d510931c9c4b6896f108a212444d88db049a107417984ad06fd22060a1808b011a018c02f805d1102228c7538bc51d893a9e9408faa978b08f438f83491d8614e415d8ea72565228e44084dd1fda050c045808d00c601744518fad245a3e8c299851503ce075c5e24fad80ba3b16924871f1d83137475dc1e70a35228e44081430116023409d806300be228c9168fac9d670adc1fc829291470d2438f805d114649ba753d2670525228e11e85331d823aec451924524ee3acc2b18ea7055e3b1402a83170dde09a2440c4dd0286022c046806300ca01747cf871f2502146c9378fbd1f7617bc29986fb1f6a228c93c92331f1a17142e58eef1f8605d402a83cb03764aa40ee9250909b129441245dd909a22022ecc5d90bba192295ec23d0e260aec14849918b8a140a420c8d711b62104424899112de4aee3e586a10e4d49e6005800124f14ae61ca846ca56f19842c552b58f6e2002959c4dd0a721c4428c52b1871a1022957c0570bc206ea956c6f100b20c4c1e3826ca5574a2446c52a1933e25aa94fc849127e1882003c00700024a7c20d529785e60dfa941c17503d1499e0ee8b88a4bf25dc46d4fed82860184031805f00ba0f647f692671d5e3d447a9834924913fb61ec814301160234031806500be017400480011fce3af47db8fa5069208f414a828d0d5a1adc37c87190e260abc7f78feb1f221b54451872724be25b4422889b049a0bcc17d92a11fd9499e0a1808b011a04ec031805f00ba13749558fa71d6a3e7c933813904420054069922d1f4614cc93785150d5a181428085730c9148b602e8fa925023eac26e813b245a3ebc38b851b0c164a0c37e8fb0a4cf4aac031814300ba3e9c02f8eb51f524a047d58f9f0116023409d834f1f5e48b47d6d2670a664a5c3ba8faca45b01749408fab0df6137409d92830a361ab435b871b1f6248b42b0856311463eb47c583170eb94a0e02e92811f561b4c2f7860b25063ec2955c3d90286017c02e924925563ee41a48ebea55701741ec92490e3e050c031805f2556499c299926ea5570f6402e823d0e3e0a4c92481430116023402f92a906960d2415d82af1d8e3b0c4518eb2a5531c7c26e81430116023409d805f00ba3adc1aa92810a363f047de85ef0c161b4c37d8fbb1f8a4a0e916856125061c9a953c6230d0216ba952c4db0476016401752a3876e0f1c23652a18aea1d7294fc19110fa236294ec5c50c414a6e29a927ea5331bb42bf8504a52f15d42d65295a51e1c9a467c0070002233a43ec9a110f94a4e426898ca5231814324528fa51225b2946c6f500b21402945c951120548ce2e68007000248ca467c191119e1882944c9a111354a1e2f78620a50b104c5c1528392de21242d7893f0d02188a940c53924ff1c44937527d82ee11b2451c6fb0da6002400092450e4e03944b9824d109f213c4514883909e220a93bc5cd24ed49ee1a3834308d949de00580010da61bec93b52798da649de393922b09d948ce3109233127a2684071887d031949d6310923109d949ce4bb893ea4e3137428a526f89ba145a936c7170e3e0d6a931c4dd24c549ae377875ca4d31cdc3b4522d8dfa48b2933cebb1f6a0d247d15265852a1c6438e882aa4c71c7c28b52618e3a0a4a92fcfdb24923e8a92ec23d0529496e173836506bd496624584b8a4af19c4328859b0d16247e48f89a512a549560d7819d005d494e0cc81a9005d49467db92491f3d12e633284b8a49f19842f2524d89ba146a925c4dd0e3e146a924c23d0e3e0a52433c99510cd491e24184caa48b1bec9165243916649064d2891ea45f240443fc97710fd25d64ca8974919f48bc43e485790ae233a91fc9a111f924de38f829292672694499492390e62552429c853124522d64d188b490a3214449b523d8cd2120410d523b9206254445052398cce163291bc47f241d48d63988550a467002c00084e90c4248c647e922f934224f28eac66923a9223e466899d111d48a63359228a45b002c00086d309d61c9c915c8fd134225b2914c48f043511061b58440a44f1c543b4522585ce0d6a911c2e70eb2095c19252218d721afc3b4521f8d5a1abc3b4521d836613ec2f6521b8ef225f6429897ca43311fc26244418882131290bc46b06c54856087821aa42708fc120846ca42305ec017520f85ce0ca2906c48d0eb6205a8fac49323e9223647788739346223242ac85510e5482e09b8228a41305f4113520791de232e4d188caa40b137c2708648a40716d42ff52018106145a8ffc38d23fb0b9c242846ca3f7121c0d18218a3f31214195832904a60e02571cae3045a2dd28fbc21b042e121c0dd43ed867e116c1f651f5870e0fb28f9c42f03f547c60d581fca3df075411351ed85a20e028f5c6f10a0547a644c8771933e22923b7c76f0d6e1dc247bc85711ed232642b88c892c321044b086aa918b25fc46251e78ec60b943bc91e5867e25e445fc9a5117d478e0ba802ea3c316e42f351df84b20b728eec6290b3d476e21a91d988fa13128ebc4850649475608991d38916086a8e8c495239f11d40ff84b701c223d4107889390aa224a8e6c1ff01c2083c437c145111a268c43744bb8ce21a2a25cc1a50431112e25d844b0971472e0ff865108ea08c410651c9817207f2347c7630ef51a3634786270d19) (q (ReplayFast.packedGroup 6 0x13b230ac4dd0a6e4b6a309c6130c8618529bac08524c54dce2dc8610a6e317342765367a6c64d9c0e451eb89b647aa9b7c0610392000c04c536d87ce4d529b5c037006639da9b4c4d50a1a071c9b3d34b12194d962fa8bdea6c71c1c2fc850ca6c34c54032935f92e24d7604c935b92a22182207c71b00f21462206c40d08ce103a9acc04702964c9a9abc067038d4b2611b92c8a6ab08e49a948a9825622a44ca886aa5cb08e414f827725ca02629a9c70100da09e29a8c4dd0a254d3e11c816d07be09e40e4934d91564d2e4bb8886a69301fc28b43d784b206cc1e9c3d708c60f4a9a3c6750d2924de0428936a68b075c33e8610a687069433285e6a6831aac3e289631342264a99fc63d267b1294413484d8fb2213299dc23b00a2099299ac17503694cbe01280fd23ed22e64bf88b8a60f085c0ba91f6814f02e42a080a726264c1a45ec8f911794c7606a864504514c5637f8726a61f41bc3f4906aa61b1fa4837530b85ca0cfa983c483091e133a981c6f504d9484620283fd05b144162ed86489d87032c08a411f8cf208a2053c5430a8202c408f80a70d36136c9808659261a4a6435686af260e44122c0c4a3094e0a52053c541023e4c3c05380b1016e02e498a85810cbe4c0234ec4a1080d160626d93030c7a4c3435a837f094e08a41138345026a4844236411fa61e14dc2a184db014e02c405b80b9263a0b3c15c932f0b02047c08a84cf09e615bc2c18027019603341b5849d044608a433e867f08da3b0c3b78401072a1d0439086ca8b034cbc99a836b094e1a7498584db01960d1408c802f08da16040bb8218a66b4cbc9929334a673484c0175337914a049413b533586fe1274985c2290c7a4c2a997d32f099e12742648839099d4cce0728c48a66323ac4b953218dfe1c04857424d846e00f417d824ca63b02e4990932f263a133a997c66b04354ca60ba81baa643150405c9321093a4ca2996c1b107a14ca625384ab0ede441c994932b84662f6a994c76317654c960658138a6434c3c2a184db014e02c405b80b926421bb42c185050232047c33280cb26154c869909305099e1a74992863d0b0208a4993c0cb02314c9626d82192616032c08c802f09e605dc236813903360d4413682d926471fdc40b530b844608a433e921309b608640ba802f03d203f40668431261611b42008800a643136c26584cf0d3a4c8411182290c7a19f410c8175005e07a407e843126162012990c0cb099a0462761c115004a3b0a882d105220e1dd4881530fa61e4c7e1b8847f263b12749825209a412192298dc67d03d14c6611e93178e3a0a5298ac83d0d354c3e2a0930f262719e432e8694a62304e417480cb06554c3e05c80a70162133c33584cf09164754985869d09b6086c10c80fb005e067428286ed102d4c3626d86590cb6141234ec9e90466276a34dc69d0c7a1a6a474c45f11f223a2469c99d11a54c2e26d86f10a0a19942f08218a613136c37a92a5033a1412983c8330ed12fc65eb823317e14c1622184c4a6074c04267c4cf046608bc5b953018cf21a5297fc0cb022d4bf62dd8790a5f724244c4c9a113114be61d981b4a5ef20643b452f5847e0ba401752f387c209e2978c49b09894bbe26a80710a191e763ce92ed913e262e4bb898aa5d70e3423652e9847a1c6436552e784f24b963b88858903b20743b752e3812e226e44d92e19342216a96fc77112d54b76483899f10b124b64ce892ca5b7013428152d980ae140a96bc2372476094296ac49509654b4e26984eaa5a3267c48352cf9f1a3ef414e8f9ea59b08dc1264aef840a2bba965c1431d091e263c48648a5930e8c36a8041049d4b1e369852b0e4d4b1620d88a5133e235a961c7bd10254b060ba81b6a57f089c25584a70edd4ace2aa864f0acd4aa60eb92778cfa08aa93ac67f095620a208dc11b002a047a8f7c4a323dd48b69168688a4cf19ec3f28826a4a3127c3e79245906a209a3d3c7b90f4e1b2a919c68b245b12dc90cc95b12ba23d27f6c64d0c3a1a127d6c6630f5e205a7d1c49f10511e1e31e8228899f2df41168bd8899b199c40a41bf902620543c386eb0d9506e60dc8017037d0b2611d804b0de60f04164826a818b133c23084cc8187031400980c29f2301d4061484580ae13fa421c011108a210a75ec0831d793d463e788270c861e42762c36724313b0e0f480cb0445002e005800124e93af626e860b0e36146a75dc4a910553ace37384fc91031ba415a8732909308f41fc82bf0525023604e808b8c4249cc42f400980c2018c032805f0276023404581431fda220475e8f551f6e3e9402e8349047a212437c871d0e32002414688a38806228a757c6d50499228e11081d510562e4a004c05d257a3fac0048001055e0adc7c888a31f91212602e92bd1fd608f400480011d4e0a4414a8fc9055e10147c88ff10daa1bf4424488182860184031805f00ba13744408eaf1ea23d4c1a4871f0a36492433e84a3044d3a9e11e8eb2910313740a1806300be01744408ea71f723e9c75a871f1d764922753c8810286022c046806300be01747538eb51f5a3ebc38b922d24de14cc7d14eb59d863ad41a78fae9d870d2c1a48ec69d4f3adc7cf8fc1178b0d5476248819fda050c045808d0276018c02f805d001200044408fb91d7e3e9c1a4823d0e3e4af492482911fee) (ReplayFast.packedGroup 6 0x267c835893b0dae1b74310906720a2171426d80532787160c28253b5a7fa40bc943d01f053e4a1a9d6c4db00a64f5a9b1c6a30d421a7c2fc936307c64cde48793e50f954b9e1a2846c877b0ef41d9846ca50f1f3434f92872786407a95ed3af27260272943c0650276026442c899f266e3b349fb80cb27fd1f369e287cd20860a7c9f8901e8f9b40bc46e87cd27992376031805f27f6407a3e6d2e720b24f2c04c886112a222b4943906d013a407c9fe87cd1ced027611c809c8f9b4b9c82c93cb01324a1c8368859133e2214430895111ba1c449d6902f027608f414992bd07b2128420e84ad20c61f347b183ff27360e0a943c86311d6250c42d89a111fa4f2c3f5906320d64a1c9bb93b4a5cf4b9c81753399d9a04f473b52e7a786407c9ff906327c61c2c032813b0196500c9fb834d013200c40018039006a4b9c8288f031ec6136c0ba937b26714eb6817872f0e621cac15d901f0472018c9d6905909ba14649e793cb0132216c4318861134223ac4a888fd128622b413c870920da1fac831928720d54f3e1f083df279e41b29d6d02f27c64ffc15d901f0e16018c09d80cb27ee4eb483693f31f263d8c9bf8098a80b23f42e689a1127a1892a01c0cb027604e2a00c16d03914ffe73b81431f254f2e38884dd00724f2a9fec13d205e4fee76693f986924af29fbc23910c22544456827727eb0cbc09c53f389aa0f9c9b193bb27274e4c48753f1a05e4af41a493e39d9a4f860a08f92a7af160c28053d58c061922973c70b00c617d49b4408da0ca023497393d527c2419a9ead2e70dae41ac3fc906320860a7c80f871327c64f5c82c53b3868a0c2c06882f0a5cf1a9434f93ad20da4ecc80f93cd00c60f8497353b3a766416438986cd27aa1ccc29a906f20a21fd436e906aa7df15b432453ed8f9e1b2a9edc065275d023683293db01194fae29a8732a7c34f849e652d98e0e4b629f0c6e3052e0a7c80f902f047a1c4c14883490e663b3402f906327ae416429a93e120a14fa62f7851aa7cf23ac4cd49639342258c35553e592a226629eec23d05254f6e9ed93dca5274a4c48153dba7b6418c9f1c711047a0a5c148902f06923b3402f93e1253641429f0c039012a216c4d088fd26ee4f629efc7df0a354f6e82c93db0e264f7680f829f27994f6e9e693d7852e0a7c80f902f047a4efc14853b58dce414296cc06509aa17d42868907121a267c4bb8859110e4b6296dc0cb029a04e296cc0950006072208ec02502390236832808d276a4f3483186e30002216c4318861134223ac4a888fd128622b49eb901f0472018c943906b0fd6027483652878e224a1c29a905109a600e496d528789ba146496c9286a7b341ac3fa906ea5b3171496c53d7a0c6000442d89a111fa1c4437193d50e6614d4828803920de134c27685cb0fea41aa9eac2bb205d4bce11c8063013b1c24979409b8e6e1d72000c09b000202729e9c3fb05254f4639b876ca50707b494153b380ca4ecc83153c3a77e4af2046d065276a023480f93cd00c6418c38884dd0136216c43089a112a223f445693d107be0f847b1906d0c164f0a9e8c23904f21c249d853cf8c163d8a046c08d279b410c9e2c7fb20dd023611e906720c61c4426e93c5126e1cbc39885190bde023400080310072026c82888630a0623ac2e289430c41023604685c520de1fd483592d98b96173c82892d91e054f26177846ca78b418c11e871109ba0f649e28f6307fe100c9e493cba0a214d428b53c980724f2404e92e1a5c223f29e4c4d3007213b427585cd013a17142b18f0310c239dc0ba8951009e2374017841b019a0e6423693c7842606f29e2c3d920c6018404d885b10b226844cf88fd110a4f1483687cd8bee072a3e4c7cd0d4e1f229e2c71109ba1f7c9e1c7eb0a3241ac29a9051278300e49bb53b5a76a41929dfd3a906924ef683485971d994eee11c870b04f121263898848a77308e41ef92e7a5ce026a9dbc433171d4ed6831905900ca4ece04d886311d624449d793b1a75a41b29d7c4d50e0e17cc28653ad8fde41ba9d4c34b25794e8e817834b05214c867c993212746378403c90590a4a418a9d1c1410a523b3403f9058a64304ec02e93a91bc201e403a807700e641647b1901f26423b3426a902f275a0a5c150904320c617d4286890f12a222b49d184c320dd4eb699b899f275725ac39353a99f26419c0a08ecd205e01ec3ba906920de0d3c40e92bea74f12ac9d2c67f044d4e8e11c838120de0cbc13d93a187ce1fc4836533784724cda9cfc9710e4d4e7638083df26aa4b7c9c5539b86324e66184846ca72f48fc4845395878606ea9a6c23907be0a840e2934d04f14e4e4a888aca7230c7408c85610b06414401c84eaa71f004c00e86cf271d4e3618e938ca71f419c369831d20a24e362c18118a7171b3c393538784721c2c29384d51d9a3e4c11481410cfe026c431886111d6254448888ad0a1a09dc2cb85f3065e4e1a9c4c081203e020c82c870b00ea378429384d500f63b340f2805d094e12ac7c981410136218c47589110a1a165c2f99387a0d241b43b9c7150fce1afc3b953858b2e41a29c1c3fd20d94e067c9937f827600d478181750072414426d936b006205048178ecd019600bc120823f26f64df610f846ca6f70c641098ec2a6f308e438086aaa6ef134c36e92db8b96))) (q (ReplayFast.packedGroup 6 0x4b1a003c5c5000e0e9c2ec906a8f131e24324817d0b854e766f09043011a40bc3918f6300c250e480f82dd0e024ee41ef9363273a04ec4529067133e216446b8099083a4daca22c4ad063a0e0a95dc5f7257550f69b5813b205e37847c981411d9a4c961a49324a8732644a1ac085249550a60bc8648a20b177c8825317811a50a43934991a0c63784046872320b2153c03294351ec626448369317203e50e49bfc09900023e4c9bf814100f63b324c8c065011a1bfc9d785f3121e241c54f8951133e25c442c893b0e4e4b1c04c86210d9a41440188990a62f416498b902ea86b416483185f528794aee1f194350dfa4aeaa21c5d12883134c276543f847209e29b1c2390e024d8a9d9c73b276550f604686ff09aa3784032850d120e267c42c809900064da29e1c053278550ee1fc8081271f4e3c14654398472023437f886310c223ac4a88973115a09dc197938b20ce1d8c83493bd8e2a4f429c8c13d012d4c5e9c78081047a101498b538f86920d2c9de5321827640bc6f0808d003a4e3c9c89320a787136c04686ff262a4e2c36693c320cd50de380823904f222bc47592bb92e6266c95d5431811a14c411e893727a60f64a188f63286b23ac431888926dd50ce4b987270da250b2a18c99b12e602341ec83fb20da1bf495d52afa58e1c9c82886d120d60f0c95753d3847a4f4a9dbc23d126e0fec83685f7276d50be01a8098a85b41ac3fb906ea70300049c08098a85717d428654298da24c3aa0dc063283608f480f541b80c6018480f8f6327a70fe449b5385819e1922998c9550d094bde3689314a5c31c749e952018e6e4bda832d33110c5144e9708098811b4e14046851d20ca1c4426e92010a2641943fc906b0fe641b43c0941b0e12418c11c9385011a147403685f707ce1f2c4cb899b12ee23ac455888904f20a5ca008f032852378403c92d8a853144c83287f320da506c1f38709047201b43fc906b0f02418c2fb87cb132e25dc4558279052e4e14388808d0a3a14b482886e70e654b660f892d8a7ab181c9ea54278a3a49ba900d2011ec5509626e80830c161462a0dd065270a1c4426e808d0a3a506c80f54238cc2179aa10c7110c0713743014513a70a4194388808d0a3a1374289860380f2145a289d421203e410c9c284dd011a14748328de100c60a7ca11801301063d8c1ef851320da1c2483185f70a5a4f9c9a7905120d63c0c37385e10a05144ea1180210026378483293850e221374046851d20c614b482886e70a06140433085130c06181c3e886490ab61b2a289d38509ba4194046851d0a254f9e14f80630e124f9aa11d385011a147493f9064a84341949c2871109ba023428e941aa83f1374a0dc0850a2d50663868732a70b4164a0c941b1bc201cc7669065270a506c6f09059011a147483290630a3e414481786e7283b0b4c399541ba0b202342939062a8334164046851d20ca418c293851f1bc2414402686e7205e0b4c05f81511d9a1ccc9c2c70d2709505636e85d10f354f861f092c501394b6602480c091bf269446f845e9043221c4bb885e811b4194046805d25b20214041901f1ec620843f987f920c641b483583e70e1217dc3c087cb133623ac44481ca9043021480f823900fe3b3403c8de101063d8c02e9043053e0f7c4108273114a267c42c93e1000120860418079010a407c6f0904300ba01fc7668f63282a1c24836870520d20cbc3b7881f104208aa289c7110a25505e39786caa82b0a7c9f093b8a78b05b42e6804303214b66832808d278a4b62a09c5cf0c41502639f876ca7e3129c11152d9a0b2135402e904325b201d403b8f63203e0f7c38593f120c54b66821905900ba378483192d9203e0a7c9d88f6300f63b349f0807b20b21c2c8318de109aa0174000886310c223ac4a88911115a14349dd85ef07b24e249c353b18bea502296cd0431bc2020403e8f631d9a4f8482c90631bc24b649d854118f024cdaa07c6e30135503635f876ca8131354a0453678bf20f8c9b3540b893a088aa04c29f28114b661f192d8a8131c2c9e5940787be4eeaa01c4d327b117b639880bc811b02346f090650bda4ffe26e87110a7a145a9fec23d126d4f9e04e87810f964f9c45753fb8fbe10329dfc1eb018117b60468de120ca4f149df45e98bd218fc2f653d98b9a010c310893d128226844a888fd133213b435087caa77f4efc82c52bd80e24af29dfd04320c64efc80f93b10e1601c42f983e127b24eba9dfc23d05821c4c14893bf205d4f66487895113321f2c3c093d8a7ef05b42e681c90c424fce44488eb12854fc62fa850d121a25dc44381caa7cb1f7c30953838bde17cc9c181e8a7af00fc0b685cd040a0632485c821103e08a2435c06b09aa17d42869369121600344ca886b02554f3626d8502a7974e4c28652878cca085a46ec6af0ed91f3602185cd02da13b40e488fb0d4b267c442408da0ca023494387110f9a1b3435287f920d61b748288535205e0b4439946a5a0863e4c94393cb0e2213743e686a50d3e0504766902f11ba4fe480f829f013221844a888ad013a09e483693cf0fd6146483585350dba41429dac6a50d3e4d8e1ef8278a50f4f1482c9043250e39dc9b593b4a50f410c831905900ca1f349b18f631f2605049bf8ecd205e4fe494353638d9a1a8c34f85f526c6143483689070fd6) (q (ReplayFast.packedGroup 6 0x41b42f993af121e241c4a8899f133224ec31085c50b9e1734837906b20a21bc426d804d0a0a140c05a890b07b2100c1ff81cf0f9600bc3bf8b8307020df426092f508d92e0e2ae84db047a0a241a5834306921b2c06a85830e81242e002902f052e01dc11e938f20b122160028077011a418c29286ff2672101483693af121e25444b88773a5ee4e2c44240a7a0c6410c781808d0dfe029c80f82a10ee63d8c2fa934e8ee7023483185252086029c80f82a1257a41b43b9930d20863c0c83583d3074e2e0a3b9c08d0a4a410c053901f05424af4836872305b21dcc4cf896b25ee4c3a3b9c00500ea08e404686ff09aa2294483827904ee14341ec832f0bde07a401287731d9a054409c47738242165c834890b0ee5029e04690430a4a3c0c37f84d5000a08f403b80a720da1c7494c8f630bea14344868977110e50041ec8de105254a667819043014e41b400280771bc2101205bc043258e48ac30540a7811a149400285f3275e24244878907134225444cf886512e224ec31085c50b9e173483590510de2136c02685030a0a029c7b1816d25c1029e2b08005009a171403b8f93014e02ec09d902f02ae054473b8ecd0076081406480ec814f3e4c002804d09b6023437f8297016e029c9e1938b1cee419c1029299260e2b529b3c2a1013a4d9696f8726a4c302ec00a8138880b08f42029260a673378400252e189aa4d9a6f0c2b9205d24ae4218908800b02346f08005052e0aac821892b00ca506c82c492b811a378400282a3203e08f41559043052e24ac9e98085126e3d8c43083d920da418c444c5f703964b844445317a7e60722970c8eb13361f22495c08d20b2378400282a3203e08f41559043052e40bc495943b1ec524ae04690590dfe13546f0852925c217bc286890d12ee221c483899f10b224244d088fd000a0a8c80f892b00fa4c5c766809500064d5a495c08d20b21bfc26a8de10a524b842f7850d121a25dc44380050546407c11e8297205e4ce4001892aa6733784046800520b21bfc26a852925c217bc286890d12ee221c483899f10b20a8c80f8297205e02549f185ef047a0d24997c28d26430f640e55317811a378400282a3203e004c03e932126714b860468de120b20014151901f047a0aac8218297205e50ec0468de120b214a437f84d5000a0a8c80f8f6325c201f476690630bea14344838f93133e050442c9369000602521fdc23d07f61c7414752e19ec602346f090590a520014151901f047a0aac8218297205e1c8c831854f26ca10cc14683470692088a957c23d05260a441f7927a932319a4997492b83920f649c74861847a4b82002cde1011a001429890628bb3255414ac9a3125500166f092af203e018c04692af203e1c044c884dd000a418c6f082951e0621847b186050c124c5c2ec808c90c34abc80f808d0e022184393938b0da2221683393b720d521866f080050bde25ac4b8899f12a2221443080990006071a14acde120c6001414a85ef285e218c47589432577504ca1652af93220a5400285ef20c640bc6f082b72861182e26986d326e10a56002902f1bc22644305805d00c6018402f901f1ec63b3411e871f0692079c14a460b932213748318de1011a001495792bb0c0a182c304906d0dfa176498bd051262e25c44a8886126fd4c5e02b808d0e4e4e2c36686d120ce41ac2f0850525324fba95dd0431322023483180051bc21c8c7b192bb20da4c5c2888085203e0b749e787df18c14c5e002808d20c6410c4c88de11ec64aec836936b0e3640bc9b693170df61c04834901f06960a543f2876ea6db02346f08f6312d625c44cf8951114a21849b18099000250f480f536ba0860234391823d203e0b749e787df145d4abe4c890631bc2023400285ef1e0650bc43188eb128625cca09906b255e182c83686fd27164edc83352af800a17bc6f08f03285e21644cf88851ec605b40e34991a0c6378404680050bde1c8c82c854f09aa1bfc032850d0bb2243c483905112a2267c4b888590e4e4e2c04c86cd20ce4eb49b54005a0c640bc6f0808d270200149b6906d0dfa4e1c0f681751322020c9c49283203e0f6411c806304f222bc4758973255d4e1e9b6906d000a4e04831902f1bc23c0c9c390592712407c0318de126da41b4781808d0dfa4e04a17886311d650ca9dbc80920dd4e2615b93d2a70f01949d792dd285d4db6002938120c637841fe936d1e064a0c02e8083010201ec9c49059270e407a9b6d381000a40bc6f0808d26da416438d80830fda3a9c835901f0da21c04832c0630e4e4194a17536d806a02349b086d1277100168318de1011a3d8c03093b7203e001483685f707ce50da002cf631bc24e0403093b7203e4db4000809926d600c4002808d0e024c5c4b689a111fa4c840468f6328561c6c9db901f0e02378483180610bb2414426d851aa8732234258542ba702418c046872320b2153c2fa9365088e31ba9b6c08d0e02218c43088eb12a225cc456872726da1b4483693b98fda41aa9dbd063270240bc0468723056e4edc82c854f0bea31ba9cec4d528554e066f0808d0e46410c4c8939d010650e480f82dd0e02018c9dc938120d94ee66f08063011a1c04817809d07c222bc45288eb133e25cc42c88d727160264000841d20ce4dac09d9444a7034c5c4b8895110c24e022ecc03926be) (ReplayFast.packedGroup 6 0x25dc0dd88db0732108c20d904286370014024812b1d7a41b4193808d0e021b4c03a827926ce0a5c82180bb205e04ec0a881571d9a39dc064803f063617bc1fb890312a226643e443f7825605d40028049011a1b4c26984ec86370234380823909ba001409580750a361c5c8348337115209ea156c12b1d7a41b404687010472103c002853720a2134c831851d09ba01d4781860b016e4f644818297054217bc4a89043205e146c45686bd0e2e41a43ba90670f8609ec0348ecd055a05449d983f707e20c6c23647c389ba00140958075081e418c29b90510a3a134c75e906d011a1c0478193d90bde146c38b9069065e0cdc3e18ecc84f31c0411c936504f11f0e28e808d000a14dc828870120c63c0c05b902f0542410c14b82ad02a210b41c0440f811a001429b905120c6147426e812b00ea0f64207901f047a1c7c9fe9249052e02c475e851b20da182437e80b71e0605d40178581026a08a2207c51d000a418c29b9051011a04ac75e906d064e0f84821870107b21b4c03a840f0f863c0c0248175250617bc304886d0e4e25bc4bb893f0c4217142e591fe90db09c411484a709562ed23e1c12b1d7a41b428e800520c614dc828808d0da6134c26e80750b9a182c48188fd12a226844b3893d0c4217bc3e1851b26f21c5c3b09068881f147400290630a6e4144095832700ea0ab47818049065b253481742ad864e0234002812b00ea173430588fd134240bc49e894d0c42005c1564327811a1c04095800503d607bc7819043054202da095c00511123d8c09580671d9a01bc82c871f205e0a4e03b823d05720d24148412b825600144448077014e317438f942683970c9c232832c8257418c7b1812b00ce3b344448005057a08f403b806f20b21c7c6f0829082573d8c0028889052641b42fb82bd047a029c49b83d900ee1c7c148832f1afe103c28e853720a24fdc781804901764a64766902f027600140ab8e770192072c095888712ee21b294cc8891bc30d248174d7f9112001415e823d014e24dc1ec80770e3e0a4c8368f630bee02340f88f031bc24144485c53724dd22266bf8f63203e418c036890b111135fe7b1901f07ce41b4485c90b1afd13b627693770b8a47fe9ca906a929b0b3c0a880ba90c318ec22f88611299103e053840f000a01e404692d901823c0c02690511bc3134c369852b0f99360626e85ef0a2935fe7b1901f00da029c046904318ba0a841ef851d26aa22ac4bb888720c6072c207c4dd081e001262ed0631ec6029c26e8005011a410c62e901f04721c0415083df26a622bc475894312e64b1c39390510d9a14dc30a85c50c42103e2f785f7081e41b262ed02f047a029c00282b9126e0f648318f6318ba2226444906c98bb08f4053871f000a01e415c8c5d126d0c6e046877520ce41bc18d84c10705317626e93de97074fa4310460b8086182a595c079120f1c5c93745938dfe164c950931491631bb49d648a5894247fa435c17b03d121864ae88e68ee70e640dd429380ee0af4430417191d622ba053c0a7011a416437f84d5000a418c292817103e207ac8218f630bea14344878951115a0a4c80f868385424d8a149d02f000a01dc11e808d20b21bfc26a90630a4a029c0b881eb1ec617d4286890d12ee221c15c86830e3a4c841494683800a418c04690590a4a029c0b881eb1ec617d437f84d50a1a24344bb888703e2410c83683e3039505c60b8808d20b2418c29286ff09aa1a0c3b98f630bea14344868977110e072c9d0906e8ee71a0c046905920c6149400280a700921bfc26a807502ea4e0c2868907133e24ec31085c5258206ec21e842701764a0c33e902f02ae41bc8fb87f10c7e1832341c171011a416483185250dfe135482182a10d063d8c2fa93cb26c51a0e821905920c6023429281710542001405386ff00ea05d42c9899f12d61dca2c9c23909aa229448382790a1a0f64156c5ef03d105c6002901f00ee023482c90630a4a029c02480890e4636046bf886b08220af443080c1017641b42a385f3275e136c483890d133e25dc49d88870c42188c3268b2b1ec6184c5c7902f055a05444588ecd1f2625fc3419357129605c42c9863a965708f41fc817525060a34017867d025a2c1e253822890d7001403b823d011a41648318525014e012437f84d5160e3d8c2fa850d121a25dc443902f057202ec09d81511d9a21ac197932e960f001403b8049011a1c8c0ba902f0572030420280bb0a8e20040ab84db0de2178496085050cd247da281c3ef08d913ae01f80e509d5029e82c9063014e3c0c281906d12171fc483745038a060232442c20503151dfe0f480250271140e29285f3275e241c4cf893b2575100e33d8eba814f4164201901f014e00147c9808d20860a8483185251e061dfc442906b07a64bdc1d385cf12de31744bb80b511b624fc2818b06910b0234831852505424af4986906c8eff029c0028f93011a410c15090630a4a4af48368f0301664724986906b07a64bdc1d385cf12de2cac4bb88db127e140e20f82330c49100e82c80a7011a410c83185251e061bfc26a8005047a01dc2018f6302da17d4970850d20da241c486871d133e25dc49d88870c4250042e285cf0b9a0f64835905105261bc426d804d0172140a201c00500ee08f482c80a7011a418c2928f030dfe221414b8405205e)))) (q (q (ReplayFast.packedGroup 6 0x4af638693d0a5770cbc1be52af865e0bcc1be52ad89860e0a950d273121941be9d785f320dd4a7691087e6a533119410d43f187e207a2946c06d0d0549e6472888aa4cf501430552658fd240f2931c4ab249319fc11452238da61c9a90ec96b262948563698278a41b191406a520b833e06028ffc6d10e4d47d636e9440a3d740c42fb903aa3a301343738500a39b120410c4f678bf241da7b2cf650be63d9a837c90d24e6188a836c38f030141ae1608077017d3abe7579028a0d319842f286470b0d419e15c80771d4d418e2fa85f720bd416633c8224a0a3081478050438bc247aa6bfc0791afd40be16087130e65407e33f822a9f27157406a4011a69600427c8c3df07c23d9a425c84b11593d8e37187329e071bb42804ecd8e1a1ccc419921e9d8b03d40174eb390661a6a757d03305424062753c34b1cef1c641484de190fe004228cc71f0a3135fe38885188f1348143c44c5d856e4aba5c1c06f26d12696380934c9347018c97249a18a524d824cfc47b239913ae26984ea933b01c49d8499780b24c224cac23d24c9261611691d0811b136c04642ad80fa0ab24a6c073129925fe29292f692ef1c34a0e497387c24f9a4b4c06d2769259e0a6937a92cb01c4a03495d82ee4be24adc2371d5d2546330921c841b07fc106494f8cd24852125c2370495094611b8250849308dc124424f846e093a107c1ff041d08460ff8210841307fc104420b83fe082a274c4d309d113be26984ee9297104c8fa427b847209ea139c23904e5143626a850c84ef08e413b4275847209d24a4c4a7241523e61b292228c1714ac305417391f205ca44ac8f9112921d647c8874924b25744ad491b92ba2492475c95d1235218e475886290972544425494192a22502487c951121d24664bf891890e325fc4384847933a211a466c99d1199238e4d188e290ef268c43b491593462452472c9a511c923464d288d0928f25dc4cb4897932a225a432c9a110c920fe4cf883e8f0b26143c246ab92d21aaa4a2c9650d5518ee4a7863a927f252431d48e7929618ea472c9450c75238e4a3863a88bf239c22f48e191c6117a43cc8e508bd21de470845e82e721e40b9484790ee05ca008c847002120fe41f80109097212c008493780e24eea481c52727b523f626e93488b0308f42c048db84764c0a126c6db049922be15392c8908b136c42248a989363b12444c23b2559221e26d8eb291030204753486d8e262202178c23f05e10a4611e8290851f08f4147455f89be157a136c23b04d909ae11d826a84cf08ec1334269847609a2146c23d051913fe26d84fe8a0b136c282451989ba14621cbc241072d170e27085c284cb08ec132450189b6140227ec4db09f91016040840490931c6ca124841810221223e1c23f2765146e03e93f88a2f12949334515810a4922095c4db251902de333920c814f1714312408d8aee1402003c46b08d21022002c00720b2029c0358ecd000a145c0038005025601d428a8297016e0234391851b1f211456002800720b2029c0358ecd0a2a145e0a8902e8a2b145c0038005025601d428a80b7011a1c8c28dc0bb009a151a28bc515016e001c82c8005025601d404680c1009a41442908b888a2b001c82c80a700e24ce480f440f857205447c840b7800e41640538071203e01ac7668005025601d405b8297081d02de0039059014e01c480f812b000a01ac7668075016e02e4207cde1047a075414640b7800a04ac03a800720b2029c0358ecd00e2407c04681eb1e06418c37f8525016e414402682ad205d0cb60e6802e855b0ae40a880be800f0ab4002812b00ea498c0034327840a2dd2003c2ad09ba00140958075011a407c38085170d7a1c5c8319069000e410c0f7840f064e3b3419690510a5602dc781804902ea02f41fbc12d005d0cb6002812b03de01d4026832c864f001409581ef011a1c0411c807500d20cdc13b88af11d625cc9639051009a0304167902e800f04ac156800500ea418c046901f0e021c8c20882a10a3601a476683f70a36407c15684dd000a04ac03a8515279e02341509063064e04ac00281eb1e060ab426e80750a2a074428b86ad0d7a182402686150a0200bc2ae80068a37407c15684dd000a04ac03a8515279e0234150851720c61ab42f78ebd20da1c0404e9437115e14ac4759051133618543e587810f5e41aa207c005025607bc03a808d052e030496c804d008e3c0c8288e770b9a3e4c295820517ba4a1c5ba43f787ee013402490511e060ffe29580b687ef02f4060815105b10c9e828852b064d0c6e0f782cf1f210ab6002812b20c60ab480f84ed20860c6c0f5817500921c7c207808d0a6e4144369851d09ba01d475e851b20da17bc37e83f70e4e21044b7841b12ee0e6449f929d03750fde00282ad203e1c7c0958075047a0a5c1fb8937052240bc83483ff24f602343ba906f1016419a276c2bd27a50fde11e8005025601d414b93a28637001483182ad203e1c7c046853720a2147426e812b00ea3c0c2e6860b11fa268449e8b82855b0234380840f000a14dc82886d320c6147409583271d7a41b4156804902ea0c6c0348ecd07ee17bc00585c50b9606ec83583990786410c150884108350fde0958175000a0124207808d0a6e4144369851d09ba01d428d81e90d7a00bc09680bb052e1c9c93c896f0b8a) (q (ReplayFast.packedGroup 6 0x4a3c8da8de101623bac43d8f49252a41ec02583ff23061bd4134831506262bbe7508f49201e085409f8aeea52b1c0403480410daa4a544ad82f30e4e25ac3b892bb04ed4a563809294a51f378443d8f49052e0b4c16782c5237a454c83d8701115e4a3c9a752a785e60c5483d829d12b54a463809261915e1b5494a41c587be07126f0d1a902ba14740588eeb00d221ec7a491b51bc246f429287010a56466c8c18079009a02fc14b82cf058a454c83d88af11321dc413b8337120e46fa6f0d1b52352057428e80b11dd601a411c887b1e920b4c93091830a3e17348cd80790e2202fc399804b008e1b9483d8ea1238217a41d480c91bc23e2418d900f07a604fc5974de18086134c0b68de1278949868d482d302ba14740588eeb0dce4d8c4bb8079237e48be2cb919a90f721ec8da49a580ee0ae405d487b809202c4775887b1f1201d40f58175134a466c0358b4f017a02ec28e829705a60ae416291bd219641ec36a8592934b01d44d28b4f82ba46a24d2d349017921ee0e080b12352057443d91bd0a8a41642d8487b90f6466c2fa81c10c2646a40ae80b11dd6149437f9309170624244868003247e49cc4d2854123061b4c9698561254d26965a78223094e0494670487ba35205740588eeb00ce012403c853b017e0a5c16982b9059e0b148de90cb22a641ec34183df134a1b54453800304f24a24295824f23060e9482191c089d301e429e80be855b466c0c6c07927fd02c6039815101620a5c98780b1052e0544039818d0a3a21ec8a9922f2196498405d81f103de403c7a491b51f1213a448482ad120221fc9eb8ea1264a46f429e919b0e164c22156c87b22a601cc058829702a2498405d81f11e9246d430582ad237913a643d915300e602c414b815124c202ec0f78f89236a07c47a4900f031a147491f887d09d24f5c7505261a45e432c0c680b1009641ec14e921d237948be43d9153031a1474058829702a201cc28d8293069246f438f828d0da6466c1ec83f91f12498403784d303e23d248da85f50f9921ee058829700e621ec83d804b055a46f415090cb05260d24356828d04d209ac1c68313060e4856251846c855b48740c6c0b1052e054403980bf0062012c024804720f63d2475086e1031a0ab48a9887b854e0a648de851b21950ab618d91b51f12403c2e693d7245e51020c6c073031a46f48da851f01bb46a4940919a8163037416991bd055a460c058818d8a5646d2058c0b1055a460c06e82c520f60b4c8de93251d4200f436a82cf22a605440c6804923523d2445788a125164b4c41fc5610b5902c6156918301ba1474058818c855b0374162907b05a646f436a82ad059e454c15c90cb02a201cc41f851d017214dc8cd934f00e209e44b583df261a3e240128592907f013406e82c520f60b4c8de93251d4200f436a82cf22a60ae4865815100e602f441f8f49208607ac8e08f89074a01b412791e90d0520fe06e82cf22a60b4c8de807302a20ae486591b5058a41ec15683a3115e227c944925f12da106c9a783df0a4a3e248d4919b0b5a16c493885730ad619d494845dd90fe227a06ec15100e646d49a98f4926c246f428d90cb26c6460c02185cd26ce0054025804720f63a84370935701ba454c1d1824f113e21fc90a819281bb1b842e6804309a608e418d8f89201e05b403693d710f6177443f883f1142240496680dd09dd4d5e039851d0a7a51049ab919aa6cf054403980bf0a3a06329b1c04d0a8602fa9b0c2ad236a4d4c7a4815100e60ffc987d183009a4c3c05f535382a201cc02480bf0a3a06348c1930f8a8246a20c6c15100e606348de82d3017e48762a291a889d3010c2e684e9288215843709359062a41ea0c6c2ad031a46d2156c6f90e020a4c865418da3520ab48cd815100e614ec0c6930f017d0ab69b086ff243a4b4498493531f1106369928ea1007e05ac1568f490c161734480887f031a4856102900e855b1b4c9b081f102ea454c7c4872712d64b44984919b0a760ab490a90caa6c3054403980bb017a0b4c15c91bd21964c3c3808025269e25ac986934923354d5e98688faa61f46a40a893251d420ae416782c520f600f436a90cb22a601cc9ab853b0172466c038921d261e164c7c453578daa1c0405e92151e924a54457521583d63e2403683df24294c9699291a8a6ab068c243866904314c96065804702a201cc9aa829701764c9483d83152676046408a81a3090e15ec10c532580e6054414e9324a6ab0544039804726ae4d5405f535781960544039851d0a7615048cd9183243a4c34992d32521954876369921ca6ab032c03982b921961c040ae93550a3a4d242a0919b23064c344b59222a6ab057403980cb238a011c38080bd0b6216b409c86910aee0d348da9183044e4d4e0f583ff1e914d3e162934da0f61b5439353498a7646a299cd11f265f0d3c96d4773808a510412785c50ee54c8638082a304ed163e03182a3285d16262c486410b1d4c3e3858071047213543b892d1261a24dc28680c7038620fa986c70b00e21dc49fa82769ecf0d5438c925c87ef05d41fb4e7786aa39da7b2cf650bea3d9a0e2c16d03894c26037939ca60f1e8436543118622418e39d9062a6071a244718954a5f30e5497e52f785de1b2a972c5e10a09418e06682f09ec3418c7b052e1893a132a964c7b70bc5) (ReplayFast.packedGroup 6 0x274e37493b88e83156c3a0486d871a102a2eec8fb120a4c34431813b012d0c660088e4d00660264049851d0a4604f48cd8eeb0e2223f20a0c0111c9a4f640a08031006e4e0483d4141a7b20d3406e91bf002239342ee90cb0e0a050442c80990a3a37848cd871111fa1ccc77586e9066e41ec9ed8276828346fc382814122a64f648d4815b069a03743b8936d04ee3e24197833706fa3bac18a831900f64c422eec14122a646a49ec834d01ba46fc0088e4d0e26146c77585dd0132217c92f8597233614e49fe886d0e660f6483d86e508360e948e045dd8e2614746f0886d0e66466c83d86cd0dca4ff48e083d9074a15ee12784bda556106a1a6c0111c9a018c02f90cb0a363baa0a0d1a927b203740088e4d236a0d340a0803100a60144027918320f63d242e686e1169e48bc179890527ae218c22280991712019429c919a82834f648d491b5069a037425e8f4902822e2429f91830b9a2e343fc85e8869b00447268309a77214b494741418022393425e8f49006a46a49ec815b01ba11148f6838305e60c54184907b068e0d348658eeb201e018c9db814101250c269ec91a902b611141c1831913a646a42bd80111c9a12f47a4803527b2056c06e91ed07060bcc18a83090bba41ec7c4884121960d8c03193b725fe026432f851d0b65274e0088e4d097a3d2401a93d9235246d40ad80dd088a47b41c182f3062a0c2483d85dd1f12210486583630432018c9db92ff013215dc29691828bbb0c5483d82f30022393401a91b501ba05b43fc91c10dbe173c1d492cd0bba064225ed3cf097a46a49ec900f02b603740088e4d23da0e0c07d939913a6274456b8b87028208cc7758b91026e0d3433c802f02ea089a9ccc0111c9a0c5483d803723aa0bcc10991b501ba12e40f68f8900c21fe48e086df259a22849ad80990a3a14b44229182897b46a49ec80dd097925763828276897b056c807895d03da4e649eb8ec3097a088a9ccc15b201e25740f680111c9a0bcc18a907b006e11148f684a72736088c11383b302ee4bfc33c81bd0aee16c42e291830a3a2d3a4aec0111c9a2b5c5b4895d028208b47758b8712ce3b0c25e9398a7b346fc15d90cb0e0a00447268063058e41ec168915301ba4f6c13b936d065e0cdc7c493d91dd54f6e0088e4d006e22b49ad8099012614746f093db233537860088e4d1bc2148c0299182a7b70044726871111fa4e0c77553d980f64b6a94bd2970491318620683df18c14f3e26191c4a76f0044726803710b64a2496693a38dbe4f3a947c6e7230503768df80111c9a0a5c9478013274646f49db80dd1d42014483d829b054a432c88f91530e26317425f831923524f5e0ad8382a79714b48da40dda23e4e8c8de80310026004472680dd21960a6c14f907b22a601648c193cb01ba432c0088e4d00c646d404a885b247e4ddc9e7c7f923814f2e0088e4d278b050c80753c38a7223f206ec51b1dd6165c06e53a38062004c00a80111c9a0a8c15490cb223e41ec02c805500a2460c7a48ea12746466c2cb91a91dd60d240aa8138a7471b4c0088e4d0a5e0aa483d911f0556454c15190cb052e4e8c38f8eeb18ba017c09e831307760254133885b0de648fc9ddd44323814a3e94791bea76f4edc83d86e9052e4ee68da851d00223934293919b0e221cca9dbc0111c9a1474154829b237a432c9da919b010a49fa9dac0111c9a149c8da538fa7663174356826b04d20ec4183927b08da0fd4146528f8022393414b938f23364a3c8de82a305560aa48659153223e41ec042871f18ba4ece18983bb04c94a3e0088e4d276641ec14d90cb010a4a3a9d9c711052e1ba48d485390e654ec629a8500a75b1fec8e253a380fe0a5c0088e4d0546432c88f834927431c7c148538f852e004472691a90b2e3bac9c791bd05460aac15490cb22a6447c83d807d06920a3414883ef07ea1ab49cec26b04d20eec9cac30708d94e3e14b80111c9a447c0aa851b21960a6c14f907b22a61ba41358269270f0c4c18383b108da0d3425e91eca70705048074de18022393428e85231bc14e0618a934ea6ff466c9bdc5971dd54de603b80c0a6e3010c1d1824ea6db01b41ef943ea6d71bcc135530f808a1484987824ea6d30e34250840aa6cf18f4308536183a206029abc07503de03029a9c2cd009601dc43d534f8dd209a2987d289257725b498a5295808a1b8491783a3120a213c127528fa50246a2008c011223d48be2e69440a43b1edc2f44de1a352460c373808c969f1b84966923b288121ee38986e9027f4f74148826b114a09a2058c6f504d5004609f90cb20ce46fc0588eeb002248ba18dc04d0a8202fa0e4c6f504d1004609f90cb057201dc0088ea1008e055c95d4011827e432c15c93fd07b201dc43d8f4901623bac064803b2352057429d8519017e030c2f7804d009607748c1907b1f12134c11b806702da00440e4413f969e4a548de921d027d0ab618a8268827f0ab403a928f1bc202c477580bf0636012c0239153201e41ec7508299027e2c22156d295237a3e24156887b1e9246d40b68de10e1617d45c15295a51e46d46f0887b1e921c0494a82a1053a454c83d82c9009647042e7930f23364c947c49349a61217d494fd29f121924ae0b680c9007624aa992c07503de02ea987c07925774d2405f492b89aa24ac98452958e02))) (q (ReplayFast.packedGroup 6 0x41eaa15d41b1dd55096393941f8d9a1b54368907b23820164a0253f78dea4fdaa0dc0112706393220ec41d223d226e44d824ea80f015416547738dc21dca9fcc67d04514e468cd93911f114f1e29f91a8a77711b43c5c78b072d4ea642d9289273f0c649554a2b809e4f1a09fc6f500b204fa0c3d23f00223934019939d10ca099c13582f300b203ac8c184d30da651040c481871456210a9cec6cd0dea1bcc9dd9182a5d702041fc93dca37f015437983cb04d5145e37a80590a09107628b841c91bb1cfc178451781ba0d2c38c88dd01ba0d2c38c82970522004c14780111c9a145c8de82ab0552454c83d83f507de4e7228bc2970022393406e93ad22a60a9483d826904d60c4c183838d08da12943b7441d81ba0d2c38c8eeb0a2e46f49d482bb00260214040828f23363e2494791bf10be497c975876d0ede1cfc252841d22a610cc9c8d1b50c2617d45c7441d87b21044205841d08c60e34256826b06f60e04195815b23514bae46e80dca51f0044726851d0a464a3c399451781ba1c6477580111c9a145c8df851d0a52507c8cd51bf8022393402f8d811d4246fc83d803727f146fe0088e4d055e0c5402882690dea460c451c0390131145e06e834b0e32145c83d82af05220a3c009876f0eda1294357873f04d209ac18992ea8a2f03741a587190daa05048cd8515010a071e06e924d0ede20b428b4141a6b625c40088e4d0a524c5206ec141273e071c75080dd002239344b8935b2826004472680dd038e3a849cf897126b64e420a0d1bf01ba4e7c0a091bd114641ec36a86fb0e4d4e46019937aa6ff259c6c0c03300be4e424cbc175077e06ea451d1b5002239348df88a32196018ca0388590ee205048de87632641228ea0389971f1246fc04091a9114636049bf48a3932e3e2404080dd223e0d2415788a30519501e9cf81c71d4203740088e4d280e504e0048000a80f4e7c0088e4d038e3a8401980dd26f74f1404b4997a73e004472681c71d4200cc06e8061013246a442c92d10ee2265c83d80111c9a01849cf91bf028246f437d91b52612466c9bd8d81a80e460c2998d80a80f4d6c4b891bf028246f437d80dd258d360642f92730dea01646c093cca80b0b0c1e0826a9b0317149cf8d810c414fde02c93cca7eb216496893f3a61246d29f7c06100664d7a4cbc141237a1b540088e4d00c24e7c0e38ea1006646fc37d80dd132d4b9e00892e71c994e7e0088e4d02824b9c8de537b828246f48df80111c9a021403f90cb27ee3baa0e3c141237a004472681c725cf14c48da41c7a23e004472681c700be3bac03190cb00ba492e1a492da838f05048de81c720f61b549fa91bf0df603740088e4d132f02644b3d35b273d071e06e80111c9a259c7a481c71dd6017ca1781c71dd64fbc88f41c780a208ec9fa8997233613740a091bd01ba004472680cb00fe00bc0b593f32496026442c87710d4a4b9c2f781e1038e3e22925c0111c9a01840318f89219607849254967a80a3bac9f980111c9a01444cb919b09ba08eca028eeb00fe032c01781751f1201849fa80dd12ce025c42c86a50ee205ac0a091bd25ce17bc0e352e780fe00447268139249a0cbc38f937a92cf014426e823b00fe032c0178177027604e4253911f12ce4b9aa02d11f0022393402f93f501ba4fbc9fcd383012d4fbe0088e4d00be01440a091bd237e21649ad877112e24fbc86593f7866e4c829fac997233600447268039230600dc83d86f523520236299808c932f46fc4cb85971dd64fce0a791a8932f265c018805300a2013c8c1907b1e9203740088e4d00ca4d740a091bd238a447c36980dd0022393445688a126e2256c8a982f309860e0c1bf82b7065e4dee99090ca932f46fc4cb937aa7df46fc0a091bd0df6037418a82af04d21b343934997a37e05048de86fb0022393406591a927de4fcc01b8039006a41ec8c18f490aee4bfc4cb91b500f64c247c453f3a7de032c8da80111c9a01948df8141237a1bec06e930901323e2442c807b02724c348658349223d4fbe8d480111c9a019406e8911121e218c4b88099028246f406e80111c9a00dc01c803520f6460c7a486f50aee14149f4c5e1236a25fc8e041418282447a9f3c6e70a7e02329f1c05910f54f7e02b9042811b014c04653db8ad2246447353d9a536460a43dc2b510f54f0e37393b0a76f00447268031006e00d483d8f4905970b2c3749381877e09aa1a6c08525350c661d28318861300440498e4c828303748df80111c9a0d340a08ea100660c2415d90cb0e0a4e049db8eeb027a0cdc13b88ad26b6024a9dcc08324fd4ede9da919b13a646a29c0c3090576432c0088e4d02823a84019834d278a4e029ccc6e125a54e068df870501ba0044726809710b21dc49c049d38e224f0a184c30923510c6636f824e861346d40088e4d0612004472681411d420c648c186e7276e47b218cc0111c9a05047508033069a037428989d320f61b849dc80111c9a05047508033069a03749bb83192382216c37292890e664b3438884eb2732466a9dcd1a90a3a4ee24e9c0111c9a050475089d327b24ede38893b6a7b31ba439991a913a64ee60088e4d02823a8429c93b7a3364f149ccd1bf0e06004472681411d4200cc1a680dd012e21642cb87711dd6146c86593818ec609da955d1c50fea47028f6c53f0e65) (q (ReplayFast.packedGroup 6 0x47147a480350132216c9ad923f10fa25c49ce91ff23824a8c369918300b209ac1348399076e0f1c953821f252d4a9e0088e4d006a03b4952821f02d60c36807846d03160c341028ea0a54706140088e4d0d4647147a4803513414a5e00a80d1254609aa8e2c41d030a03b40088e4d237e05d48e086d11342410e01c803323063a8406592a49cef1bd48c180391341156691f8063047200e4369884328824b4c2ac86530b3e2e0e42988e6883b037407681c5219601fc8cd870b0022393403d8f89083a46f42948e7700062e0c775c5f5236939de0088e4d0a522bbe3858063030a23869fa8098908f243c9f946a381ba03b40e290cb1f1200447269153133a46d220ec0dd01da0714865807f233601ec7c48013030a1ba41358399083a454c4b283df2589107600986e904d603b403d807f030a10fc9c8418581da037414b81c5030a432a0e2c07d1ced06160088e4d053e0a8c8a993ad237903b60088e4d083a432c0c280ed0536071402a907a8be34d6c4b883898e021c9a076d1b5083a432c0769183071200447268eeb00be00e4a15809726b625c42ef91bd10b648fc9bb92aa8bbf1c0496345db809e28ac0de92131d890e260088e4d01da4f2c8c140ed830a015c0e280ed2369081e46f88b3060507160c2841d21960044726829b053e0a8c83d9153059646f2076c0ed1d4207141c491bc838b00447268eeb0a624e0c0e28011000239320e2c41d219600447268eeb00be21649ad877112e2176c8de87010a620714a1f911f283e081c8a945db81da3a841c4d3e7235107169ad8971083a432c0088e4d0e0214c439340ed830a015c20e90cb1dd6004472680ed237a0a8c38081c52086470436891b50a624dfa0e2c41d2196004472680ed237a1c0477582a30a3a360442c877100be50fc9ad8971040e07148a943098d725032103c41d21961c040088e4d0546061402b83df1f121c9c0ba86cd0daa1b4483d91c107961784136851723aa06f20e2c41d219600447268eeb01da46f438082a31b02447c9ad8971284903b69e38185236a004472681c52336149c20e90cb0e16135437380dd0e1a3bac09e80c90066015c0c1823900be368c6d285010ac21ccc14b8d8110b6216443288430ee24b4407780ed04ee24dc984850d08f60cc419a83890be2211c47041c58dce061406e870d00ae14d49e685db038a191493f9351010618420e2c1850dce015c29a93cd0bbe4ec406e870d01ae162c882873326a219ec33a876f0b620db488f4185883a432c0088e4d1dd6017c7a48035238a454c14f81850276024c42d81c5247e3e24103869f0e161c048cd91bd010646d49ec80350a5a48ba103ceeb0022393402f841d21963d2401a91c522a60a7c0c2813b0126216c43e911f040e46f418491830d4646a2352c05104d11a8e0088e4d006a056c8078ea1040a4aac2e883a703250c2620e90cb002239348e29153053e3d2401a8eeb00be061409d809310b21dc488f8207237a50fc42d928906124e7c83d4207802239347758f49238a454c20e90cb053e061402f80350276024c42c8771287e447c42d9289115e41ec103918306130c248d4468391be4a9a184c6f500b20044726803500be04ec049885f24be216c43e886502b6403c7508205019203ac07682f30ac20c2428284130d05081e20e90cb002239348e29153053e3d2401a8eeb00be061409d809326b625c457741c590b21a940e24185802239347759383223e3d241038185095a004472691c522a61074865829f006a3bac02f809310be4d6c92f89710d4641ec1849183083e0e641d391c10de6099c16391bd0e022bbe29792228613016418488da8d47217c92f83a3083d1a0e2e2819286130e6420f4207830a3d240088e4d238a454c20e90cb053e00d4775805f05e611fc88f83712836024c42d9289252e41ec18a8aee830b46a418486a30d3e3d240088e4d238a454c20e90cb053e00d411c8eeb00be368c6d2911f0d0602644d1885b10b20cbc198833510ca4a243b8838106fe50fc17983db252e41ec18a82531d42032409e80eb1086081c102818511be2ca4953c8ed096d4a5e1d182488d07447c7a483090d9a004472691c522a61074865829f006a3bac06e851d25ce46f438693cf0e66216c42c82c725121dc483d934d07460cbc94b43099e92004472691c522a61074865829f006a3bac02f8309083a432c95391bd0e023d240088e4d238a454c14f80351dd6017c42c935b0ee225c43418f89285a26848cd542d81ba1c5c04194270e4d4a9e8d4911f1e92004472691c522a61074865829f006a3bac9e7885b10b24a243b892a7065e4d329e7c0111c9a017c184d38306114d3620e90cb0022393414f8eeb00be09dc139870b07be466c7c4853927714a9e1c0837f058e0bcc966907aa38b00447268f49006a10748658eeb00be4eb48de82a3223e46d4298858f10b62164944877126420cbc8e284c3285a447c8e284c3279e107486580111c9a3bac02f8f49275a46f438082a3236a14c42c788590ee24c84197935b12e2216c944911f006a0584953934ca79f00447268f49006a4eb48de911f083a432c8da85310b1e216c9448eeb00be21643b89321065e50ac38082a326b625c4432900f279e50b40ad8ea10192081407582f3269b0dec161934ca79f4f3c88f542d87020dfc16182f312b6) (ReplayFast.packedGroup 6 0x3a8406580392306136c01a8f49006246f429486ff028241ec11d818501ba05ac286890d12224d2c0b888632642432c03e80eb005e0f640ba936f1f1105ae07680111c9a00340198ea101ba4ce4076807b1dd63e22075c07d1ecd00360a0907b0116003417c90ca801b46f40088e4d0a52050483d851310b200343b8808b030a25940759152801b46f40088e4d0a52050483d851310b23e243b8855921964c8442d886510fa217444b935b12e200348a9808b01d70b0c88f400d830a1dc4865893707b203b403d80111c9a46f429486ff028241ec045812101ba10448ff82df23824cbc3798ea102d6087c8078143001a3d2402a83cb04da0c1c18993ba801b125c10282350826062c00691e701d505ae076807b01160614012801702d605d49868f4906e609b48078399110915660a0907b01160be6157911e82fb05e40da4141a37a0614076812101ba1d7c0088e4d1b46369401b82f923360194294814100fa432c04c86d5006e216c42c92890ee2256c127932108ee0b940be4141a37a0be48cd85591d42004472681850a5200dc20e86d5030a05022acc0ed2672037217cc243011603b406e80110e2e01fc92682f91d424cbc17082db1ece15641fa867d044d15660f38f668a27061400880991c990be606e871701da01fca1380111c9a00dc0c282f906af22849ad841c85f30374076911f0e2e01fca1382f906ae432a20ed41301310d5e07680dd00fe3d9c1a78717038d0be68de80111c9a00dc0c2895b05ea0be436a824f01ba03b4090875f1b463694031817d115a4d6c9bd417d8e02018c99085c9287d022e0c280ed024203743af80111c9a368c6d281c52196018c045907b006e05f41ab807f083a025c42d885925121dc4289911f25b63a842ac91bd0e021b544ad9321287e093c17c82f50b930e1c24b83be8ab303740768357061a14e48d4451381ba144c076441d81ba03b420e8513869e447a20ec0ed06ae04ec03f80111c9a04e406593c51d410f1e23b83870783125c17283bf90ee230419f4357a36a466c1df80dd01da0714865817d00223934045907b006e018c0c291a906ae46f41e0809726b625c498a43c1877e037407681c521961c2c0be8185078e4eaa1abc0dd01da0efc1ab817d00223934045907b006e07148658063030a368c6d2853f23060f041e3885901310f1e06e80ed038a432c385817d0022393403181850ee24b4413b9309201e0cbc7c4814300f6447c96d8ea087831c2c01b8063012e216c42c923f25121dc496892d328824b34127893704ee14342aa85b50b9211dc1c3849705ca19cc43043bf811641ec36a91bd0dbe4aaa1abc3bf237a46a406e870d01da1ccc357921f07821db409d83570b623b3433b8826877f06140be80ed011641ec36a83bf00f63e248d483c1027616b498a8561011641ec36a817d0022393401b818512da4fbc91f8ea125a615dc8c143bfa352022c83d86d50022393401b818501da03741e0813b077e226496682f3223e0d3c1be43bf8276004472680dd01da07148658063030a1dc4986932101a20efa1e0c17d01da06145848155223d0efe197808b01ba03b40e290cb030a04ec986911f01960df41c0847f065505f607680dd0022393428e830d233614a40be91bc861b01fc483417d81ba1c34947408b81ba0044726841d01161474483919b0a5246f438686e90e65022e0458f49237e47040088e4d01ba03b40e290cb00c605f48cd841d120e0c348de86d10e0201540c291b50e4e25b491f93c123061bd413583bf10010c360c280111c9a14d48c191b5059700e42899376811710740be919b01ba1c5c076924d0bde004472681c52196018c0c280350596460c8da80990b9a022a165c41d02fa466c06e8907030f14cc8d4417d883a037407681c5219600447268187237a1ba41658f49006a0c340be83c71f1217741d883c1077647042ac82690d460edc8c184db25ea4df2351c0111c9a00d403181850a2515660088e4d006a018c0c280ed002a01642ac91828bbb0c340088e4d05963d2401a8187237a1ba420e80dd01da07148658063030a09ac00a805923061fe48e085598bba0eda1e3c0111c9a0b2c7a4803501ba03b40e28aef219505f618680111c9a0b2c7a48035030e46f437480dd0e1a03b40e290cb0e1608ec0318185002e09ac1d883c1077605f44708f8882fb00b40be87910d961cfc9be430d802239341658f49006a061c8de86e901ba03b40e290cb00c60614351809910b621f41e3801702d605ec1358269043e0e64242830c878f037407681c521961c2c0088e4d00c60b2c7a48035030a026442c92d10a1a17bc3b8893707b21a8c20e81fd03d10ede2e891f48597061c8de86e901ba1c3420e80111c9a03b40e290cb00c6061402a82cb04d61a8c1da83c502ea0edc42c904301310ede06e80ed038a432c38580111c9a018c0c2877104ee0cbc10f940908d9061e0088e4d030a0edc0c38f4900aa46fc1df91c104d61b4473b4187876e037407681c521961c2c26a80111c9a018c0c280350132216c42c877125a209dc286832f030e0f048e086d11341061e33980111c9a00d491f939d083a037407681c52196018c0c281210ebe368c6d2826b002a0164028813923063a8409d86d32882061c2da800d0ab10ede06e80ed038a432c385841d0022393403181850d46))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec41ea54c78e2a1db2a52c317278d501637994048bc31784a5240dd8e220372a62c6e9058e1cca521c0e11485530e0278114a5c74b8c96653a1810a4e82a60c8b911e552fe46f8952a97b1f5c306499d8a4e26720c3c5f5030d526e376804d0a82526aa5dc839099552e605a8732a96f01240fb54b5905a204a588cb4b15f603a458854b38f42204aa58c7a10f2152be90c84baa8f30154a3c54ad90b6024a911d35b12e2488aa54c6ed2951480638a9200a957015c99a54a98aea026aa53c0650a1952961e581bca5d31cdc97454a38dda526aa50c6b70eb9527e37e8726a93b0974191549b8aea1402a4cc065054a0262a4bc29f013152561d283e114c5524e3d785e686af0d5c126549180c2024aa00c0612801523e3898290a587198c24492c2a91b17cc94f93ae827f1c7c042813ea91703a4107548984fa10bc16f48858c9e03a4107888528e9521e37686eb0bc5521633e87df03ce1842a41c4b511a623c2a40c73d0c9148760d9921ca8ff48a40279426a8fb08c456a547b83c2079401754798796511aa3bc2ed06bd51d6327937ca8e71ea43dd86caa8e3128c33e81e7044d51be3378d48a8db19441179452a8d7128c0ea8222a8d319f40eb8224a8cf214c49c54658cfa075c11354638946078c11154618ca208bca29945f92461a22a2ec67128b719441179459a8a6515e491868aa8ab21d44af4305821e0872180c305089a0c02a29c47b01c2083aa28ca05045e26d2a27c36d02cd51362478812916f19ac45b54278cd6509aa21c44706da510aa25c1a307a551263918800a88f1bcc13654458cd647eaa21c27f05ad0a0e217828305ad50f62d5816686c31f5c33d882686bb0d84234835ca877069494353cb890e4f2aa1bc5b511c950ce13e840ca863076c0fd4829895220a2a16c7c11d7550ae0849228a84f123c10c5425891e48a42be84cca83f042410b541b86da053c1af54138e3a0a3aa06c445281320e42644441893611029d5c44527554fd62418814a7e701f414653ef85ca1d2c0748302a7d70b94138833aa7d3127c9ecc83109914f3e24d836f09894f2e0d18214a78f1bbc13453c5867e225c2cf420785ca081a9ddc47d09914ede21c84c8a76b1bbc13353b18fb2209a9d6c5690c5e1a129d5c48109914ea645f833ea7471bcc3778816a47b042491e539f86d6132a6f0c483107237829cec74b26f923361728302916f123c40a445b891e12e2229c47308b623bc259845508a60c0c1d788cd116d116e45a88cb08b54e462d58004a7071fc4309537f830617529bec5550ad1116e181845b075d4dee41b8e76a6df1bac04d534d850e1a729a5c42909894ce641c80c4a65f155447240f7820603da973c41909654aae0e2840c81ef03dc01752a7871a0f42951c6450b154a7637693cca52f15542b2528f8356179a417c677105e1a5a91dc719051d47d62de8180a3cf0a6c8474931912a24c28f1c44509894766914866b063a20528e2c1a307a1470612991bd10120c928dec253079d369623f83671b4946d62dc860ea353041c914519b84e20faa8c1c5550b3d454e03e802ea23f111406250cb8b5a1a6a83dc341118a2352821c9250d09403e08583289f131c5494e4f67893210b42624f49870e09c443c88c506753bae24c842d09912f162538bc49d9b1c6c9a84ec188d60c92750c1b1043139de3d888129c9b1ebc4094de186de369624d84ca9b4711dc32980e91aff06241084bc58266047a577c13306bd238690f9418912f232449348859232224243ec71b0c0521763798266908f041c10d46a38bc6015c7814421893210848ec45dd84fa0d622e4c6e904cd156632f821a85f3020c938418b893210ac264418780c6149c385809925ba14320c2c5cd0c4a49cc0218901245d05ae374804b04d103b629e8d7e81bb1b9c9f5408b86320e9425e4011808a0c6491d9376801b0374076808b001a062c186919b00221c2c86582bb223d00460b580111f1105ae2ee855905f20374076818b061a466c0b5800d01160614090875f1b46369403d818710b621649448771259a093c23b911f0a360b4499790cb22a63a8449b827707360bd41ee83be830f172417c81868bbb17748a9855927460032008c0dd01da062c186919b011600342ee9153057e432c38585c905f205ac0c2801111c239322eec5c90ab20be40b5800d030a004472693a90131172606e80ed03160c349da919a8ab30034045907b058e447a289c22122090be606e80ed03160c348cd800d011600447268031006e00e401a8033276e41ec8c18f491d42454c11d82b509b6032c6f090cb236a26747c4823580f6478a0e3c70b04ed062e00687310115061e289816b81ba003438680ed0022393402e806100c601947c490cb02d6466a006c0ed01ba0044726800d00ba018403180651f12432c5e2919a82d70d547608514828305dc1cb400da37a00348cd80dd0e2e03b403f9427030a00447268141230600e4369809926b625c48de80dd0e2e03b403f9427030a1c9c38090cb06aa071c28a414181ba03b40c3830c801b050483d91bd00223934283800d006200e401a803323063d2475086f502d6062c9e685170aee153a0b5d1bd0dfe00447268529001a00cc750816b065e03b4065818512e24d6c000813b027201ec4238f88831706149f4416b81da0044726800d0066) (q (ReplayFast.packedGroup 6 0x1d44ade959cac1f287c50d901f10461ff43c8870d0d9557e61908117079e009c0148467203e209aadec18324ea541425592490e2a1f3c90981210d96287c55884752bf20832acec82d29f61d443ab87b10912204c31e83d307a208ec129831708ce209c80f941314ba2a04ace95bd147d5836ae193ecac1748140df560981c2397ab03c2590799581612c83d2ac07090c1e756018eaa205aafdc183035657eaaffc4a90cfe481436595b50ece0d8aafdc20d041219540708cb4aa9311d46ac95492bf557f62d78fcaabf750e49f655f58cce198cafa5533902e0f4c3a19532abf3038c43755f7834e0f32afac475189a4fb4a878cb0abe711d49f655f18ebe1f04ab055d3895619fcae955ef85da11b20c9c8f30961063e0c98003031d57b631f86470b1957ae0d5838f2bb957a612183d2abcf124cae155e58482567a951c63d2545578e242825f0f6a0f3a196c1d30659578603980beab27044cac955df89565552aeec1cd23e9576e1c791fcab6b04dcada55d984ba069c1e955d7835a0c12aeac8b91121574eae693caaba3097497f55cf8f024a4aae6c229019655e2ae5c0810521572633f91eeab8f0344abc55c5833606b401755c3911a12da996c48726595706a3d8226ab7f1574abc4995932a01f492455bd84e24212addc2eb08d91bde3ac86f6ab7311ac23292f6ab6f11ac23283ceab6b04d401755b3832e00baad8c54f0aea1532ad7c227241207a23c8c3910f21566e396959aa5274a4c1db55ad879e0f44ad5c05504d156a64be88f2ab4f2a04ad2c493096d568e37586e310095686254959888071f5c201559f871e00baaceca81082e28faacdc7b51001566624291fd24260e443655597a5fe08a2aa1c66109e2550c2f1559592324df2ac9c66904395336a6683d4ab2309fc09b835cab1f066c017558d877a179a3f1c35b2b0a0d7a3f0c4a90fc61f8497b558b9fee001414e8fa6ab13014c2a852f7a4264bdc236558780a24d3aabec4952af9561603e93dcab07086c10c804f264d5606446844aaaff3adc6338cdb1a3e4fcc1388f9eaafb124c6674d53872211b2626cc4d27da354aa9bd53707a955ee63993ed17ed55e6113822900f604e2abbc0530a091dfe33f84ab2a0a089c11487d700f61dfaabac02503d155ce2be85aeaae3407c3b38824aadf34fc2d780e31f720c74732556d80ee0a32aa6d54d0ef155ae2d7910caad30dfc7e35567aa0a531c93a55658b5e3ffaab1c3b108d9558633f84ab105525163cd898b1289557e0d8821caabb1d9c365551b8cca546aaadc0e526f955661758740aaaf122c0898328aaab048492455538eca407aaa8c3651f8d553e3ec9504aa9b1d7c93a554b91ee12daaa4c495092633d4aa3c8a51a6155162538362855b01441564ea1890e3a82aa1c6470b0955060d585e88def13cc37b553f89e217a2a9ec6cb2a620a24204553b84b61b2aa9cc38d237954de235832aaa6b072c19582e7070154ce1218300aa631f4c3ee86caaa5f0394181552d81120522a95c5692a5323ac45d5507890e0862a70c25305c14e3e158938e94570104515502f8a8a40ba9c9c70b2725221623d8884a92f018ca4b54998a4e52621abc03d06ad4c3e370930ea4cf14ac9334991802a2642a48c49d2a0d480e33792028b0302142c0547d8dbe5382a06c48328190a0e0518282a71b08cca3e522f806a52428e2c4872389476624691d8883b00cc20e45df8542177a8dec4852379163e298858ea3db1b9c8f64b4f808a2d3a403c043245d0fc60bd83f08403014c9c64173840205ca3c2c8070f09549e23d948aa9f71224a7d524b80fa492a9ccc0452731071e03881c6a7d3120c9f453c18a5a4f021dbc043076d211e24588469d43199475054ed8cba20ba9d9c2c3276515fe377857e87730ee4a7652e58de24b920e4c05903915136335944c82d70b340b551d18a86474228cc0850a31236e02c88daaa4b1274a3255238c9e1a2aa45c6572915548633c8696aa3f195c25a888d2915547610d947f0231546e10c821b01964952a8cc1af0439545e24481ab0f7a0f42a8ac27d0d39544e0c18208a67b19dc99e551188e612c2a4fc96d293d543e32a9452a7db195c9f6550d8fb2102aa85c66f0ca21a22a84c41708954aae33f84ab105610cc0ea92ab08bd541e1ba84caa407185c90145dd89421772a82c67f0956209aa81c5550ca618eaa80c63d0c864a3e3db928ea9ff0754a7ec4a3080d53ee3d88810a9f3120c24e940ca2a70d6c1af80cb22a53b062428ec1079d53de334821aa9eb1d6c26653ed81c6083a80fc7d527d9117e255901e8673124c17284b108be0f6c19c54f380960b14a52457f80a20c84136456d8ada15fc32445818e3e493433e8581044d53c6228844f11cd53be01b86d5134128ae2e783a9032104760278213023a28aaa76c1770f154c8603193208ee748fc9448772a5cb015c97254eb8a865082a74c0450dc25102a73c07502ea07ac0f45393a6124e4c9b654e58e6e1c5c3b454e3a4ba0db49ee54e18752093aa6fc01324dd53769b28276a9b70bcc4ad427987be09e2a6cc0450dc24b32a51c53f29454d769b8935d11414dc63709370a9af2b740c48ad4a9ab1b4c96954d38a66528aa66c0512999534602a94a4a82b0164a525293a5265052a67c1eb01755336377832104d1532e371875ca993) (ReplayFast.packedGroup 6 0x48a2831c3b32a0e224c335848702761ec440b837f2bce51149148d6b1ad2035c83192152c9a2e8c1728d4b08e6563cb0188eeabcf541c66d88291765563e23984b6aa0f20e4b2d494f9d42121c3349355129e2644ac795069563128caf34aad955a2ac4017532d8f6e4cb2352c6f30d4a0f32b2dd62b11254ec625293b08de70f3437983d090eb21d40a45647810607a290ac38d2429580e45a960310ed58ae3d8944cabd3060ca13553b83624cb41e983912a7535961e786ef2b5933b6831846c9127224c6768c3d10522df2676c89329f22df24c2c8eb0ad1224e24487b1076604ec0ff964719da0dfcb34847b01c20b94af4962b070a261440b8743060622ec45c889328a618acb2d849510f1261617280e108f607fc09d864b0cce261408d8d652cb559a6b2383b3194e20a45d1566786fe397a676cced105a33d2b23c8392cce12243d892c31022204c3a186672c8e0ecca7c8ba2accf20e4676c3b31906038424487b1258620444098ced0e86192c333950f2a8e339ab23c47b01c20b94b239665abaa0c0ab31c72f05b958160d39604abd311ec44588b3041257a417e562b88f60f3c1e88243030658aab30c2e505f9580e1c2960305f958aeb158208abd3060caf4565d80e602eab2dc385071a237c24b8d1e8b0b19842c256518cfa079c115564d892e34c2b23c47b2a1e3132b15d5d505f9423e153908eac4f58bc20555fb98aa038465e4787ac5637247d082a31f9d0ece1d9843d0f0e1ec41d9825328965134accc82d17e9565e8ec8fc6a4b719fc9024787a4b61e1c5be525bab321d5c3d880b7076604ecafd9597087a1214173825306ca0c8c8de83d708ce0e4497f81172ca2496aacbd5fb07660d9424282e704a60c8c3d88787087a094c8de83d3071e565aafdd5fb08ea1ec405b87870766598443988ef087a46f41c6957d096d57eeacc87430f6202dcb2383b304a634fc32b80e32a8e59140c1843d07a556663d887870766121440b8663087a094c24291bd07a656dc1c7832b2b2f013c0db557f912221c4ab8c12502895526173836506491e1eb238829187a0ecc21d82530f6202dc8de95d907a656dc69f81830cae038cb22889112321e1c3a1937c8f0f119c3d880b70766094c242813b0656565c40b43b3ac8e04ec3c3965b070255241d995faaa9304ecb23965b0f0e589cabf83810eb6104418b843f0f622f643a88757090a0f5412084672c9a287cacc9549105a55c2b26c7872c8e596cb13957f0eb610fc5ec964d11de21ccb30564dac8e1e1c208843f08962f62b13c485284e0f0cb2f55fd9fea3fec2e58fdcaaff1e1c2089647087e1ec4a7d80b7105a55245ec51e799b60494abf4e05abfa40cc8f38e04abfb593415182a920311e1eb2396270f0e597409d87b1016e57f2b30c47527da2fa2b2fc66b24520c7440b565d914a5686ad08bd8aadf0e34250846c8f0f589cb239445105230f45498a95090a04ec3d880b72bb2129cab795db102e56d43c35627acb6591cb135549aa923152b2dc7b1016e596609d96578b5e3ee2b2ac1d92699594ea8292750cfe1c54b05565186b200a497456478872591ab27ce0d212e0a6c81e564d9bb60a746f4564b8d761b043b4561f890a0974b0f5649893a13223ddc4850f761d5c408564790724ce424284c908ce12143d894fb062e0f3ab22c0e30415590e32280fb01a959062df87d10f4a1e42b1fc4052ac1486e3a1921aac7b0e34203563b89ca45b2b1cc22700f608a2b1bc643044d58d67cf8eb7066e3f02b19c047017558c602781caac5f1c7403e82909acf359c748562dac5a0a9414f8f8aac5b371414c8dc2ac5758ac150829f1ba158ae7d582ab1b8958a61da846ca6234f44988562782760e02b12c391079d588e2e19480ac4301d40f4561f808e0c8ab0ec49f099141ee83d919aac370204753561984be3b02b0bc01703d1585603b93dca223444c88787752221584e28e8726ac2301241e955178952545ab07c5cb226557ee25391fcabf3043419155e78fbe079c205555f8cca557aad2d4130a2a0a340408612ab432f3420b8b90932b19fc255899487db19fc93a9505044e08a43af87c1038204841f6482ba4ea49243af8121067d1f963f2882aab3b11d42398c06ab2f18f4acb55958caa0832a99c1d703ed47163db81ab07a5359e09e8e1c905347146b39445105232f423984890f6210fc62a80e12a6623bcaca8d31071a0f441e795fb0486224445c82fd08aa12daacac43f0f6220a465e8c552a6623bcab4c4732b49551eaca8890aa670384239848910e622d4afa95fb2a65359e24487b1087e359c0d1866b2896087419088169acf47144148c552a8e1ec405b8d5908ea579c9f6482989121ec421f882d29f6204c31e86671052359c93cd40f1009359e09d87b1091220b440986670c7a20a42d784a9104e1f5c3b287670c9618fca7d944d258610fcaec87572bf25684b078abd158e2ac40ff84750b6a038c9f685550ce6359c93c55178ece1d94acc51c5887e55a41c687b10912545c8e283d103064cfc62a8cf51aba11d424a86552b86083299fc82d0fb24cfc4095569a88a55f43d884892ad2315467a959d197a0b940708475096e2614477864b116a205cadec7430605567662a84750f6202dcb068d58aad304ec41695690f62122441688130cce192ca7d843f0eae))) (q (ReplayFast.packedGroup 6 0x54c28e4d1c917ee0384b528c670766317c41584a72a26318c24984132a2223cc43881452aaa31eaa89d1c92d4e31ea8e4c82b2392544ab0bc13b2cb5544ea898fc6aaa74f6480f5513ad5e31528e4d1c901c204ec08d96b09347149c38589a2a3934724b5696a51056199c07083b302764f64a899553088e585c33f92752a0a48143b387650f9e1b2c013801914de29fc08a84131cfd585eaa98447076634c468d841321c5554e25380e102762fd472f92630cfe0d8476181372c2e089aa89d3d9152a2a4c6a592752aa654128e4c82b2d5a5a94b5780e108f60ecc09d8bf5088e34c468d8d4b0926104ca888fcb11de16c44399513239115b62b685e2a7b3199c9ec56ad82765ab408d80e12d6304eca0453fb85b24fec16f56adad5a20aab57d275069e498ab56d6a715a62b3c5fa843104fa0754a7f943308c65aae3ee9306ad4b20e4b52882aad53195c3a59546ad4b120ca7c8b91273f126c9cf53d98eaa1eb440747e5894a1f92983c667099a204c3a78755260d20ae41593d90766324c62c813b06fe2e8c65e96272d2b111c7d95627ad4e589aafac7af101d20ae9ec83b32d4a20ac6128c19187a0b9424a888b2a2223b493188bf02420cfc68ac75f199f20b493a488b88265a9c618482bad4a4f6441583b3198e341441692750ebe577c172849501c211ec1d99695067e543cafa88c11a2a22d43d783030e86203a415d6a527b204ec1bf882b18b6336c66792630242222cabe842f1765222e070847b096e222c4794ccf99b63ecc2098ccf2d4f20b4aa7482bad4a4f64416882aad2b0384437488b90e20512415c82b092a125caa78d1e905749d43af82e501c220aca29862b2d2a2304aef833e90570b94255888b117e20aab52c3b31a364f64b528c54aca3128cb2856a599ea038423b82e52d3e5a9ca29862b2d2a5a92b53d69f10e65a9647784b71a955a7e24a8d4aa7b35a7c41893d909061274265813b08860df2b51c8cd2baa522a9ecc49d09064f64b4f56a18886131ab4fcc7b088620e42419648ad2b11ec0ff8873116a21dc104968b873a0bf2425c0711096071ab34c73105bd58aeb1585dcac7b12943ec9244ac5711aca8a56279936104c6535607882634c2afbc3932a2957be1a7837eab4316f42dd8396a9070d4c46e53fb8096511a955c7d925554c6ea3581d52c4e53fa956c39308d939de374826a8f470e543d192fc86870d0c00343419d0e4cec81e433d8682115419e4cf98fbe07749fd93a10c25224ea41894a911f012c0fc47b38f662012414c4790caa062410640b180b202c21d6c4b1240e0eb240dc81b19f2106468f481b882a105c68247e1911e0eba220c017003e02ea210c329064a01449b543b3a55a109c24484210cd6224c95684a1071a4f2490983b304fa1024b1587b1079e096c3f08ad32a610ece1d984210cd64ab41c687b12d211086956842711264ab4250838d09121104210951504fa10243d883d1079e08ec12d82592582198c25093c910511f8640d92050fc120a6a9884e109b6178a352c4891ced108609d83b311261224956838d09421a9421083831cbe59a43cfc7b10cce5a42210c44102760ecc4498489255a0e34250842109921e7c333969110120e3433396910f7a122425086a508da49ec1a2963d0de608a4322858b0b1a13d42d8479f8912224c95684a102760ecc1c686a52b4111064498489255a0e34250879f08825454afb882903b2073c54a8a932bde00ba3cfc13b0766224c24492ad071a12843528799076604ec1c188290f3e397a352d68b0d494ab695694452c062fd2956d31b255a374433395a0a6374c6c5fa55a1876604ecb4f531b8f624c6c9568489076604ec414879f2d2a204c73286670b5d4c6e44984a70f314ab609d83b30236199c44984a709121ec43cc8813102e15f4b4a931b087a4ab47dc531b894e5684b03966f08da0454761838f003a08a498d8222ad2b224c25387992d295a7eb3494098b5e39923cfcca701c230f23ccc48908725022350c79f0d421e62b4ec49b28191a96af786a4ad3711cc17f555d8eca5572b4cc47306055a5e1578362ad2b20a44168d4aad27004c0db56918912359440b46f3a5821bcaa61c3d100aa0f3a352d4c30d495a3e02482d6ad1b00740098118ad17581c23655f784b257dab44c4890f7a198c40b524f89f606cc92756878cc2163432385eaad0b18f4114935903f95686ad083831f655a0e321822aad03143c2a7567f85da03f47c9567d892612c2b3dc4f1249d4d360f1934c84c7098c1e9567981020d72b3bc23f047a0d6a379c3cd0de609a2b3ac4f10bc559ce0f181df005d59c68f3808106b159be027805107a5581e23582ed022a013cb0351e786be0d646e2c71927b9224e4498427076604ec8f38dc506fe59bc9148e5f2cd252d63338dd189121ec4a5a4dc58912479c44983b3027610d4418849f06fa132a6e1cdd11b8a0a746e1566fa3ce04ec33f966d89565732b35c0130271596e08d96691cbd479eb2d91e717e959a69998c0701c632c246ec0d111b958ceb198047003a04528f3c893076604ec414843b06f2479ab2dc43911253a167008ed7027a3a12b26c66b116e594c39b9274ac071ec4416944cabcf199c266874f2ca54cce0709332abaf19a424395d6aa0f21cca29506384e23c42449c13b1126418c33f84ab2b9a) (q (ReplayFast.packedGroup 6 0x40f41cd8878aaff0eb4abf8bf4875b0eb462a822d17ea57a6a7c8d4aaa5b070c8ec952cab7f564c25395bf0772088c23682ed065935fe23c8d7eab83111c0fd5593a84e0654adf946a9aff19546bf557f82765134241818b284e0ee424e9649291655fc23681ed068a088aabfd48b07da0df2ab5c6630bc5556e33481a12d4955460e795f6886b10d49dd533383b63e7603981fa98f319f4ae04a398916564a1d6ca3926660ecc68d83ad18f631e46a5841908e228e409d8c55038612346ac93ed01c62244439887111de052425880890922544c5fa8e4d03aa10cc2d781f921ae3e747454c79a9f22fd251cc3ad18f60ecc68d813b197a091463c9551070628e2aa8cc790766346c1d68c7b197a091409d8481116e21749149573000931e61d68c7b197a0ecc68d82452bf631e2a8cc66509160434a8c552fa3b2522aa96c13b2ad54cce0e191d92cb13e769cd804f072606f21a0c245207a0d0413393d926653d9e1228f9c90bb21749da881098f339c499d8f9c947b035c9144a39a89a21747c6484b89063d9a415c3870fc1200e2418e4c875b0a5c1d6442988e20eba1d6ca3d01b20ecc68d8ad3159e0eb42088bf5082634c4a2688b70f5a1e842148751105510a6247944d0f5a2b3c56984ad076604ec401837f08524c1cb2c4803891e22dca2687ad159e2b4c13e84a110961d7439b82ef27920d8c1c995be875b28f41d98d1b08e22b3c56980d9091e513445b87930f5a1e8451c952f19ea31e417387510d961cac14088032a2634c425883ad11e6090c438832305b6035ca964c79891e22dca2687930766346c2388acf15a631e43d087ad2bd210a4983552f947222dca2687a10f5a1e4c1d98d1b08e22b3c56984ad2d3e12c447788b5119654bc3a886cb1006554469848038e5610c4a988802aa5f22dc3a1944d0f5a1e4c247866b159e2b4c68d8cbd119a035c072821d1ab2060c98383af08520e1c6984a39a89a1e4c1d98d1b08e228e463cd5132afe34c251cc13b076631e41b28cbd116e1d0c68d8471159e2b4cb5684552ab628e448e8d59117a54bab56c13b076631e468d8471096223bc48a955b86ca32f42478e4d1aba22dc3a18acf15a628e46ac86532ab531e62568c78aaa30e1caa856ab80aa0c8ab52c10f042d5a861c98cecabd3128413e843108524fecadc940f06b556fea3f95b4aaff0e1c25888ef11965546af483aea9eb1914adf54b385ca11dc43b548b89024b82425c447109533b6218951498f347641bf4c59a84e51fc0dd482baa6220ac3654a3d81b20fb46a54a398862212e24793072d5620ae3958802885310c4395828505be0b64025826c87db22dca26848f093a59249149427099610a41dc836b06e233b21cfc8b510ee0e7c17f43eb888613220e1c48d29e90366a45882d10560fb4a458c5918ce2fdc23a8a390766317c51e84a9065e49d4a82954f06c21d7c3e08c6318f2124c1c384130ce6224c25881c1038623b4479845f2482234443881210b420fac0a3814500660364425482b905620b4a454cc7891a52ca639c48d08d920ae415955107d9313613581ca87db20ac24683ec9127104c449488b8cc21634abf858a8fc311e43f0882887db3164a4583b3189a309460c8c3d11165a9c6188471092a12c447688d1117e12ac41683ec989b522c4158c59076631346638d0508ea5ab4b528c731a213136a4596a12d4e5acc62656b5ab4211b2626d57d08f220b472695c318995ace41596ad2915583625592132c1a2052b58c025003e04e2b50d48b1056316423c96a127da34fcb56c82d29e9016e27d805aad4320aca458c5919b620b4448887129ea34fc0719570aca71f5c9b9557f89e216c262cc82b18b20d9ca45847f2d6211fc1b3957eac1b1d44b294633867e4f14460863310ed55fe24f88352d41522e415948b18f655fc6a583b31a363154b56960d1a62544c20996b2ac1b2b3c569960cad5b12341d98d1b08f220a49f68d5d2d5a3562b59c3b31a3611e4a1c560d891a0b9c253846d06ca1774b06839306460954ada557fa91620acabf8c7a884312343ad8421016d5ac68f18b90ad5b1d6c7d656a986ca09f42509224ad4b30940718d10acb716c47ff45ed8bda0b5ab06c4a724260b9c236836504fa10c42ee8393244a583412a804705ad592e35e86c30ed1589e0128116ac1b592cada557f893611fc1b29304a69712649a54c4d88f220a4626557b88ea5832aaac7af016d0eb61c3841307593bc60dc8ef0aa2319f49b9548b98b220ac1d98c5519ea346c6a5969f2a22522c6ac551188ea12343ad8fad1aba12dc4468828a917352c23a80e318e755fc9f64c5b847608f416c4c5998b2316c41583b318be2fdc23c847f107253d4639957b01c655fa726c6631c99478e24e91e2a63f1d8c67a47e183121f828e4c2550222072a62cd31f1055292e1c9840a905720ac8e48c59291620b41d99511194e324c60384791496293cb1392752a0a1d94b538c9b092612c4477887327da554c6585511890620c49cf548b997a4726a4591c9105a3152a45d1c9105a31ec8e4882d291654445fa844701c211eca8984b711de21cc104818311e621c4a9681fcaa27124c6985511a39220b4b528d4aa91720ac8e496a701c211eca888d592d52522aa88c667086209f45698acf17ea0754a7f943308c61fa440b874f0eaa) (ReplayFast.packedGroup 6 0x4c08a55778b0655daa9bc4050c1942fe155829f217d13fea9b84fead7345d4b5c56d388ea48cab5cce232d72390ab68c6470c82179ab67c489102d5b3630d8d42ad9734e430e8d44a217435c700908b221625cc88456c988ce11841e756c78d1a486422556c5804a005c08c56c382f206daae8c485064a574419456c18cd6205ab5fd66f25fd4bc623e92f081a3034423647e388d60e343f1555f890e557a905c5bd24152bf6328864f15f95af66e38fbd05463e7a3d5c3910f55044608895370b11512e190944aad6f571410c519188ea083a8bad6b722ea148c8c856bbad6e388cb5cc5211c5d5ade294852f22c54bf62e092fc908b04ac27e88450de20f4ab59c66b2b055ab637286e9079d5a961178b68ad4730fc6a080e316915a7e5ea861717ad59ae328864f0c9a3112a9bc0592a6d2aae327864d1555547e23d951eacc71224a3988169c7f38fc7dc5659887e07f2b18c4872bca0f441e7823b2b89587611d823d05b957e611d95f8a6c30414017520b871e482a97ec38f26c11eae3d592fc95f72bec5a0822f18692bee119823115f5585eab084ab1092089aafdc48507a156ce02795b2abf308f416b55f790e6549aafad189233e14a471d55e78dda13f2abbc6ed2aed573675f8e65027a3732adfc079009602faad1c04b2bc1558e1dd9562ab3f1b54153958580da09e29c6c681271a133c5705537890a014c02b9536aaff11ac23283d4aaeb075c307555385323e32a96c48729ef484cacf846ca89f0424a7b519b892e466aa07c63f030117ee33785faa7f70074aba539b8cca211a446d527111a563a43cc4ab10f14dbe059944ea6bb198cafa531181d21d2cb5152cb875a08aa8fcd44d26de22da375c6eb0eb941ee1228efa9d33494c0fe4e8b848a40f2075c0eb291539fe1c394b29c27091468247fd8dc61bac3fe4d6780724d72631c6650435317e218827d000e1772626c08124b9268e01b89a2875b100423640d9875a237406c481b9036318c62f841318cd2fde12a95f8952719942f248dd8956123c909964c912704340d0821488a712acaa7836103d11006200845287fb359c77242d98926224a075d50509025924255867f044e0ff4b1c926324ea114c2369483273608541b0928281b30eb409d82d901b241ec26793bd14362a4c7098bf70cfe47bc93a926301d6541438a84ab044e58e43e788dd002a55e473f955c91bb073438a832d2b6a237497a80cb27a21abc8fc8c4c9cff098473f8e050fe61cb47b1963103f939fe1308e7f008e568c0e54e139526036483d8a1b277a133c1d6867f23de49d493180eb0956541416c813b088e1f3c70982d705be095c398955d0b62573471fd2cb1c01384e06c907b099e2a4c09d80b90b624432549d07b02760eb4b57838105b22a4ca8292750e2a19fc255963924c612141299310952741ec09d80d9075a5abc1c084cf088e4ef4255867f044e07348f7927524c603aca8282d92a5a114c9cd93fb06262a4c16e87310fd616c40028e13074a3a640a18e3e9c273a2c0a18e1295270eb406c907b24ea5414b5784cf277a04ec1c082d924c619fc8f780eb0956089c0e6845327f60c4ca968447017207ac2d88005228e0e8c7a14a1b943608b454953fb888e12ac90995bb08da237480f8307015a598a9deca1f045a2a5283dc2d9075a127c23f84c91b4a132c1b88411085a111421c8bc1179a2ecc5c88387092e09c4a82927524c61f043af812120f5036606c8fc69d6f397c6e3813d1d6d4dae9b5826b0dde2042924c0152cd539fe0f782269b1b1104b104d8b809602ea1a0c2990009036606c8297075a04ec1a096af07011dfe1cb846c87e71d5c3d6881086830eb416c83670276553c1a084450efd0d061d682d908fe587216cc3f31b1a0b645fb813b075a49249319275099e19fc8f780eb0956089ca8283410fe607bc21f8e052676099c73f93d90b5d0d061f98d8d05b22fdc09d83ad249212ac93a93bd06821224a7d88790e6e49aa1a0cbf71b160d04a9653bda4c649d4267867f23de03ac25582271b164ef424487b129f60f4c43c81eb281e38129ded52d103609148144e7fa596383246ed5b5298d0b6609d83ad07e63634924926324ea133c33f91ef01d612ac113950505b253ec46e93bc85b3133c2238d8b2a5a0b6473f82cd0dd209b402a81fc9cff111c9fd880485b3111c09d82d905ae1fac05681eb1d8639fc8148efb074e40e273fcf291cfd54b6612822d1a093ca61d283a31e5139fe86f8f231cfe0ea40708c24a4935abc1bf4d8d81b20fcc1d98d8d103604ec14b8383075a541493a87152492036414b83b32c2e3ecc9ec87f304ce4b3a924c4ab2b0a49226c6d54f075921e690995e6886b1d3caa943f3875a127c241813b2a0a49d433f93e924c6132c11383f3290621e4236843508a705ec3c643f387e6114a5fbcc67045a2fda6c5cca7045a301a46ec29701b212ac33f8227039a47bc93a926301d65abc46e8d8b045a287c50d95b49b172a5454995b491bb10ec12c80ad05ad1e363c6839691735abc88f4879ad5e0df21f9c3f307fa11b41a9845e88a70fcc1fe846d11ba117a1d6c3ad2a5a0eb4a13947f289a123c5678ad302762fd40ca957f2b7e352c65e94451a3611dca13944d28f248a406b8183116e1d0c3c98cf506fe5a7c17288cd117211dc2298d8d1b16)))) (q (q (ReplayFast.packedGroup 6 0x250c8a085351091250e12387f30fd61fbc8af9151023a250c647c5c50b9e3cf402b93cd0a7e451a4a1c7ef0fe601941238c9f1286218c6474c9f8fde1fcc6808c9f214934063f987ef080a0aec8714c9f848e1fcc3f78c9f10b6216494487711a023a44687d3e7228d34063f987ef21c6091c3f787f322a21c3c6808d09852e47b48a34d01838e0cbc6808ee50b2e451c8ad853f257a53148aa824d209934063128681228e14fc0aa85b0993f0194647cc8f1fb12d3e1638b4e991f451c9f38e91191b00cc0a18094848f1fcc3f7824721c5308e2fa8620848f1fbc3f98247228d2d3e18a9586848f1fbc3f9913322a21fac8af8c231c3a4f0448288630072091c08e870f169e1ccc14b82bb214a018c04c4b4f8fde1fcc89991510fd6457c6118e1d2782240493982472c1e14e439891410c42387403293c1120a218c47d87710bea3dfc20290a50e162d3c8268e1d0072025409d8c8d07060df42e4849b2775323670e83151d22050c7ec4b4f80720a6c5a78277012e0bcc197813b06f9308e3f787f3023a1c3c87191470e5f1514a0e424b8e164bba123c7f30fde44cc8a8870f0a3a5c0208ec7f30fde1b9c08e8c23191e091c8a0851f2265091e6478d0118463234123811d2dfa1cbc37386e90d9a1fac38787ef2df2343c0ae838107060cbc179824b0a3e327a125d16b230e0e941258899113e1dc492f81c7083634248564d0fa2e6147c8c74d0987b25852680cc8f1846091c08e86e70dd21fcc3f587ef2df243cc28f9141193f327c8ce46a78f361a9c9b64c8f8e1e32343968602984732346118c8f0fde465a647c7ef0fe645443f787eb191a44646808c8f237534060ae91a6991f1fbc374872f2dfa091c646870f0dce45fc64788990ee2446483c804507020cbc04581c707b258548644c8f8fde1fac3f986e90dce091c8bf8c8f20f2011487183192229323e64682470dc61ba4647815d02ae00148d0824d1d2d323e3f786e90dce1cbcb7e824722fe0e0c17994d920f1323637387ef191a45fc3f78c8d1c961fbc3f9872d023a32348a882470e5e1ba43f580390a4641e48dd808b07b25c0a646c247023a1cbc37386e90e5a1b343f987eb0fde32346478e571bce387464fc0450b960e94b7d8318991f1fbc3f587f30d9a1cb437486e70e5e04741238e2b191b149c2969057230e44cc01b83a5049e022c44c889f07b21dc44c587970d4e45ac42493fd215a4db47c04c6da5da093a381c70312c131ae2848e2e98cb3e3c7d0829b1b91315e89b91290a5a3842611c72d284125d6022825091ff05742d8474d80f24a02354d0df0b96434a123c11d2dfa1cbc37386e30dd21cb43f987eb0fde22dca7d935d07e64f64407865d048e1aa43a688ff12ea1064b874975984a344407484e50e963a4c8b893d721d923fe30e9185234e446483c969305f64f5c2d9815d1b511d363a68c231a1e03a43a58ea323564f5c890474d8832091482646a98d52300c65a8c8f046210647ec46a98d5232c4646861d08324542354c4e50d521064649861d22fd1aa627285ab2255091e1238c891946329c650861d09ca45ec89683a520a5091e1238d011a7609143a5907c848f091c3a58cff048a4e42123c24709ca33fc69f82450c3a41c2123d17720aa1874709411dadfa1cbc37186e90e5a1fac3f7824718ca22dca7d935d07e620449ec8c3519fa34d464f8d3303120914074874b1e0e047473c42478e5e1b9c371872d0fd61fbc123935d07e64f646368c572e1a31aa123c7ef0fd61fcc39686e30dce342420c97090fde1fac3f9872d0dd21b8c3738d09083241343f787eb0e5a1b8c3738d090832091c12296fd0e5e1b9c37186e90d9a1fcc3f587ef22be44cc8aa90e3288223fc480897513161e54354874d0ac63a44b7f83f327ad5c3e122903fa09240fc2e590449a1353ec9ae83f327b2342c6458d092e1b1d2c8c2570b882e2e22ae1d1cb0462570ab84d60f22a15c1e439895509755c1630b950a905f196c4175703a32e21249fe8f8707be4322b07d60f22bd5c0628f852d1c3a180c8a04e279c4e0e947074ddd9bba147c6ef56498c8e19042f151c3ac92031423f837ca30b46148e152d78cc2178a277d2d709dd5bfe00291af074a451ab49d079054a45428dbc01f2d2546168db85cb23095bf63f586e30fde5bdab7dd2ed0d415be6830851f20ad5bde241881098f3127463c56f5802a004c0578e98ade7129c33f9263044e0734ada53f590724fd2b67c7b12d9d5bc64be895895fb194458286510c9a2bfc4d589af15fa10d6416935d086a5412b77c4130965200e41c8802904b12a441247418e9e1d023dcc7550f72205ab76c4790419597e03e948eac9b1234b2f5645891e5932b02c6572c8953be15494eea93300dca4c43f3891a0fcaaa8c42f2aa1577621d9604a9230664aee46598cb25482a3ec04128f9470623f94908673231c19c459380e2164a7a4c4971e91454eb3b9152925712148e0406b80d624aa1fbc07b07ed1f3626987ccadd7121cae295e507a950e623a9438ac331b94b0c56e9892a124c66856e7971a18745c456e588f6083a9f2c1dd27c95b8e4399190adc35b7c54f86171539471621f91c4adbf186c30e8ab8a87350e410752fd832e4bf2b6ecdfd210e0a7c86956dba1ce380429190f4adb3255434556d79a6a185c69b56d5803a) (q (ReplayFast.packedGroup 6 0x136c7138dfc9c5319ec7bf4e2789b6388c26e86bb0a3a387c2928e25298a37743598733057637b41688e0f052e1d3407787f51c52389c1f08e909c7714ac7184e219c76388426d84dd1f0d38ee26d84dd1c763e1e348874c9c7738ec26e84db22da148c8c44693906a4702348c4df09c21a4434986489dcb47a418c4943928e250a710cee509ba136c7108f838a3e38b2772c52d1dc93e062e388e49eff137427094bc9eef137426d8731017215322b2c9190ac93d3e4aa8f438ce21a2279ec9c3076629c2783c679240919de33b92049dcb137426d852722c13b7e02395889d9b445c2fc8f768a070fd42814ea38e6e1cec1af4e9f8d5a5282636c6df008a31b44b44e9780ee4b62049c13d01253a568b6815d21d13a4e032803725c539e60f796209ac31b646b04e4f9c9e3fd272bce571eaa17dc7f84e578bea17cc7ae4e4f9fee14947f34e4b8cee16c240fc81f0ed1390602294409c734fdc2e2948c9c5701c470ec781275e4bec3cd4e1380ea533a6fcc32f2641379e29d815d2b7d358601f8d60919f17cc467948c9baf172c9a4400b8be6002ca464dc187b217bca734dbf80ca50ba6d7c055270121a60ae80c2831f0a7c97940f382860814079818f10fe21a26d6c4cf271a2baa46cc78111b1265e02a89969b531b3c4d045e180b217826b1c775001935862b192d2914714bc4514d338fb61832680c07700960acc05f4c9fa7f655e2517c6d30a424c524b4c5cb0dba1e6a4a1c5f30e0e1f2a46cc3a72525235e261837a913b370c15482a31f15226611693ec910f122432e937a90cf127c922486580721b64a2044ef8dc213ba353c0410dbe0942341c29927251886310879b131224f2303c07500924efa077c7ef1c26181c07782d30582425a077c7ef01de181c70986830d4e0aec864852d1bf11d364a18a2f1c711a9e70987ef01de181c3418c9f1c191a0e85682bb21e5181e3f787eb011a384c07782970a3a1c3c303918721e60b4ca6289431c56415c8b580371092022c1ef8f808c0f1fbc3f5808d1c2603bc303851d0a5a147c34188491c720b4c68446838fde1fac0468e1301de181c29686a70d060b341638e0c8d4f1fbc3f5808d1c2603bc303851f0a5a46748d7874d1cad1a0e3f787eb011a384c07786070a3e0a5c2e5868310ca3e0c1d2841a8d071fbc3f5808d1c2603bc30385cb0a5a0a5c34183a5083637041698f7a8d071fbc28e870f0c06379a303c2970a3a1c3c8bf91bb083e250c7259197007221247c383df193e022ca629078883f0b4c88c40ef9c261fbc077841f217a0b041a68da8883f03bc70987ef083e36a4169910c883f1fbc3f580ef235e107c28e88491f0a384c14b808d023a1c3c002823b27ee04ac2e2841b074e3d0c9a884db0fa2181c34186ca88370f7c20d88d70d4e1dc44b4441f811a1fbc077851d10923e141ef8e13052e04741d286df083e4f342e2841b0d4f236446b89890ee21a9a341c55b2209107e018808a81df1474077841f01de147438794de883f03c408e87eb0e1e4f3428085730ad6441468040f18c0e3b32077d3e71c261fbc07882d31d0e03c470982d30fde39e484b80f11c260b3416987ef01de00f481e40ef823a1474078804d279a47442b093e72936384c16682d30fde1fac04682970d0644940e583a50632022c44e889f07be219c92f841f22423dec17d80751f8e221c09d815301de032476f4887817a4714a1d8b0f045a2fea341ce13059a0b4c289c7ef207903c607887ef27ce1a0c7098e790a261fbc3f58e1d1c2602340198063052e226429388870126050c7f9489980660a5c443809302864022443c033052e216c94483191a660b1c72046839d3e149c74a4513a192149c85c4331827616b2078c7ef0fd6387408e808d1c2639e49f382970a3a1c3c7258dad1bf238e470694c51a660e9436f803d1d22093c1ed83dd07be226444e889f1b821dc4433887f24be262c0e3841f01e2221c28085c500ae36fc0c782051bad03c601e8d631ac215842ba8e4f05f6144c064833101de03c411684750d05144e2b58daf1d2636fc02b851327993a4e2e786a09d234b1449b4e7985820aec7068e41a1fe149c88c4e1da376395c293919c9c27147408e870f0e6536a672091a70a4e463a699cde720f2149c8304d0f87460e947a74d09a23243fc28f90f2993f14b488c4a2fa2d614b48cb49439286392c291917e9287147c2938e2a90cb5be483c43fd945e28c42098a2c848f0a6484b408d823a1c3c432851d0e66219428e82470fe61fac3f7915f22a2047414b808d00ae0164029804d1e7a413470e947d0a4e22848a0935b10920ff49178f7e811b0a5c28e870f12863874293914722820234a6989d31d220ff48aa8ee50066017c049885b251209346994865848e1fcc3f7811d0e1e219470e89430a861cca647c0730179250e16990e290cb091c3f787f30e1e327c74888651a121072432c7ef0fe645444a18f7f10ca45042fa82470fd6457c08e885f24e6323c3104c9f8fde1fcc687824690cb1fbc3f9824710ca343c1fec08907fa274c8a348658fde1fcc12387eb0112250c7bf8535193e4f0c2b08061023a1c3c8a3808d29a6274c74891551dca00cc064809510b6219407782fb1a674134a6290e29a0347849a84c9fa2be015c02c83d303f23cf482683a91775250e12387f30fde) (ReplayFast.packedGroup 6 0x29c423c820303fe277c36086bb0d66062a6c1c8390d661aec36093390906389452e8e2114e211e410181ff13be062e016801b01b21db44e1876306ee0dd451f826b149e09141728d831e123d240da818b1501389641c8e251c4229c410189df0d6600b400d8da5018a293c1368445088606d483d8a3e9c4b0dbc06c89c29c4312743cc4a938eba22da4f6c4db09c22a4a4efc9df13d937f6247821c9bbb12aca324d09816607ca636c669283d315e3d8848907a112961c684a52a192a2622281fc93bf022c5508183134e53e455e9427143e0624538843f139e277c79e4a098cfa55d24efc08b15424ef40fe80b51385273e05a81fc92e719ac90248ff90e63d3a3a6c49d276d1b1621e825307a51a46b168c648cef106422544df82661db221bc4df152210dc4168a9a886f192c16a8a95086e199c544866f0d0a254c3318a8d0b6a19ac50481ff1b424cba26fce29153510de16a8a950cc62a3431e84dd09c2185c4ef95751521107e166826a86a70d9c91b42d58cba3c1a160c49d27f1063e0928edc82b310dc978408b86a619dc045841f09b614740c786c521cd022e28e808b18da137a045c3530d22149433b84df031e147435d86b309b605740ac82d521d61fd43f790ef1d0243c43998297059a0b048159087007a022a16ac18f02ba0d4c34885250cee136c16a815d09b6434a16ac2d521d51a4633b8691031e1d3426e84db02ba43923a6c51d09be31b4348c4db0cee137428e818f06a6107c36290e48cef19dc1a9852b0a3e137c0c7851d09ba1b148c5869111fd1b1635d86b3283919de33b84df06a6147c28e84dd18da43d233bc4df06a6147c295818f0a3a1aec35984dd0cee43d40ac90f91d0600fc39987f5052e0b3416087ef21f640b4844808b21f919de1a9852b0a3e137486a90f905ab063c16a874c89bf19dc1a9874d09b6137a33bc353031e137426d8d0905a6137e26f851f0a4a460226fc4dd09b645ac295919889a319e432f8696883f137426d91610a4a45ba1a9c4db031e315c362835309a20b4c880435389be315c0c7841f06a5137e62b818f06a60b5416082cd05a61b1414b84db0fea1fbc87490d92062423488a9117008a01c4772809c86a70d4c26d86c5031e147433b85211dce25cc36086bb09b6137c3b4859722f119de1a986c51dd219dc2cb91b08cef136c362818f0a3a1b0435d876912e6137e2d685b10cb619da1a9c353031e054c28e8c6d23650d4e011818f02a600a409c86c50a42063c0a984db0a3a137c8bc835506a5137e26f84db0d8a14843ba9176903f129ca3244df831e147426f81590afa37722bcc63d0431137e4e785790a3a137c27086491c42389426f89cf0af213846fe86490d821aec40f91b10cfe1da240fc9cf031e05740a98c570166389426f857909c2192436282c105aa1b0435d802d004643648469113257a207c3b48c5f222e19ec0f483e11d9a29f2712c6c5031e38940a9815d0b2e3b62712c4df139e15e427086490a3a388633c85b09bfb1b140c7851d09b61c8c290897309b616c4348917e939f273c28e8ddc939f1b1462b818f09b638844e78fdf1f2a14841669000939f388436086b30eba46a44e78dfd20f1273e62b818f01661b14016801b09b60b3412981b5139e148474a49cf9d3a3d1410289ce9c431b04359875d031e05742468243064611a40c781530a3a047c2d54dfd8a3a1a442d54ddd8b661a4486546c589ba37748c443538d921b0435d86b3005a008c00d86c5005216c42d681390ed2196c1a995fe81170f840454ddd89ba063c28e90f702ba465c636c6910b6131ae2cb8ed498af006c011851d031e02fc26e84db0e9a25cc87b815d231125ce268815d221e1484874474d8a3a1aec35987328c33165c76744d1a2da14848cf418f8a3a1aec35984dd09b61344563873309b613742688ac7031e31ac30c84d109ba136c89b85232259063e14b861909b613742688ac70a3a1aec3a6852312e645f462b82bb298a42a4829818f006e229c94483191c4e45ea62bc61909a21d3429184db21d125ce26884db09ba03bc563474d89b613742688ac701de136c26e84d1158e18643a68e2723251d3626e8619232a134426d916300721aec563851d052e43dc15d94c52162416c772818e8c33136c26e84d1158e388428e86bb0d66149c296873318da315c3a680ef0fea45a48b389731bba269c30c4ddd9c522b4a4b9c781052e14b429384dd09b6186c30e8973214e0ad482780370dbe0c641d2879c98db136c26e84d1158e31ae3fd874c958f45d429385310a5a45924f2c51f0a4a38924d3c7af158d13be02284ee89a3137426d84d1134e5aec7138e42934f13446fe84db09ba147c2958e271c61134671084d10bde269c5638618934f137463584d189a22b2c26d84dd105a1d32268c6bb13ca13747238e2f1bfa1b042708c6d1c92183433d87691c8a1e0438386dd09a2269c3b0934098db279426d84dd2d7603bc7214ac789b61384ab549e59c42136c27089e52ad618624f2c4dd1bfa147c2958e311c6a136c27089e50bc618f4077860c93cb1acc35d851d09ba37f428f852b1c621ccc2e589e5088e4f947088a7b18da2b1c5464c6d852e137428f852b1c62136c20980ef1c6e1e041f08c6d1bde0ad46ee4ac79bfa172ca9289e48c335b7c56386191579389e3fa874c9bfb))) (q (ReplayFast.packedGroup 6 0x4f3a7c5d58128a53e1e32e8679091e08642ac947f023e089c065801a9eff123466383f3102a1d4436541bf8e2a205439b81be9eef1f6499e4e418dc217347204f4f80fe49c27a3c64d0d113d1625592088d33196c2d486989e7b120ca5d41d9839e0764270455f8e320d2c281828e846b014cabb85050de2205a067c739019e157a00dc01b046910d600d84349e13006cb794c79803631e2783c01b2de93ba600d96b69dcf006cb184ee580365baa76ec01b2cc53b6600d95e49d33006c74c4ed5803653da767c01b2a593b3600d95b29d8b006cae24eaf803659ca196c01b06593a7600d93069d2b006cac94e83803655724a7c01b129d3a0600d953a9ce3006cada4e438036545a71ac01b25ed38c600d95b89bcf006ca8d4dcb8036454a6c8c01b203d35d600d92e89ae7006ca9e4ae3803654c2565c01b28f52b0e00d9252956f006ca394aab803649522edc01b0bb503de00d80f687ef006c1fb482380364bd23d3c01b0f4d06fe00d81be8d97006c365402f803600ba381c4d50e051e1e3808063054a00dc04c86d512cd15be33d87d7104504fe09f8ab7025615ac7f3413f955604ac2ae856b0c8a01649fb80b10dea2b2c6d781ab033e4a9409f8e4f15862e2209fc12b0ad615bc09f807f0f0e0584ae68ad695974fdc095864701621edca114aab8256191c9fb866100b202c4555864500ea01cc1124ac39b963fac15582a31f6e3f247d2938f00fa02041124ab7803604ac2ad80b10dea08ec38886cb2c824d42555d28f01812a9e0a995e0921701e4485487b80aa21ea54dc2af027d2a561628de6883f012c20f4a8595c62f423b9c17503d601243b94a7591ee29c6209967c94c3006c3e083e10812298c5304a6d8fea0f3a530c72b282d294e032852720dd28de37e83fe944b52cc47749f58ec633ca4e4c76319c9269e1d28a668d77012403a81eb01791ace0bc920908c208622c8c46b08ca0f32180c2450601138600d80f926c1137600d81011d89136e5c68b910c2e2e3a16ad69f17b1022e00d86ef25d1008e23892e68037269c51b82d50036008c270808b09ba136c7f48a251595136e51b82d50036008c2708acb05aa006c0118ac3146e008c2708a6d01161aec32686170b6a400c6ba8d730b224c0a045c2d5003628dc01184e11596008c4fa86b3144a27d43598a37139250ac55580230ce21a144af88f712b225f44a98ac3156e136c5538a5314c204cca35808a89b716d426e84db09ca14246c88a7094a728dc26e84db016a1534391868e8117022c51b8023150a124c4fa89c90d76284c09984a70c7a2c1c8fd8a5314ea11ccb774a258c2e2b0a4e4c08b046627d454a89c893eb022c16a801b0462008c512408b946e27d416a801b01162a6a717c2e715dd38a614a8e27a6fe509a712c13328d5364e49689168d671acc51b4d8388ea19449164d678266129c583c2e706d20d7a577c4a715dd2af633e8a1295730a946b34aad86ea478a550c839238127d616a801b004653e44fa4a9f9072070a54ec49b06ce4892549cfb120260cdc7644a91820e0c8a546c83124e92a1e4188fa294fb20e4a7d43f187e211b253dd50712a928d67578a350532423a536c66f159529a624193048e9b11f43a64a3785aa006c01189f4946b421414e90da915304ccb28442b885622a2509c133160d282e41892469373125425b488587124b7c13a46c988f64c42360c74b11091aee36086bb0d921da24d7c8391dd51b2616a8023003500b605a85aa804712ac33f808b005a008c113882d08a510de0999262818b10c4a19408b8d821aec931808b02661db4667408b8956284c04580c51eee26e4119822f150e2a4c50540c5905a496c50986c9018a10dc11982312c8a26ba062c445018a5abc8e14a139426127ca064a19a8be20a2509ca95134e284c416808b1c52286455c8a9d151a19bc7bb868b146a257c47b95092a9e29ea50cca95134e284c416808b1c52136c50c8a9f2dc22a1c505866f0d1645fc4aa88731052472c5568a6894332a544168e291eee2af450c8a91146e2a84536887311de5424aa78a7c94db136c41491cb14da173c2e687b1230d2b4e0c48f46957b185c5504aad8ba21ec48dd4aa1905a402254ac82d0d925912509c6510c9a284a549c83527552a0641681c294e3137426d855509ca364c4724a5d92a61a12527c5090b3128fe90c84b4943f57dc4aa4a0981d239c24f6c63d0bd5062e255836080531944117899e8037006c54a818b0052287a4efc7b1107251324e1c4a303aa21b24b9c7b72a8124c6a2791a915251ace0d289ec8037006c4b9867f15a5138626e84e11411006e256801b277a270c56986c10d7620b426fd26309be49d2148c8291262175a014c02910622b4a014c0d9116e270c36086b3247a46a43ae401b8522287c247866b13be1b04359802d0046006c26d8029134e2af48d49229149e0424556875d0e9622dc40b8fe11f7e1fd4272815702b6154455049df938603644168ad285232b4c14889df105a3bda148c18b152a11d410189df05221ec42448a3f03562af432a820d10e623bc569933f2b4d28fe1018291005a006c0db86631ba22b4a148c02d0036136c27081bd0f5e55aa0c5c20313be1aec0168023003638847128a5d1b06062c2228443085a06d451f829120c62a020c5cd83098612fc7128a5d1c42) (q (ReplayFast.packedGroup 6 0x40f489290f3002244622f6c019004e045450089a713665824522457b847a08ec3fa87eb212e40f4871912721e60f8437080450af50b6e13a844713aa316c398869b05b61fbc0778fc71fe608cc4db42db8d3609d422389d518b657e411e82db03d6103473189b314fe08cc6e342dba84e1a6c13a844713aa316c3988297047a090411d86c705b6060c3ce87ef0bda53fc4d389cb0826343c86f49cb93fe08c453749a7936608b4500479d94ce1ffa363c23d04821fd43f58fc7212e438c7f9912704660f84a7f89b285b709d42238c5b0e6208ec16d87ef011a03bc81e89a722490b6e13a844713aa316cafc823d05b607ac2068e63136628041168dc685b7316c361823d0d8e090411d8f231e223cac77d8f2907c229842518a6284eb0b6c34d87951f8e09d44d482db0d361e543ce8fc293531fd43fb8c5a8f3b0b6c34d8795005600640da8eef0cb6171411d8f8d052e0ea4b7d947c8f2b272c11889e88bdb3e347e18fc51f763bbc36f87810b9e0ea43ce947c84eb0b6c21e848904e90b6e00c8021004e0b6c21e87b11dcd0b6e7b08eeb1352171474885ed052e08f400c802104763f1c7e18f8d0fe21fec36f8fc505b63ef43c080bd0f2a14744c4949e9ec33bac3328e911ec126a677586651d221a6c4d48f618d861ad42478817289e1d72775c02b18b126a64d4823313d13a4601587af18b139b619b90369cd30cdc8454e5d847a08fc2538e5c9ccf038410449e18956484a32dc65b13c137f63358dfc9a1f0ea48144a67847602340778a671a1e40f21e4c3c913b1398e7318e671ed23dca733c3e720124212731d0e120123de2123c23d047640f412390e29b9337246ed4e61a072424c14d8e089cbb04cc1ac4e5b847640f272cc7ef0811372614f90189b8740a46fd829b2109275e24e90ee8cb7275c0c489ca8b53196c2d49300913b22746e18fab05363e5a6e3c23d047600247e38fb31f3e3e343fa87ef1f8652547e24da79e323c742e58f1498cb1af435a823d047628d481490850e660a6c05a8dfa941b111c4eac0b32bf117b611e8019004208ec2f68c5a93a310c43988800934727e40728a0c915f3d947b0905a910b105420c8a7690931ebc8f0469b906e12fe32e95208933484c25589f088fb19ecb2943c993ae104c4ed4275803200ac120823b079e0f343db81b6807b169434d4009827608f400c8021048208ec01383d9001200f414b827507921e4c24c84a3080e12fc1e78ee707a611f408a81eb1cb6397405e86df0a3a397c169837f1cd20cbc3808884897f09d425f84a3048208f420487d914e512fe09d8019004e08ec0048275079212fc08a84a3101912fe72d83a51cc112661e48275007a002409d823b047a0b5c16e8793052e006412080270e6212641bf832f0942545420488490fde12fca268114897f08f411d8e5b1cba39847338da71346398a24cc23d0032090411d802707b2126420484070fde21247758481022a396c72e8e611cc60e9474843c9894612fc13a803d001204ec11e8019047e090401383d90812101c406811508da398411d8e5b052e00643f5961d1cd212f472c83c903d64cd225ec3a3097a22ba406c241047e123c23644bf9f8604ec00c8027001239b408a8c65091e43b49094275886200f613a803d097e07544e844bf847a0904a7e4275807a002409d8019004e09d408a84bf18ca0e0a25fd0eb1f6509d611e823b1cb6397414c8e60807b00f421989d0807b04ec21683d90706371a004d6a70012038406b92291441002625f8a270862128c00489d50276484c7d9848306fd002611d89d51f1e00f411e8fa1097e289c35e86b50d8e09041ec832f0942545471a84090012229c944824d259a3f4436f880d1fa9002649b827504e63f24380800910923f3c29e8dc8a1df120c9094fbf9f7e0bec7c649d5a1de128c11f824108da123c4ea50ef882208f412094fea1db12841bf44bfa1de12fa632c4990902484a25fd0f1052e04ec11e80190042090411d84bf21da319225fc4a3052e04ec90984bf070543c609d83d91f66371e11e8f9f04763e3411e92cf052e0064010829b1b8e4c9405f80bb09d24d8c7a98fbb0a3a07c47db8fb500da17d477786e10f9943be14b813b047a0064010824104761044b1690eda9fe02ea875c23d0476554c7cf49d5939603844ea50e5882620aa12ac0ad04aa0b5a86dc27d256135d607280e318110d7e1af8d7506b1432e0a394550d15387636b8e1c9f072b1cafa8f831c3f279470f50c986be59dc73850bd92e604ac8e242b38566585285cc38d084a0f42858c75b2aad1a6633c8698a15b1254446411f894e047a3a0c2ef0e81429630d868ca11f129c0998222a10f1d9c412507d89c6141c2a6507b8cea20dc34b436b89360dac8ed41bf837e209a83cc66f1e8d41c62e081e10c21418e012801f1dcd4186070966528d90c16247866b035e0c122ecc6170b6a1a1c2ec85d681170b9c045505785ce2c1c1b4808b86b2483c0458322a0ab1d0c7d6504d8bce52ac2f146eb8cd622dca268f7f0dd50a4632a81890521407e42084ed0a8d0c7e1fc956c861f0c3c18f846ca0130f8c1ef90949ed33de41f08f689fe703644df40a5815e02940174feb902618f441392131b2100fe01f94408be31b4c03182a30be2228a7f0c0cb009e006a7ecc2291f4b118410d4fa388fa) (ReplayFast.packedGroup 6 0x370614d806301320d5c42c800d261a0054a514d739f8a35a46ea829b006e01ec03f8f5d1fe2061c8034d6980e6054416993629ac7165c7fe81531d91343e94a90068ee71c2c0388773114e2424a1f8dc1049533e68338c5b8eea404a595d007052e1c8c28e8fe516563fc42a3815d05923ec4833901318b63f5c1538f9b29e6358a62dd06720261bfc62d80491dea182c47d92d12612165c7ae8ec906920c7a62dc9a5264a07c47ae93490b9a3bd2164c6ff052e0a741508f9b1fae012c1649325202a375c7ae4b2b8a763ff2559c2790bbf1bfc51783ff12d63bd49688a1b26123d7213cc6d3059e0b1415c8fd71f363ec413c92950bbe3d7477a877312d92a4603d807f1cad1ece3e983950815047608e87b2950f123cb604a7f844a088c31e8fa4859714b41654017802e004c0f44a61a72e0eda524c04b26f129160c18210947f12842318393072a03dc82b428789420b9c1ac8287091a28fc95680f6947f123425082e72572415a413d707105119ee33d87d7105a12a44134a3b816a07ea13cc06d04f128e633f8f4493cb149c4f248498cc6212250dc0491c25281633e9070940320347c349fb802e418a252c4270949265e15e8e9692eb07b44cb47b98cce1ee244cc6e112e920ce23a88988d4f0ea435346e988d238c22b8c8331eed033e2b880ce883f1ba420f47538ea655624f4c53b16550e7e23b839e93ab58e4ad7433991ea0ce24e5c4a11ae509e6150827889ff579c27f49c5890e3ba23f1c4670fc50b6623882d8937f19fcb0b49b78dc658624d9c48d2c1926a6241849f037f20c40df8a869263123c05b875b022628e48df9534925720b472648b18f5e123c0d28fad10ef54fc2f488b11bf90d8624f883506c11dae24a86270c52167c9e28927089a552a361ca3f0d11196e246875b201d0ff611f8241005231ca1f2ca3113ee08c451d43c984e23c82199c48b152100a64eb802709320ccc1e48a3100521a6c32d402993ae12641e48a310052118401386c30d6a19ac8d4944f0eba26a440b43c9879220b401443c989320ccc4eb83e5040608c426f83c907f90f9624c83e51481196e506865887fb275c01380ef13aa1a6c8d4865887cb009c07791a914410f2634d84470cb10cce0148499092211844eb80270d861af42558e5d09461dac1fe81ff0cb60f2423a84b511de297c7e08d6b047a3e7c25184ab09220cccb1a8877043e3d4c1f28a828cb7275c54b43fd93ae2a5c01389d70792288401386c30d6a19ac8d4944f0eba4c8c7d943c98792196c3d883fc8cb7090411d841107920f3c1fe43c9882208fc12080ef13aa24ac1e4402988c200a424c89d7004e1a6c32d8a0d146227dc51d82311f8d196e726869b0052275c00c802b048208ec32c81b71dee532432d449988c2275c24c80290d3624c432c8fc692631af414b86b50f2a1ccc013823d047602d4b274795847a396c84b829d2239126623080270d861ad424c87950cd646a4a27875d26451e5611d823d09321fec967882d0f2a275c11e823b1c0a2a5c0f78027126228844d5c231159d24c632e930102a641623cac49913ae1a6c11e823b0cb21fec96746598f2a276a24cc46113ae009c11e8241047628d43fa83cf0946221414b846118ca126226fc69b1475081636186bd09bd00a601386c30d6a24c2013c009138a00a44eb89e1091a12244168019004e045493189b5135600ac93a95ef1d0e3f1c10282311e5a26fc32c81bc8053002440684ab1389002601489d7001220342558a9680530024406869b005208cc2558ace8853104c1c3842880532924004880d13ae04ec25380291f8e565c1bf40298012203425589b7136500264eb869b047e090450d8a490052129c236846f091a122400489cb140a27fc50086710826124c510844b2466498c33f93a511da18a409081c12482167c16c875f2859272e34d89d7143608fc01484a7048211b4246800908de29243288a6113965c1c10749cb8ca22914249879d8ce248ca2f6c7b1016d00a609d89d70d36286c36186bd0042009c2f6802902721db4931879d016e1ebc3d88ab28f3b04ec00c802706fe04544e540298bda29244eb869b143627a44f09263091a0484014879c93d3275c34d8a1b13d229fc54b45ed8bda278451045ed93ae281434d8a1b13f6125409d846f091a122425b837f001227e44ff88ef1ad235ac73f85ec9567275c5248ab313d327a454b4ab3952e29cc55f84750312570a524c13b0d363fcc4168ace9437286c09d823328a1291e33396ce8f3b1e744fc8a49148e21bcaf94a7f956655ec5104a6f88ea570a533c65128b12986502945d148d291650080e11489290e43989552a45268e23c93ec910b2214532841714c51e763ce89a293d3125452f49cb847a397cb1a8a43144126de406849d152e26dc315862d0c9a193c40684a3027612542568a8313962afc5598a730f5e11c41c380b7096e289452849b7892a19c44db49cb894e08f400c802104761ec4a2296c9087a1fec1c080bb1c0a29024dbd23308e229cca2289f09367129c52f49a7886633e23cec0e101c62922148c5b505211b1e3b193c48af7108c86d42dba95e112a13ac23d048210cca7f40ef852e1ad411e80190042090411d802704ea111c4ea8c5b2bf21cc416d8399238a4f342bd8ee72d920f4c0f584070bda398c3f7808d01de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fda049c0371f3606ac806859720261c347e282c7027d021e03381ab201a401c01b8f9b280e3f5c04481c103f6024c7f8899d1f6221ec15a807d010e3f12049c0670356403401b8f9b280e02240e081fb1fae1b9c02b853525360d349e193df279a007c7d890150b8a0a7c20d839911b647540da4037835640340c38ff10a6a0d347d880371ae649fa01bc067035640340c38ff1069a3ec47e2829b0a6a4f7c80a8711006e3ff48f6809305a20e947eb4187835640340c3829705360b347d84187835640340c38fb11b8e3b247fe8d63055f0aec7e2418780ce06ac80690070a4e0abc01b86e700ae061c7ae8ffd27ce14fca51856b1cde4f3400691050db60bec749813d04423b22157c0670356403437380570a020ab629f8ffc849b1b7c01b9499074a0a9444d41ab859e3fc40d594ef1f3506ae12680c9200e06ac7d882cf1fe21bfc28e82ad0a2e02042e293491eb909367fe80c90a3a15dc2ba8e6f001a09347cd82a906ad09362b98577019213cc27881ab1f6202240338057055a0abc00f808103f647dc0db41ab81921474033870105460ac40d5885b10b24a2496884bd09e23ff429985770aea401c7f88e6f001a4c241268f5d12ea3e6a25ec1ab26b625c415180c90a3a019c97290150da20e220d5c0630546032428e81ab1f3600dc04c41ab856206ac03342b18546032428e8fd70f0e3f147cd84bd056239bc18a88db1ffa15dc0ad85171d42046a25ec70101921474033885926b61dc44b8928d23fe3d7480a817525ca51e48ea85e0856300cc28e9496855b0ab47e242af856236ba156c06700ae0ab415582a91fae4e3c7cd42ad859e3fc403394ef1f361bd415782ad29a239bc00680331b510b3e25e80c885873f8473742b7852e3a9c7e240c981921044391806727be2002064c0671fae03247cd81ab83560b0c7e240c99fae157c0648fb1056e3f12064cfd71112157c064806727be40543688fc5059e375401b8063121d22262af8fc5059e375429890068abf28cc7d8855f1baa29240648889200d2926a77843327fa3fc2519c55f1baa00dc064806727be40543688063200e14c4487d35f071122262988b888abf019c0f88fc5046f21a47fe40c980ce0a5c0648fd703563e6c154829d1baa265c7d841ab8dea36ba064c29700ce015c15582a7054237547cd8fb114921bd49fb81ab04d5029e0ae8ffc80d7157c54840679f8a029c8068ef5200e019c6ea853100d63fc40648fd7046e22247cd8059280a2a6c80a8fb10da20a8c8324889814e40347e2806b1fe203247eb8237200e019c6ea85311dea1b54154888920ca3ec2444c0a7201a019c6ea82a91f8a01ac7f880c91fae401c2989389056e07d45c484bd8a663ff211bc7010df63ec48098085056e3a9a064c06b1fe2029c806900700ce37542988fc51dea0aac0648f9b0f0e498425e8fb10df60f64809834b0a290326053900d200e019c6ea82ab00d63fc42988fc51dea2a6c7d887010b1e4d6c4b891ff271640540068809202d01ae77a900700ce3754053900d0a6200d47e286ff00d63f5c1558dbf24c221644d08f9b0ee21b3436886cf202a00344449415062e0abc7d881c7065e1d8c80987370ede1d74404887880d7029c80686ff1dea401c0338dd50a6200d47e294ef1f360164a0290150da2173c4d0934905463d747d88081271d019e803806b1f36019c7f880a7201a1bfc6e086d51f8a3bd406482371fae28cc48789710e4e0a747d8906720261dd47fe949b001928ce053900d0dfe01349848f5d26ae242e2a08ffc846f0a9c93040c9852e0b3c9308fd680cf401c0358f9b1b823f14053900d1dea019c14b82b9059e3ec49488fd680cf401c0358f9b1dea029c8068fc5009a370429b80671fae0a9c93086f91215019e03c80bf02ae39bc0a88ec90192030436a8041046e4d5c7ae816d00ce28cc14e8e13a6ea3ec2519ca330866210c9fe896d07123ec26e0c0a7201a14947f88ffd293627a462d800c80d7401c7e280a7201a01ac29289779fe22a547fe406ba00e3f140358ff1152a14dc4bb406b80d63ff24bbcfc529e6013437a82c504d60ab49fb812b0cc2162c3db96d080d7029c80686ff0dea3f1416282ad1cde013477a854102ba2a9c68080bf1d923ec403a823900d63d72068c139043e0342124d3751fe1029e7e280a71d921b9c1248dd529d6150c4bb8dc08d3f3b24a758ff10dce150c4bb8a908493029c77a80351c260a5c16882c705763f5c7cd83a31ffa024e7d88ec900be4f9c737809310b6216494487710492093c12682f30d3e003413b94a91525384e76486e71ffa14fca0c80dd1b83404c2cb8ff09ac71b9c29f94191523165c80942cd8e2604fe8f68ffc810f004c04490071d922d3c737813d027e021c3098e570e262ba48f68160827f2d3ca5285070e2214d49e191ed27ee04fc95b40a79dea029c009807300fe01f46ea8ff11f6200d46b98f9b1f8a0b1c9a78e77200e2a442938d6325ba092a053d0071b823e6c94d8ff127c63ec402c8ef5059a375401a85271f8a0b1c9a78e771ac6217c9398ffd02aa14fc2d893f70d02029a6b1c063292e02547eb813b270d0b3602c82cd0a865784a758ff10a861b9c6b194192025370677a8dc11f62371e28d8fc49b8337047f889d31ff937067e28d691baa01047fe815527ce39bc6e08527200d) (q (ReplayFast.packedGroup 6 0x384a022c0490c0e00bc0bc86108037006c7cd8fc512ee00dc7f2801b1f36004480680451f8a53cc00680871cde358447d92d1052e012c1508fd726ae3d743809309200d021e00d8f9b002240340228fc5052e00dc7f2808702ae3fc41649006808b006c7cd8045001a024ea798fc4810f56fc0ab8fc4808b006c7cd804b006e3f947e28ffd058a2a540ae8869154e3fc458480bf1d92011491f8d611cde0c54b4696d526aa0992022c8a7024a071a00dc011201a0a7400d896d010d006e00d8ff1006e3f940228011201a0a7491f928929aa256c2b082f3012625ac3b8809b001a3a7c7fe826f13d223f476480690295026e008900d053a00dc7f280452512256c91f874b29a9024e008900d010f00dc7f286d30711019e35f875c803700448068fc5053a00dc7f2801b04f2401a01fc5ad1ff9006e7e280371fca0114008900d053a02246bc8d7b1ffa0574584801b049600fc45381c7065e0df407694da807f19cc02286d3247e4a24a6a94e912b6155432985b509d621d431d401b808a0a744848911251205c44ad92af038d004600d8dd5010e3f140338ef5002207c406882368023019c77a803f1f36026c00d8dd500223ec401b8fe51fae0a6480380930a7a3fc434187731eb9024e01f8f9b00223ec47eb829900ce3bd404d8087003637543038c611eb9019e0088fb1007e3e6c04d80371fca019c7eb82991a1d00fe803801b1baa021c0c68ff102d608ec04d80111f6200dc7f280931dea501c8df80c9202a17bc30986dd0b96092c03a81751436242407b923f007d024e0c380d30e1a404c00d8dd5010e06347f8809b006e3f942e680111f621c2c9a48f5d012601d40c1816b083e121402583d11db203442cb80bf025a3b22049c01b1baa021c025809326ad034e00d8dd50126092201fc03f1cdd034600d80931ba903260088fb100363754043818d1fe21c2c0b5841f090a026c01b8fe5237e40542e593491eba539c00392148137006c6ea80371fca1474803851f28423fc2043c01b010e375200dc0c900223ec401b8fe50072026c00d88ad26b6525a04dc09b1f3600dc7f2851d0a463fc43888248803700447d880371fca00e400d80d11209006e00d8ff101a63d7404192811ff9034e04d8f9b00223ec414f8063006e3f941ef936d04e61c141979013257a00346b08e6f169e3f1200dc0111f6200dc7f2803900362444068c863292d031e03d80d0803700447d8829f126e0f6c0e3832f12ca026c7cd824b0036003495e87632025006e03180371fca00e411c86d910ca4b4c00d885b292d006e2aa86731eba08ec01b8fe509a635e46bd85b509ce194c49f88510bfe201c77a817300aa210c063812700363b2204dc0111f620a7c03180371fca00e46bc8d7b0dc2034c09f885b10b248fc944877125a24e64a7494d9049e0c64329839b07423ff404d89d31fe2071c49b824b05ca0f742da86730aaa218204dd0150dca0bcc01b8fe527321584a7492d10ee200447d88fc50dc208e42698d791af63b240a5809b001a358417b87471cde056cb4692811fe21c2c0e3824b12c20cd42da88e90f0905ce2db81732a05052e7d890131526257209fc0111f6200dc7f280d30072525a076c8a1251620fc9cc40d3806e03b47f24043827616c2008c2af006e3f940088ef501a637540218f9b1f8a146c764805f027e3f5c0768ab8827f010c7cd80d31baa004477a8841027e1fe47ae8901200e40540b6887f1455010e7e2804301a6375428d8b4f1d9204f473740439ffa034c6ea80371fca004477a80430e263f1428d8ec900be052c42d885f247e4a24939813f1fae06ac7cd94c50a3a14e48038ff10b9a308c2cb8f5d2c36404a0d5c2a526e1052e01b8fe5012a03b6296900681a7004477a871326a658547cd80d31cde3ff401b8fe50a8a3d8c006856305f63f142a280371fca21a439784330dca3f5c80a83a30ba213ba069c0371fca4d4c7cd86e100ee523c389961509420f640088ef5008e034c28d81c506a2052c6e584e920d602ec7f8851d039e401c7ae806f01d9034e764807701a64ffc7f840ed9cae1f32069cfc50b2e419c809401180223ff2064c0671fad00460088713006e3f940768dd5019214e48038ff11cae019442095cb1fae034c16581aa8193401c0768dd5006e3f9400885ef0a323fc429187131ec6003411e8e5710820204ae58fd710f603240698f9b1d920d5c16140ed802217bc2a280ed200e181c72b413f806e3f943fc900727824052008c01100cf1fec80b40119b8e3b2400880671baa3f5c38980c927420a3c7f8813f054a3e6c124d4c51f8904fe01b8fe50a4631bc4d38b8881930324124401180ce37547eb851d027e3fc404293a1200e21ec0698f9b006e3f9400881aba02a061e3fa9016827f1c4c09f965f291e518c147413f9b8e032476440d3854a3e6c7e28055269e39dc1a383b523f903262cb901306963f12033c0670126181a033c077291e1c4cb0a84a126d2102c03380938a8a3ff2033c049047a01dc3899615072600bca4793531f36401c01b8fe520d604bc51f82490a0e147c3098c6f1a1a0914655403780ce403401b8dd51f8a35a434f408785a63f12033c0371baa242c0644037835640340438f5d006e3fc4041929a806f019c0d5900d006e3e6c02b80871eba08ec0498ec90036034c1109105055a) (ReplayFast.packedGroup 6 0x2456540ef80122b0a068c009156d01060048aaa805f002407b402b80120fda014c0090f4d009e00486ca804300240174019861e09a2004c00900561fec00c40098d36052c07789d7001208f411d92cf0052196200cc027001208f41208021081200644eb81268043002400c849d0946049a00cc14b047a03bc11d8a3500561fd40138009052e006401080d121b240a484290e10182150c29e86a90a3a434c0d594e900e24e5c9d74027829608f4077823b146a1fbc0154009838e009c2448008804f009c0a580ef00820a5c6324009838e118400484ad029608f4077823b008228d401582410319071e013802b0012052c11e80ef0476010451a8297048231943fa8419082e0f3c13a8a628013275c0e38009029608f4077823b008228d401582970d7a1ad453287f5297203bc0a5823d0476034473083a51b91071e0e3814b047a03bc11d8041146a00ac1208a6c838f1224230814b13ae002411e80ef0476010451a802b052e1ad411f82410fde10244428a7701a202d4a0c835b210a09c452a418d9cb22212004c9d7001226d2020c43f13ae00ac3fd804114ca00ac3fb818d01de052c11e823b1c0a071c0f781cf07521fc421990191ebe40ec1f38a76839f03bc0a5823d047640e4849829d2235063601580ef029608f411d81f10319010601580ef029608f411d8041031b1fec7024179842a085c230863d044d01060f8942702960ff40f7802b01de0a5c35e823d004208ec34d87fb105a1fc49678499004e519405a926f135628540bc88ae805703bc0a5823d047600ac0e7964e805703bc0a5801900561e5412380410ff20634a2681b4839f091c0f88040838f03bc0a5823d04763bec788829d1e4d049e077812713b506ae077814b047a08ec8169089053243520c6c3c3073210440778297029608f4010823b207a425c3ca964f011a449436f92d90a8614f489391190a3a43cc87f85cb1c5505b63fc9038808303bc14b814b047a006411d8f2d207a1e54123964f00821fe43f99125224e44641d485cf0dbe1e043cd898f131a220c945818d26ae3dec0b68a2a831b14742a1937721e5061e3eb95608053052c01440ef93ae06340c3814b07fa03ba0c6c9db030e052c5068026830f061c00489b0830f052c0c389f7005300a4406418793ae28c40a58e5d145212540c6818703fe0ff451382e52b1e35ac47688ef11be21cc0d5865109bd06ae11d818702960ff47c68fc7144e0904107820d1f7e060c1ce880b10120f54516418d829608fc11d847308ea289c19989f6830f1a6c4eb83e51482123c4f04173890e513a0a5c9d702e6052a0bcc9f713fe09144fc4173804e20b4102414bac96009c54b814b13e205cc52081870d362b3c1188a2102f246a41bd4187804e08f411d889d02ba562a0b9c0b302e5052eb258027029605e452f414b865e1d8c0c386b50d7a1ccc013964b14822a5c1bd818d029602d44f8414b847a08ec0a587fb208e385c14d909e831b08fc20b8419150629cc2429214830f2a5c24a8723004e0dcc3988a5115461a3c4c08983124a23dcac7869b159e19c41188fed13e2288422d8abe82f308f411f81332a8905ce223961c829708f411d90cf21020a6c729413f8306179a093c41713b103b648a897b0ef1034e2538c7281a308f411d8dc28193095caa440a7a7fa54da04dc83909063a7204bc667102d024e12e8ed8807f04dc09a802f1d5e5a8201bc6d12b09004629a93de801b004480680371fca00342959006801b00fc00680370022153400d400d9f8a0044806800d0df21c0437d8fb120260d2c042851528e24932006c0371fca0034008900d0da64d94006803f1baa024c764807f012e026c20e8e6e81373f1401f8dd50022403492592db1bf23ec204bc0371fca003400892232019024e008900d001a00dc7f286d312ce00fc6ea800d0022403401b8fe500be228a043d6c518b101ae2bc8226807f3f14008900d006e3f94006801b1ffa057429d900715663fc2006c03f001a01ac0498dd480d701ac7d882970022403415582a91f8a3f5c0438f9a8127006c008900d006e2cac7e2406b80224034151829d1baa024c7cd403f9f8a006c01b8011201a00fc7d882a31656375201fc011201a00fc7cd82a919f2375201fc2970022403401f8ea718b500fe14b8011201a0074009807d00ee02147648dd51fe20aac7eb93b3007e0c1c035403fa766099413483b10d5a1abc93d828f05e2140a00dc01b1baa00fc14b8011201a3f141558fd705463ec41548f9b010e00343ba901720260adc1a5923b0026235c1f783f527664e52043c6ef062e5294133801500260eec1d88c5d24f61adc1788503051900fe0438ffd007e39bc008900d006e3f9400d8dd5007225b491f94d50ac23f140ad85ac807f004480680371fca006c6ea803912da48fca6a856112e24d6c01f8ff11b023ff476488fd0e3e3ec40318331012d00fe01b8fe50036375401c8011201a0194517896d12e248fc9ad94d5012e158409d803e810f00dc7f28011201a1b4c98a87271fe2004480687011c25006e7e2809b010e3fc400d8fb10572401c008900d006e3f9405385de8137401c00d8fb10022403404d8f9b054e3f5c4cb8ef51f8a419c80980871fe21bfc01b8fe50c1623ec96893090b2e3d7476481ef081d026e00d8fb11f8a029c68040878036))) (q (ReplayFast.packedGroup 6 0x4f0471c90d2868306d43fd87290e561c3c3898340868f0cc40da87fb05e21c3c87087290e561c3c389829f0682382a198c1b50e1e1c4c84a81b502ba1fd43fd82f10e521cac38787130d5a421419883418c0e103473182cc866337a4032833121264234a4685c50b964fdcb6e4331854a0cc4810432d9c360a6c8254221853638643c087c4836b05743fd82f10e521cac38787130e1a1ab40da95ab04420cb43038049081a0e241668341068e0d5e8ac85971dc50d1e1f38f7d0b2e3ac21a0c2991f210cb60ae87f50ff60bc4394870f0e261ab437c8317065a0a6414f8de507c217cc1a3432d862e01c41968e191c360cd63c093af0be60d02196c0710536412ca4685c5065a40fa18bc3171c2a0a6c822431785320a7c6f142218d5a1cac0da95ab02ba1fec178871304420c5c19a8df120420a9484e43358e261c3c3fd87f502ba093417886f90be60cd48508deb0f02240c1a0c90d128e1f1219ac5f30e521c4c38786ad06820b3420a83311bb237d436f87810c42172c19a80571bd90cd62e285cb279a37b2198c065054a523481285c50b96406c196c057279909368638df7204e428c12690d0862f1ca4395870f0e261c443038049081a184c1c482cd065a431c8518f71082e17d418b432d865a17e42f98f6c865b0cb42cb8ed2865b105c18bd40b1a6d0886394872b0e1e1c4c386909f219a430c1ab85f30c0e0d0419a8f6e836b05743fa87fb05e21ca438787130e1a0884198832d06ea0da40da909f219a430c2f98317068f0b341a0c40d03aa51c45ef4317882e0f8c5e88d3703ae3dba0dac7290e1a1c4c38787fb0fea057419882f10e5606d41388cd3082e452c8ac85f306823384a348bac836b1ca438687130e1e1fec3fa815d05e21cac37c82cd081a128c0ea81e303be181c9588409062e118c0da803107360d1c83f829922b10d1e0388347275d0e6e8a5829920e50d1e4868911128e218c3e3878122ae525c7284331801a3ebc80190111fa601c49d7878107c2250c486432d85e21fec3fa815d04420cb4394872b0e1e1c4c386956106620b342068839068d06d601081b5037603ec631433186620e0441e8ce516a63544138822f2176310c8ea85b286af427c6f982a520450cc654e8d38865b1ca4395870f0e261c3438886f9095a0e04173832d094e0d8c19882cd082e452c84f9159068301c42f983e704963df448886070586218c70b8c8d1d190cc61a3840c865b00347d7900320223f4c1968071275e1e0420b9336862f015473b42218fea1fec17887290e561c3c389870d0d7255841988221044e58e411483410c0e05d4161863f062e474c1ab8a9d13910d5e1c08135039e01543488a8504de51942e1431786d22722110d5610c7a272454e836905ce0d8c246964d18e6205c1108137026a05dc18b840d00420e5c02495d9150a1a421a0c3310e1e1c343fa87fb05e21ca439587130e221ae4113963904521834303817506822a741b481cf05ce0154348834703d2069c0a08c72868f0754b268a8486831c3c38695610e522722198c70f0e1a5584394839a82bb1ca43fd82f10e561c3c389870d0e220574198834706ae0d0484d90b3054a407402a8e77269e0ed41e2830708da55841cdc4a713910d061ab87110e260bc43fd815d06620d1c3fa872b0e1e1c341a0829f053644f489f90410f022d3ca6880551d1244e473b934f0e6a1b5c1da83c5060e11b47e4806304721ca437c8c8d094e485442d82cd12c609c452b43578e221c4c17887fb02ba0d1c395870f1c2237bc71b829907c2377c1668055000e39dc1e2921486630cc46ff434782ba1fec394870f0e1a0d1a0a5c38d02950d1e0fe956117c50d0689d829f1c650cce233921682bb1fd43fd82f10e521cac38787130e220ccc1a3815d081a0b34138839b06ae107c1a081f710d10e6e02483890736502c82c8223094e0dec6698ce32c9a08c4608439b9f920f7c7aa438982a257821abc3d302d612141e8846704460544ad1415d8fea1fec394872b0c0e01d40ae83d302d62d3c183825d090a02fc1e8815108ce4c7476c415d80ea1cac39486070fea1fec3878711083e0d5c9b1815d06830d0489a435786ae0a6482f905d1e0223648274357a27a44fc7989041013644a21a3c2f10e221c4c387872b0ff61fd41998729213642d485b83470c0e01d478b88d9214e4d8c0ae90ae868f1c443878713216e426c7b5840d066b0f8c16643338fea1fec394872b0e1e1c4c38890d5211243f414c83e1205a0b3420f816b081a0e34242860707a10cc686a829f21110cb67f785f320050bc6394872b0e1e1c341784319a35250ac74f88b685ef04cc1ae42f1aac231c2166c7290e1e1c3416642d192822662167c5f328224eba166d5611a45026e1d495ce8013002404d403f801200fa022c00900890a1e0048286837f00240df42c9801226a2161c0091fc1029600480a483b300240ec42bb80123dfa15cc0090dd50ade00484dc856b002427042b1801210d2157c0091e110ab60048c78851f002478342798012271213ac0091dc909ce0048edc84df002474c425780123b32124c0091d89091e0048eae84830024196423f80123a7211ec0091d2908ee0048e82846f00244a7420580123a020e7c0091ce1071e004960a835700246f3418d801236420a5c0091395049e0048ae281ef) (q (ReplayFast.packedGroup 6 0x4f121a1c6530ace364c2ea430da4c60c344df4341a8ce168a19ac0ef004213ec2f24331906e070a196d3450c1e1f6c47e407980f202f2193c0bf2b521df218bc0b503ae4d143f881fa86271e4c2e94307871a2ac2178c83b097d0b3e3a18a86850f0da414342cd89aa135c2cd42a593ba2a2c22d8a06853719f48da424d84fa10c42508c5f06860d8a125c125092a08cc338876b246612ec22693a912a508860e7822a837f5a243de94cc836f1ebc43b8a86836b248c4d1419189ae136447141858cc21ebcb2485e30b0a16ec0aec74f004d055e15b929901a9052e0ca82b6813b0a6404e412b809e589c0db40f386ca1772060c72b04a6475c4db8ec105d61e9401340bf88e612ca058c1d528d607cc096813101dd0256359864880875b8c4aa403b891e5aca00dc49f0906199c0df400f8872200c0dc400b802e4d5a003c2f10e521cac38787130e1a1be43fd87f502ba13540da80c1000e006c005909d229e3ccc8a582390f0200ec896800f062e35a42cb8ee0807708e436e83b711f61d84381400f816250549fb83992292171436b87351289002e3fd87f500361ca4395870f0e261c3400590c3218e3c643c088d9074e42a40218b4f282a4fdc73d90c10b8a00ec36b87350f36261c4c787031106003c0c84043a18640841528df11ad231aa005c7fb0fea006c387870d0532002c18b90771e0a0e6c46c90531ad21862005c29f0ff61fd400d872b0e1e010c7248db911b20f84711800b0599010e3fa87fb0e521cac389870d083e05ac025830706260e2495383d1059a119c138841704460d8c669807506ea02fa00dc70f0e2643148a691b905320a7c1f090750036391a003c0c1036a05743fa87fb05e21ca438787130e1a1ab437c8007008603cc850915d00e217cc9d78909121a48fc4a3812b20923904110912f009a4f342e28094825701c4a4685c50b9a4fdc89740f3800e03040ae87f505e21ca4395870f0e261c3407990d1238e0a6414f90831caa012c1c485971dd903ce17887fb0fea06d4060800700860574394870f0e261c442f980f302560f4c81283a31a1a2eec0eb8612825717cc02187290e2604ac20a88cf0b8a17349fb90aa82571cac38986f9059a500c855800b8162002c0e440f38be60f841a0824a80871c3c3898f391e3a3d3414c829f07c23c2c6dd801b859a107c0b5800b86264a9a003c0c1036a05743fd82f10e521cac38787130e1a1be4003800b0036010c7898f3b1b6a01c414d8efd016250549fb83991e6a171470e404380863c7c14f8dbc8087010c6d88065054a38e477c401b9ad2006c0798f1b0b2e3aa2079c0431e96165c756404380e217cc3c083e10739006e79b85971d55002e00380c1036a05743fa87fb05e21c3c38986f90bd2006c005807100860cd479d40438e1e0a6402185cb1dfe3cfc20f816b07c20c4c95382cc80870a64038870f01e6107ca468f0c8037006c005cda71e3e002c78a401b80e2006c2e580431e7636d49d793972781010e038829f291a36f200dcdb7053e3cba003c0c1036a05743fa87fb05e21ca42e7800700860a6414f82cf074e006c2f48d0b17ba07f4079c3d30e521cac389870d02d6012c183831307124a9c1e882cd08ce09c41b18cde803703040da87f50ff60bc4394872b0d5a006c6b491d1009a4f34a1186430e5208a423384610946129c1e882cd04e2330a00dc70f1bca2d3c05893f71b56557c00d91f1064d010e0ae800700e2173c06081b50fea1fec394870f0e1a010ca46870d0e1e1cac39487fb02ba030404a82f1065a386c5a7812b0162072401a8e8f0ac20e6417980f3001902560388d69291a0d5a02cc15705da0352021c0710b9e17a4021948d22b2165c771876302a2337c6a791451c963aea021c0710b9e016401a948d22621b741db8185120a1a0443180950086451202cce1b1c1e29849d740078b9e03040ae87fb0e1e1c4c00390a300b24264005c6dd00150166389870f214617cc2e7929f0e1a1c4c84f86f9294e165c6f58d691da5001e0ae86f90b9e4d2406081b505e21c3c389870d059e0e9c8668f710ec61fd43fd87290e561c3c389870d00b212b420b82cd000e052c1e9824d1a16330c2f484a11ad20d8a0a5c7290e56052c18992a7016217a4685414b8e561adc35686b90b92052c1bd405980b217a469a8cdf1a162f7454e83d302d607f202cc33103924fdc179805886630f4c1268cc319fa01d426093cf26c50166b68833107a62d3c09580590392505473e856128461984189858b0076190c1e88467003603cc1148aa71bed0cc66618cfd153a322a060c1b502ba1fd43fd870f0e26030484a9093211a42141678f10818306d40ae87f50ff60bc4394872b0e1e1c4c38686f906623cac87091172246173c14c829f269240ec7058f79083e05ac0258075090a03041e890b908ce0b34262922504e2105c669433182ba06d43fa87fb066201c479190d921be173ca464331836a05743fa87fb05e20a6414f83e1059a0cc41a39031083e05ac1c695fa868f01c42f993af068324344a387c8866338247018db3059f173c1d388ce836b05743fa87fb05e21ca4395870f0e261be40da833100e20d1c1a0829f07c20b3420686071c120b3c701439da66e4eba1a0c34702ba0cc403881b50fea1fec1788729068237ec86c90df0536240c8148909247e) (ReplayFast.packedGroup 6 0x2d74a91895510e620a459887bb1c86130638a93d129f512965b29505094a2d1426984930981134e2528b45162a2c0423d8afd24651296252801b16c9129658a84a5160113063ec8b3a894b2d5c08d8a0888fb0b9c4988365216106760ce967a87ef090cb4d43dd943e548a1a0c36708724bc20c8c71b08f902b61a084a50ce202b41ee8a9908ea0fdc328819108b248ca252c3f7015a0d0426a84d724c6048492b419187ee02b41a0865103fe19c40c843dda9f20d0433889f310620f741fb80ad068219440ff84d909ae368498143dd90060f741a043f7815a0d0411883f715320fdca7c89f2890311fc55643f7868219c405682310ca207fc26c84d509ae498c09083f724ea54143af87d50b46214c473818b1b3211f69268ebd00fe117a1cac3952961113e3ed87d1004d0d0634d8ad10d36102456293a7038219fc2558229024220b433984d909aa135ca8292750f821d7c1a0860088373a7c9e84409905a062a1cec73910290a6ea9488cc84271d5c40b41a583ae11f2056c69b034a102450e40a3815a55440518020835f084c0d78481058606ac03f829a8687091c11142a58cfa03dc11541a58836288c20d82a50ce2129420d84d909aa135c1ce84d306862484493885310a223dc46494f1144606944fe844f140e4b546ee867f24c64e9c50b91ef02420704501833d07c21802227c671094a106c26c84d52a4a19fc9d38a17038218041d8c7c110cd069620d839d1446130450384a508360694a92867f086e26b41d8844e8983106c2608a2289bb073c11444d388361d7c3b18a2313fa13045468a068983106c119843713590e7620d839d0ebe333c51144a588362732227c23329f2113a0c8c1912db1106e25281a506ae2b0430e861713e62a94564841b09820fdc2698179138d134e91484d309aa08cc7f38fdb0aee0e6a20dc5110ce22b04326869b09a6136426b9427245206540a580d7021e106c1cd85af1226365c6ca88e4898b20b42b788b70e2e123c416856f047e1cdc15c44c1916e134c26a92292aee45aa25fc1db2452043e07e810f004112f615b9228894b123c495845b13e5126627885a72c92161a1eec9f313c60d8430b89e6861b0c34306439d87ba12ea084cc6d021219a41ce444f951e185c5454179889e05e2240c67d0b7219941128fd9270a03da0bcc1d728ca51a40bc846708c204c410c940f056d0ab633e83ef044a0ab47ec444f834206541f79468889b0fbc112440f8b7252121f2c67d05821274189d229284e0b0c11342ad81ea03da0d2c313034a0ab2075c83501d50f764a9924109aa135c3388598833717040f0819b20d90ab6335848f07ba0ab441683f7156a2b2433e843515821a6c568864d09a613641f2840e886b16e43d7856d1f590ab61ee848f0d36134c26c944d1c9a1e4c46e8ad1156a2b24560864d0ba60a544aa840f153254944c8947f0559103e34d8ad1043a50ac4e343f7907220b454c43dd8d360f744168ad115920fdc56085b90f5e4d0c4f943f78c9e134c26b83f7147a159a1fbc4d309b2245c4968e2687bb123c45b944d1c9a1d0c3c988dd0ac20fdc26984d909ae2b042e98565125d0ed624e8f3c8687135426b85988627288c0d28a171bba27320d2c1a514461a6c0d28a1d0cde136426a84d7274e498c0e081210bfa24e4429859a859b1f044169504854b19341da8a10843b08cc34641a587ba1a6c189840f054a27040d2845b07ed069634d8aaf09b213540d29241126619cc16685fd024204940e093f114b5069633584d309ae244c49481a5043a159a0d2c69b09a613640c181a50baa2aea152c3dd06260a94a13866f09a613640c181a507ee2aa42ea829526610a961ee8313081e10d433784d309ae193ca1381832452035c2b38343122a2554343823329f20a9221ac9bb284e060c0d289bd147a0d0a10ec69b01ae039410e848b1499107e48a9330881f0f74207841d897250ec2318461020203d4a4883ef0482088a207c31307ee103c20e835715811076a13818309a613642ea892f123248a406b83570837134c9598ab4881f1a6c204c35715a10fde34d83f71576194c55743fd87de29fa1fbc64d0c9e2aa2189c3dd0cd20c4c0848c6d073b556c0ca821b08c20fbc1118fd903a60e7412043ef82620fba1fad46b07760fbe096802087db129c0e7822286270f74a7c869b06262b4434d89c107c720b406c431387c60a9454c864d0cde134c26c868512aa20b414a831328990f96714895487c70f741f2845b07c50f96119922928fe271c07e8241274d0f8e33783e309b2135c22b845909261254981864d14f208f452c43e38cde136426a84d72d8e1a344a9895f126623dc2fd85fd096e07041f18451089e11c4472864d14f22b042528a6a87bb1a6c4f589cd07ba19344f1848f125627ca1eec69b13d6135426c83dd0f8217ec42889570cde1a121eec9f3274e0704255869b13d619bc26c84d509ae17f449c88530cfe5584114875f0242168a1e1c3bb09461994111822903be191415b815707410eee0989462876f1e4c05b4177a916127424088b707da54bc3e1837d08da05dc0e743b58c9e0ac450743b18cc60b2200dc67f00350e860209286873b19140ab439b891e19ac11a8dfd00ae4b9428286ed150d03ae3a680ea86af4e9c91494270586498a1a1c4d309b2135c1a1434785ca)))) (q (q (ReplayFast.packedGroup 6 0x1b6e31f93668db3049466e46d78fd21fc41e846d1979e104c5e146cb8e521cb401344078fa21fa42034221894e0882359d5110d663eb227cd4810ea500a62dc8029089e13e496b46b38eae1d44227421985ce0d9410c4659809237f2203c5ff150d0c861c984068433122c5fb410d88e229c207dc0fb021904e632686b280fb0e4c639401f8cb2086433e866b284e48a4a3f80fb0d6e03dc11382250ede04e400f807f00fa59043d886a52d9e1d5c3a88321004e5b243ed87fb0e411af6234963910451ade33e84a70452089c0f081ce8cb3475406586810b9a19642d786b587023ee2359c64f1aa91aae411846c8d53008405294308bcb1874b1d44c58fae13143094313a482177a065c67d0bca032c25383130451032e06583e50bc91a4602a832a81971a4406585e50ccb0d5c5764219891619948e981af04311a4606582330bca0d5c5ed40cb8bca1a7c2cd94690d221fc406546918b3651a434880cbaa664ccc0ca8021019648a234fc59b28d2075c3098a05268a01fc31f80210196474a348c59b28d251c432c93f303ae19f433594272452513495f82bb032a03ec3f687f90e4201fc01046598b3651a40eb867d088e54cc0fd9333032a02e401080cb23a618fc307887d0c21107e20f9474815b213c056460b969208c458245e58bca4e346ee860b0c7708cc1178c3e8c1717949c68ddd160a17949c68ddd04622d222f2d52506c22bb41178b7e8bc3017ca7c8bf30b8e553c02f849f0b8e120c341867f2a0a49d492883e309821cfc28145c79072017a1dcc46d00cf0ee40a08a870d62019a00fc01f002606ea11fc66b047d15fea23857f150d168e02f94f900be05dea3f866b239a20e440189df02ee31640ba940a8b0b486c479405f8d36017a2b7c6c91741158e2538a00897313641ac43e387e60632165c8731065033645a8471092a0b94b4594b280bf017c0668d5e821b043401040cd87c6017e279805f046608bc61d83571a91017e2b1805f09e6033431d848d0972199c3ad8fad2d9e314c68c86512e0e0b2a25cc60b1aae168c62942cb98a620a46ad40cd8ac6017c2798c3b28de1944533868b194a25542468873019a34f43ad80b71f5a1ec46a188291a05033602f8c3b0b8e13ca02fc5e10ade135c2f0856f0b0a19ac2479427288a12e411e84a7032a48a4ac1951d073616bc1118ebf019a3ee47ee81eb08da0e0c6e68ff50f160a5c02f82cb1ff516162f085cd0add15ce33581a30f6210fcb67944b1bf915be2b1857306fe15ba2b9c56323aa15ca2b1c56306ae178427986590bca1a4431c865108ea16148c8889110e621c44778145096e0484249845f03aa32641818d268d231a7c31cc82d24ea54149ec86388d0720b41f992750c72541232cc4f306ae30ec32c945d194919661ab86590ac5171e32884bb12a6255443989150b8d196661d865109e612ec4a9895510e624542e38d3d0cce1a0a2e3c6710ca207fc07193ed13465814a3a92b30aaa1144681874311ca5a242e38d428ac7196427983570bca1a44a2e85628d3f30141818c468d23148c60b465989e60d5c61d86590b6e329232cc3571876194466c84f3091a20b493a88790ebe34f433881250976247c8c1423f8d0612a42479603105a08fca2688b70f421eb474f823b1c6a21341dc83972d8a37f211fc48f105a51349ec823f0f421962341c82d07e60aec663865984761f5441243e387c613ca31dccbb28ba314a2f0c5e117e5188682a87788bc318842f093a7095619fcb53882d27f649d4a8293d92af218e63e7823a8bc313cc2f08bf102361614a04462189e617845f89427245251fc310848f105a509411f8fb90faa421c1bf4621ad8a123cb01892b037506762de819c860711cc32780e50e961884a91862f0ad2247447b88bd06051886239895512be22d447b83038606186622a958e860703943a583028c0f1d8c98545e18bc2181c5f9460b8ca2193c623460785ce129c639867f274e25240bd96a703d117ee4168fc68bc32fcc54086070bf613cc5f885e11aae157cabd8c528c0f17846a445fb97e613cc2fd847d17e220b48ec96568bff1d5c3a880268bfb10c43d895388bf717845f945e5905a070cab245e1ad4e19fc2558c9f044d177e33881250ba31d8c8c145cf92be11c453a45cd894e0b9c245859b00d60fb40e782412c8608a2035c1cd032a01aa2e4c74b0ef116de328822f2bbe267a2d6c479041d168eb8388328b1306a40fb40c583aa4aac3ec80c489eb13d42c4459b8916224a2bcc579072d05661b381588b1718e41df45858b0a03940718c048b0b32bc0708c468af31ae435f876d2ac115ce2d7876f13ea3fe22b7c76f13ea3f02056c0ad0d5515b605688428acf02b49a045658c86508a2b1c5231901157e24a8cf28a471d8c125451babb622940f445198ce21352281d5bb25965ac41cb44f3894a2d949d3926309d22c04a768b6309e608c45a244f3a9f22ba2277c38d26350a369f9828d0102502a275c0b9291113a6a1382c32451139e24f8a0a894b2d94a7684a489a320dc26844a5894a19c45b144a5894a2d8ca768b6489c31c9434744df85ce5aa42ee875f0242460a26cc17b09a51296252835716c9135ea138195245251fc1f680fd04811296252882d16c9135624a923289a702040f444a5960212940e18b5716ca49d44d995050cc6) (q (ReplayFast.packedGroup 6 0x1e474282252a3a18149c2407987f601e2216c76f0d0216bc1bf8ed72116441c19b8b2484db117c0c381e5120d0156136805500a237f2201c66b28fe086cb4680bc87f7011c32c43bda71a3ee21c0c52f0be10dc63f886108697269cad24325a7420fec1fc8612861b0aa481e4147828e001214ec50f0e520a7214fc78d0d550a763ed872084bb3b2c76d829d1da1051e845829d2205024e06a80930655007e9e8801e82233c0c9ef8816803f1c3c3b6400f803e09746d2800e8197310c30e8c4e81371f4404d400f803e097423f800f25c1031e0fe92e50a99026e3ed87ed0bfe2042007c01f093a097423f84c9003e549424e867d06e20974088847f01961a0421684390582089c0f0829f0a3a200c0e183f3001e051c0069249018e16bc9b585050f163f74779800501363fea14fc25d019613f212fcfcb1b9a0a7c7d3425d9072007a11cc5152632184a0b8c02101f603520a3c44f0f1a56ea095c5150fde1c4c626861282230f9400f40ff8ca2187450c405d979e2fbc8728b7e80630eac42b895e803f007c0e18567003f007c22886810256097200fc05d003e11443d8803125fa10fcaec809d8cfa075c110403180622f6a02ec01f09520b9c22880cb05e617bcb2084030fae08ec12f87b500ba1cb4acd800d0dee1a042d780051ff63fdc1de87810dfa3bcc3e286a7109e266a02ec451003e100cb20823b0f6a097c3eb84a92bb60b9c24280cb05e617bc34085b1000a051c3ac88f9022254d419280ff0696008402e800d1ff63e9c3c087090f8a264c4cd928902e21a9c04e8ef3077a3f2a0a3c7d707320bcc27b800d1ff63f743c08899113e262c4b48ff4803f11442f6801e8257051c228401f88a200c400f80cb0d02102412e85470b661ec421f95d902560ba4b20946528d2075c233830d237a1f6c1c082388b675b2c37c45478062101e2048bda86ab1ec412543078a8e01342a7412ba5fa10fc354403182560c1c01884a728ca2bb2125c3d129864b02095c4512c820c1c201823b04be032c3eb800d05ce121400f86811bba498c35b824b069e0d54b0f832506461d6437686e32ae604ac44e840689fb1a04b2d430788a217b422884fd0bca00c406585b3217a0c1a2f2c5fd134d16ce065845109fa1a042d786b5087e094c39880b90a9e1bd4a704307887e1a042d986f90dc237741834567819613fe340956489fb00c42048aec89f340047ef930f1fd113de27e86f109fd0c3636d8614860f2d8442285e516a50976b2092c32d121a8c33188490bfe1ce40d987db0a1e4ad42d78613087a4c942a741478cfa1edc2dc94230cc24b5c4a8910509f21d82018c451006219f40a3424b894e19f42dc92632bb6073c18684f72439051eb2085b92d121a8c2ff850f1a6500c60188651019612ec4ac887112be23dc4aa88732322035c12584a705ce19f423a8451090a032c18381470d6e08a412e8323069e12dc201855789262f3a125c0cb00621944338847508a20c1c12596e92465092e32884bb12be23dc4a992410ce211d43eb85672ac21d7c25b824b09262ea2128c523182900c601885ed08a108e62ff95d08063007cb3580cb0976254c920867108a20e6400f82f30d0216bc35982391ade35c435b803104ba1ec40028ffb0dbe094444f898b0f2e1e0c47285551895051e25392fd087e075c95481cf0242069c0fc8089028d08e6b20926308060d5411d8fa70d9a1ed411c85571ff51ace25d895324821acc2918c1a8d6719c43eb92632ac20484291875f2306304a30ac739100109ce333827288a3007c065845115fa18545948af9104e12ec4aa88732dda060c4248b428c2b185435980cb003e1144383874712aa257c43988f710520434a388b388e8f007c22880cb15fa12ea383c40916091ace228801f15ea19c457e86b312a62554920887323961cbc2b38b348d67032c25d445188a2185600f86b288a3032c38384510f0a194423c84bb12aa21ccb7688290e8e083c0c18bd501ae18523c2c01f0e0e102461f44518e0e1024683439d8ca207fc33893ed01c61554b0284511f024aca0e3c39d038d1c1e383801f01961e1432886b3097625544af887311ee51c44199191239620a40868d251792035c0c186148f0b007c3c2864b0c9e193424684090cfa313c21a8c4a8f0b032c00f87070976257c47b810d081251c4619470781961e1c32884bb12aa21cc41991912396035c0c184091786344c30ac1d710921d6c33381c3016e084c3f487f7268a184c0fc86152bd9159e93181210f09155e2f787d724c6558400681210ebe1e042cf85a10aae1c1c2b34787803e1024613478583ae1f5cab086130ebe141c2d046a38b72198c24687af10923eb405b86a28ee719443268c388ec3157407b8029aa221f6c01447539a8a341c4148c3e8e9b16c47fa432d83ae19f419640d385ce034a3a3c9a32dda062469d46b38e8e075c35947478b721d1c359c48d0d650c363eb830c8e8f1ebc331904c8df31a0437c473f95f220a45944213891a1eb41094739891a1ca43fa85ff102d1cd623a84d48e5f535c573471588e21352387c2eb06511c0e33891828df75c2c59b401f86ae007a37cc5b31fe91bd628a82dd0701101e7fa8fdd1de628dc7fb42bb8cd61f6c20382ba8dd723d449295228dcb104c36146e196aa18745a54307884e0c1a36ec6710d85) (ReplayFast.packedGroup 6 0x4794095476d92fa04aa3b0c761082e4a123b0cb8508322eda3acd4c32d850ade15b821a898312542098387144a130236bc6570e961b5a0a7c369241d007e34d801f15d6566406c401f8d3656643ac848d1ffe1d8421b950524ea498c3ea8155029e007a3b0c69b17e91d6634d8be917462fd421b835717661b245be45dd824a1dbc76344a186da1772064c48d0eae032203ec2e7094201f23a3c0e316d11ceeb5c8ac71c3d15462a887110a911cb639680e501c62daa39ccb9904e22e02396cad501d22b6236bd52701d2551a124c37714d100ae24384ab0cfe00ac9d3963924c64fec00b8ed91d9e0924a4192750dae55820d6d3a70776498c0ef82b7035a0fba187d6890f7a1cec1e7830f24d51c8633187bd2d211c3e1768020898311cc24a84b087871a0c25592752a0a4e9c26094c7080256ea1d0d1c107e106ae1dd83c3025a06ac1d0804108c6040415b824723e90ca61948a7c8e0f0534914402b891600aa382c6710dd51c0e25584b908bd134e25582e72bb60da409988a508be134c1ac42cf8f260b3ca3a46f98cfe12acae392628def16bc4168ffe87e319fc2559639274e498c2418a8d27d2520c1f846f58d0a254c378d2410ba100ae08393a724c6005c0158214889f12ac1f9c485105a1ec4a7d83f30ea2113a370c1210ba11b6e1ac808110d631ca366cc9d035e3342363c47308e23252360c13314260eec847863d0c8a077c0ab82788d6b04cc84783c303be3162354c38d094631cc17484852b761aa226fc46b08ca0f42189c31312a508661b284de81e7086401f80f283774ca452581ba8d670d8c74f92688d57120c4d746a9884e1ec4af194c3024e091c4364217894608a4111863d042d1a9e0999671211d085e1dd83c303be0adc8fb815f0092085a351d47f0bfb4ca4a13406980d217f40078b9d15ca1a8ca2e835716ed1a8e0348bea8cb3124c695461580822122308cb5b28ba32ca1f2ca7b0d190d865ce8ae528b62dda067c369160e00bc2469221011501a62fe80cf00d20d841ab938c80d317f4067806907ca1adc576945d28fe2dfa1f2c00f0c220d845d240cf8bfa185432c83e50ce2548c4a9895f248223dc06783032ad22b7a1f2c6150bfa1a042d7800f0c9e19c4a918955122a1a8c1f285e515c11a8e338952312aa21cca93811b15aa19ee0728e648cb318542fe865906062bb232cc6150ce2548c4aa88730cb20f945ed4659aa4e2dfa30ac5fd001e01a433d8ba48c232b641198b9a8a6f1d2c29b4605aa4e2e6a1a7ca8d069e139a2fec67d142601a2288c8730a2114de239888d08aa14da2e7c5cf2a4517c61b78f3c8b7f16fca5845e581ca4e72228c4512d2109b61368c3e8bc3091478744cb8ebe1c0a034c06906c2132a2ecc6710b93155436345b3ade21a121a3c763068d165e3a5857b8af622ec466457f892e4faa265cbeb176a01a41f284ca8af7193c49288eb2759132e265806916fe08bc57687630ce20b040909183248225e424e85c9174a0dd479e4567ad4a2b5a2a3cb6f045e2b7229bd52701d25992265c4cb0a6e151c03445378ace01a434085af06c214da2b3c4cb00d2151c03483610ede1d8c1608ff902aa3f022a3c36119d114f6a91876312a6490438145378ede1d8c7fc452fa20e39a476b42638f7e06cc131432988ce3592130c02f0bfe0ca40e582eb1046098401345119866549c64e44fd81a21e42265c069107213f424183e50996003c28845159aea2c140748b188a231a043b785af235a1d8c28844cb893a132a288cc1b0d823212287c763176913f61b0806889973ffc26581550581044602b81108137123404d4171904605c20bbd4f902ed12663308498801707bc00541bf891206fa060c43d018100663778018880f19bc2034325864a56921e2c3c52c510146028857e87c720b41f144bf8c2e41e20e8c1d1097d00de150803689ef003c2f043958fa60e52079c2e701e50c7e15e831e88a312842bd444f905a3faa216c23324650ce62398338880f19342ec4403845a55ea1fdc4a721910ef623d9060866f08b47c542ad845a473a136d527195108d6328864f18250256327864d17c901a60348094835f1254ac7409588122fac2048407012a2ed432786710e6a2dfa095c7630b91033e33e87e52ca21d7c0d74095812a01a6a38867d00d10256203823108122dfa043c47325a901a6335922928fe021c03480f5055a03dc04a85c1019e2a1c3f48610810f48a4247866b02561a94726800f010d06be0908702835b121c0d68214825719f445b866b245251fc0678095055901e645f860680d301a4007807900764e3203cc00f0d020dfcb2b4069801e01a434085af046901a6340926300f204ac1fd876f0b5e003c1bf80691dae441c2cb90f480d31a042d7800f06fe01e43b7851d0a2a14dc29e851101760a5c76b91072116439c88180690e0a0cdc36994dc82571a042d7800f035e10b428a812b0a9d06be34085af001e0dfc2f78e8504da06bc1cd426d8a92154428a87fb0fde1fd488540798d0216bc0078079046b0dfc1de4079801e123c201882d00f21a042d7800f06fe09b47428235035f06bc42442358d0216bc1bf8e850cd6123c41682350ede441cb6d89c884db1dbc34085af001e0dfc2168e0121ea441c09589c90a52440a03cc67d0d0216bc007837f0a2a09b4247866b085a))) (q (ReplayFast.packedGroup 6 0x206c1c28c551a3631ec1228208870b236c9da858c867702d42d381608413357c6a882f90a12410473a81ed20a1064e099839e825304fc25680510f16064cace8bf504121e1c0948cf485eb3af44004129895a01445fa82090ede0b941cc95130cce315469881ff082e1d8cb678743025225e43bc4129917e24cc19f833b024204a49f083df07b651a446f8d5f0c6218d430085091aa2169c6ce42098ede544c33382f511da23bc45f88b519ea0b9462a8d3103fe1d8c2bf8c7b0756122421d8d8f11be5b3c3d8838504110eae62a81ff1a62346c1c388df088e363a0c9c13f01b61e2cace819328d6128c1dd81d5025a0eac21287651a1213ba1d5d46b02420eac47682f5095e51ac09083ab11da10cc0ea8d1b004631ec05981fa875722fc67a84950c0d0bd696a8cf483272fd409fd6a708124e9c33f84ad00a2199c09f81cd105a0ac49ec950524ea1f3cb11818c827f12ac33f866713aa156c41693d9031a5412073c7432d35036e3c5959d0326036c25380e728ca2fd2073c4ad00a204cc1cf9513094e199c5fa8a130446190c0e981cd056a0c64073958f11da23cc4be8c551abe34c463d81ff082e5b3c21f95010e8635b475c8d5d0caa1e142ca877881cf544c25680e71036346c477887318aa34c40ff8829070e357417a87af027d0e7ea358bf481b7064c25680510cce1e2cace80db17ea0e7c62a95132b1e23bc45a88732d9e1ec43a1843f19ea0b94b4d8243238a0f4c6ae81832b290e7e62a81ff1a36581c256816f19ea1304698416f9ad61d9c6b640e7aa26563a06dd59d095a04ec5fa81d528d633d43b7812118aa125417281ff159a1d8c6bb8fc11eb60efc1bd814d02a205bc14b8e6b1ba6036c07380610ad9064e25680510c72102425680510cce374425680510cce064c41693d9056219fca829275274e1f3c0c681cd2c45064e3c5959d032612b40288bb317821254b538bcd082612c4477887310520ac45f6419396fa306461284952b92498c3b18c3102424c2c20988c503250bee3d8838d024e1142104c74307ee0f3a066c8732dca082431580cc85eb232c439820d04120eac1d7862b05f60bd41cf478d905a1e847a8478b891e12b4a2780508caf1d541394621895a158402843e38c7a08aa142c47307c50156247866b274601520aac3bb071a109425184ef02aa0a14a7f432d865a51a22e4c4670ad311ac25ec39106bd12a607781f487fb232c477808682e304b4059876503e502c6059842f016101460288d3f003e356404f8cb11ab210dc93193a72b92339c09081c12afa34a41728763067e230c469882d2a0a49d43e087d512964f44a7d8d10820f211c245859b020e190410a8195020e0fbc1fe81d302e111761229036879b509c0ca84bd03a6423a1e1c8091ac90e560cb81f284ab075c0fd4155885e0dcc2468253071a46f41e687a9032e0982028c01f00a2352c0aa8c6704aa10dc66d42558ec6577c6ee95c91a8e347c339827104a90556028801f072a05546a543959a9610dc6538cdb05ca572468f84971bba498c2e48d46818310fc1b980b30181095619e88970ba108e61738369211e38942538133039a074c353802f0631055621b844706e6498c9d395c9132a04c409681cd0471030606094e0819f1d940fe405180a2007c04f8155211e129c09981cd03a6033a11cc2550041055667a8495072a34c422e8d5f03ae51a43b781310ec608e41e18c7b04e242ec0aa909088bb33d424a83951a6246a462a84750cae07fc246876f0aaa1d8c1e18c7b082e09c43b1849525aa23b4479829b12fa18846ae43c386e602cc223910721ba16ac209873129c2346a1cad1a918aa195c0ff843328d647bc2519471024219b46af85550ec617449e2885305c611744738c730b6a0e4c6ae83f5015202c215cd0bd087e02d48f8429b917e1e1422e833a813f20b424683c280a3007c14d8051013e052e21b8cbc813f11d432b81ff0aaa1d2c07485691226247444a88bd04225a640c1845d086e207c5098d5f0c8618f43c294931ab9014614d8051180e32f425482b880a30a6c2aa874b086e31543359229284e47ec22d80d70296346c0288d5d0ca615a448e809f117a0c0463d431981660db40af429b8aaa0c6467a8cbd08e61d2c1ca8c550cae03a414d8568872b1d2c914845b01ae357446686532a550c662aa867f1bba0d5c93191ef024255f418c81ff0cae0e546418cb90ec619cc2e893c510a6117447385b5196a20b49ae841b24e90e5623a865724c604846ee80e90e964df4489891d248222f44668cf10ce634548c1431998a2301c60c8673068d027e04f9442857319aca1391fb091e065441683950632513415c878b279115b62b694ac8ecf111c1bd4765832e069c0104395a7621f6442684330c8618f43b38765072a009c3d687fd101d1e1eb038d1a8f0b19cca1b401f8d36007a2e4c1210ce617221f1c3e311991e0e3d78895148a179a1f1d4c1010d05ee3398555149d007e1f1817b003d0f8e00f8aa101d7007c075817b95d603644188bf481d703ac6f0801e81d72e8c5d98be90e9603ac5be865708f603a446688bb11d64df2075c01f01d62fd2095c63d1425007e5fa801f091a19fc25593a72c7220b4229950502f656ec1f1401f97ea007c09583571b5904ae21b8bf517b22ecc24a8ba317d20b9493181210ec6) (q (ReplayFast.packedGroup 6 0x30fc32881ff044a3524a37876f0ec616cc15c8d411a8a185c52e85551b3e1e122d9c7631a9251bc24487b10bda025c0c087431a8a1de430b85b2877b0eaca7c83bc8c6b185ca3043bd875603045a48635077a32a4007856d28de348411786510d1625644be887112a6490445f86d92ae21d8c19e90cb0b42037c3bd877904e236a21dec22f077a1b243a18a471a811996492891b23ba1a1231ad4f9288a30fa2bdc61716f10eae0608e2117b505c630b8bee818303040b8857b07563774ae48cc5197e19bc31a84930ca2188231ac357181515ee060817119910eae0b880c1174d05c624a80c10756498c09081c902e20d5c610809f0bb20b945fd417182e20eac1f9d3a7039a37740a5c67f105a199c0a543ab875605c406083f3039218d46898d19184e041c22d92290d8e325468b80d70e9615ea31ac179184d0fce1d58171021203040e48c2682e303041f9817100d212545de8bbf0c9e19bc310835716dd0fce0608bc282e3072406083ab28562dba060c0c1075618d433283f3020206b460d82b902e25ba46778cf30c2e19bc27a43f38cca0fcc5da802b16d90fce3328231175e2ec43378bb509560f741f98b948ccb0894034463581820eac31a8665087e1a3c255867f24c64e9cb1c812d04821d9406d468f82e6306a332c665035b12ac33f81ac8ccb08940b896e9046217b40c08cef19e65c144af88f72b1e321231ac0c108362ed22b9c651295d05c6251838d28d610940ea931b077605c2060c0c10837113c20d44f58462360a20dc4890f6220b4408927510f2106a0d6d263274e58e40968765048202a4b2c402b835a00aa0bdc5a702620fbc15a84f482ab077c90540c1875615cc8d485ed0c6205543d8843f044a0ae4b35876f0c6a314c6258c4f0cde185c3b1868512a62564920897d02f61a3c3bc8c430e461d0c05a8801018239148a59413217e2fe231ac495046211d43ce4631892a01a45f58bf316fe193c337862184625b4a2b9c573288a12240e48c090f6208940c08c53189e19bc30b864d0c42312c342876d12b1188604b87430ec616cc3bc460188e659822b9c1c90ae601a45f58ba516fe2fcc2398ea10e9648a45f780d70af7185c2bd4573839250ac5bf41c988ea08c42b9419f8f6e16f40cf9422830310fc4b991c523e202cc0e44101a3f64f2c08080f50301089611281a7044a075c05481f48ae7194428c4515a8ae20ca257d6b108bd0eae1d58231046612bc31082310466511428a844f16091456a22823104661452228c61b15f50eae1d584510ae62c6c2278b248ae711441d584af0ae61804310caf506ae2cd2300c3ab09ee19bc32887348ae715cc2278afd0c0211d4582460189ee17ee33784d488a30eac27b84af0a461144310866f0b1a124c66496a7197d114633785730d52113cb74858d18350eae257845107562c3458d944515e614dc58f86671ba22c921d5c4ad092a0eac58781af11ea249459a840906ae017c57a84bf111a2cbc1588b2c875710fca2283ab0a2b17ec58243ab95fa1ec4244849508ea29bc25b818311de0f4c1e88873116a090c1c89191075620b493a950529f61f5439b86ef004d0eae58c851505ca2d6c1d5969a88a312b425785230c0231f4228805f0cde516c310cc0b06ae3322300d4450bf6180460d45fb8f62122421f85fa8c03517464245fb905a49d443c927929f50ef617283bc8b2b124c2c6c65108ea10b22b6c485087e128c1c689c32bc656ec09345018fa61e8a277c9251e8512be25684af046619949c644af895e2e9c56d84ef0bda1aa45d78ba90926100c5b68357176913be256837f0bf62ed2257c4af0a462b742278aec895f12b41bf85fb0a462bb2228c409199110ee32684ba875b199c352404fa66a013c024815e818f423c09980b326de0c640e682b50b561cc4063880083e712ac93a950524c60eb49d341a1816607540f9819503420fd21c2c49d1c4a0e148f143358cc20cd21c2c4650d4d07660ec83af05690c0699d8384841f0c04aea820e875b520c1d644359c7a57d42928e2c87ef015c28042578c8627520a9d1bf04d6036e05481fc80a301440a980db17ea12046a5405181b620b40e1869300a1054e06d848d02a646a41fb85ed02161d6c05b81c3029e3eb43c9882d2afa35746988c550f0e346c0c484750852481c2594225a8d24bf41f74181848218fc31e8227044a119c09883ef04ae06020a9c0db2d4e0fdc5fa810b0eb610cca3581d523de07ec0a992a287ef12b402842738e8209ca1edc12f28ed0ebe1c9819923e90ca621c84830f321ec419443ab8e86025a1cfc0b323e50c9e23d93ee81d711ec3a580e90ba2490c46640db81d653e407580db00a2352c0c6c6671bba0ac4416867f064e4e9c3c493d92a0a156c0c640eb873e03ac00d8bf4873f036c5ec43438f5e4132193c667105a54149ec880f0e9e063217dc4a3068508262d39542832719f421a414baa0a49d43e794c70562588a06dc0db0296036c65e819301b6326c64186211962199c3c5959d274e07041048dd11925082616684950826252c46988f10965064e06d96a7197904fe099836d04fa128462f82f705de489a094c42705f5036e3c584ad00a2199c06d813f025204cc55e8a13211e19140c98bf503a6073415a831906760824b6787432a2634c463d8d51082e1c941934209895a) (ReplayFast.packedGroup 6 0x2bbc01b806907c6077c23fc4a706b21c64244846d09b2122c11587690c7a3a8cb6743e38732006c19e812b0266122490a82a482570e6400d82ef067a04cc01b84a70256096e21e87b12b6e096c3ae846b2d9e2a1c31e824b045504ae1cc801b067a10dc09543c3905a53ea095c33d06aa00dc3d880690732006c34084a702660a8c21382ef0256088c543839b284e539c3ae86e30a9a50f2095c4270266129c09586ad243e0bdc9ee92eb002646dc115957f0c7a4f1cb67412b85de1d7409596ce86ab1ec41cc801b0266129c1a8c46508d6359454396910af20f8a05ec0bd047649d219ec0370d02595a16fc2810e560b7a186c2e705490c26337868b12be23dc5ed9509179d0b0e8d38f850bea463a01bc0370759077e1b681de854b129cb38822283cb44741868e0c83c304cc253927703ca07841528259856a0852100c46b08ca080211bc46b08ca530a100d6ad2b5900de1cc801b006e22941c68427269a08dc213838d09121e7c1aa8cec806f52d401b40bb8b6602ea05ec7b50f4a1fa419e40378732006c25383c3087a122433396cf0eaa00dc099908f02e60db42b48354806f0e6400d83c30cce5b3c3aa874f0f62122421e8037033602f439582c72c4a009a0cdc2c504b20f3c1e986b7071e539c1f640bd878600dc1cc801b091210f425380bd044604d409b8349068a477c76a40bd878600dc1cc801b0cce5b3c3d8843d017a066c4c8922913f6171cb2382010afa152c23f8ff4817b0f0c1cc801b0cce5b3c3aa874f0f62122421e84a706aa11ac1c8838f004e0a0418481cf06c6480440040378732006c33396cf0eaa1d3c3d88489087a00dc3f7872b0ed2009cac8839109fa08dc3ac8c56806f0e6400d86672d9e1ec4244843d094e0b0c12c86b70b8e136c1118135026e3b5405e83510a3a05c47ac8fcd200a400401b8fa889b75884a73838f18ad0b0e3aa8489087a129c16182df044615a4040823706a90f0e1cc801b0d020f0c8478a1302e60a7c55e80170c7a4b0425c87f70ff61224b6793c707aa0e3c26c8e792c8e2274ad884db253a13ba25cc7b12d9e4f1c1e943c38bda0e6400d84a707861e641c143c38732006c25383c30fee1fec3f880b70cce5b3c2cd8223044e04dc322867d046e171c2c896332cba030c024804d0a3a161c29d8e570971164625382270cfa1a042c885812d7a136c7dd459b8cce5b3c3aa874f0912003405b83990b3616dcb2e80c31436013428e8fc31f6a573c77745b78732006c2cd8137094e16442db93d329ca0d6c2358619002e4a0c9e383d48c33590414e80268b6f1a049ba85b12d7a5b9c7fa45918d0216422cdc3990036129c34082290cfa36341518591ab6216421e1c3990036129c24486670bda5b3c1e1874f0eaa11ac1c880270b361c4c386835a8b370e6400d87b1094e199cb6785ed09120f0c3aa8569026e0e3c0e785b308d61d3c1c8802724da166a2d9cd8b2c21166e340839900364bc43d8966f0b3616c47278e3f1f961bec5a0459b8cce56c4b6745918b623ee22bcd4c30de512e625c8f248a071ec424483c3100211ac1c892010fce1c741b144f98e5223843898362897b5ae45f144b9a1d24454ae79116894325544af88b511ee2f6c5d286192d3511fe30b861b17b9096612c961084d309a41e195b70979078e8f3835d08d6530a0efc1df03c5108e08d83610e5a39921aec70f23cd01de03b80ba861f58dc2f5427d96d22e2ca938b8083c7108cb1541df84fa12840f1842303be0bb423f8020854750d4151835c84971224187824a891711ac1c6870288ff0964b47859087a3059c2be815e81a3129c9e480d107a10e8623584b8867b08ecab042c3826e04d425382e105860b7a184c28123bd0b0e1a882591da90a8e1ac9221243e1c5c374429f8266129c1b482e7090a38bc0858d53011508561768f92835b16e4927419b894e066caeb81cf2cfe0a920a0c6b10d5a1f9a080d55f03620c541e940df858607ea060c4e3247101ae328864d1829006e060801b00d6037c08094f9035a337206dc0db0481037e00d80c100d6037c080d4f91981037ea7c8cdd089e2c74ae98c0f045e037c66a80e30236599a06fd4f9296a3372035c01b01822e9c7108baa803703040808141003601aca7c9263024257246ee8d0319ee33fc33784970ec6460c49388c90c0e027c644406b82820fcc00dc14100d6037c00d8069106a0e8200dc1410036037a0a0c5b329f213e206fc10101822ee2035c10100d6140c060869280d716dc281810101821a3c03584f701be11fcae493a7039a12ac33f963924c61be4924846d053e15e206fcc1f0cde1944117868b12b225f44388953248222fc09287632ae2432c19e877b0ef2168406f86cf05462682035c67f0956166c245806b23de58e4b3686bd053e08542369561061205022dbc503020203042db8693a9f22ca22dbc68f0a060304080869329f232242db8c1e8d270d5c34743978f1e0e5a347c50329f216ce08080c11a0d140e08080c109f216cc33f8bb908fe58f4928883510ce19fc25582ebaace0bac28145b38202030427c83570a8e2ee45cb8b6f0d92006c5de44f982022f0a277c4f91f29106e9248c8e877f255425f43bd8cca231a1d5c7250ef50ae69e28637077d08961728671024a4c2c9e288c70c5213ba080c41b01820eac1de8e210202))))) (q (q (q (ReplayFast.packedGroup 6 0xe541f6402b80321224015838d03aa1094b2a92150d3a0bb4144876501a100ae08a80190d021ec4095802b02aa577404b85af0032577408d805f087e39940a08ff50c36185c08b8b1082ab1a042d783831f7100ae3d88019022a058caee802b012f129caf5950109b900ae00c87b1022a058c24480970256017c21f819b0056186c30b81551699066e05c873103f60bd4ad8416389121ec404b8053003210fc253879f07060e3c2b48135026e073c3b283d3009607f20a0c0b90e6248d440081410a09045e337966b0d16255443981171aaa20cc6274155822a0064095805f0c2e19bc627945b196d04ae21f867d03ae4bf411081a7111e0f4a08bc26d1a810456b4e801882032f1c5b89527173103ee0b88bf281f3124c36e40bb8ca2517c10540a185da04bc2ae80f901a9014e35686af0cad00ae340874c80331a041cc801b094e00ac3db8019114a04ac03480a106ca0da40808137069216bc02984f71ffe3fd428d87f11eae17dc00640538176014caaf89fb01f5014e029825f1cca2e2c3a38ad6820300641cc801b00560b9c08087b7094e08a4321863d2b1904061cc801b0056006409580a10f6e040400c8399003600ac09580a106d20d9403488a5094e1a0493182230b5e005c6c693fb022e47f4ae684d904be2c2a050c069014204cc71788a505ce11fa050c069114a121417387b7094e028409a8137022a558c19180532a3209d2029d2ff0366005c02982270c8627b208ac137026a0454a8c8ee6822b121417396bf293a0452050c8a5014210f418640a180d222943db80a0825717b400c4115890a0b9c25380a1026a04dc76a40a185ce129c11182a5074246f200cc02b0032022e244892a8033006401581151d4204a41cc801b01420db40cd808b0cde0554213812a82ab04541cc801b01420db40158ea10032066c094808b0cde09f41c68720825319443278b7681430e6400d8115005604cc25380a108be04a4213843d2ce21194495412980320e6400d84a700561edc08a8ea10266028422f806909161224125846c814300641cc801b022a00ac09987b7094e5a243318ea31d3e1d7493486ef15de0bdcadb843d25d65a0ca434019a96a04a400c87fb075900661cc801b094e00ac3db8115035a0064094842702c604cc050836d0b8a5a24a5281551f2a423c80090050dbe002c17c86a11b9e3fa44c482a90a524aea0aacbe30c362fca094c1150732006c21b8399003600ac3db8115003204a41b681ad0266129c0aa820109f2058c4708f6304e5058e33084f125ae592412b41558f6e201428196888253198409484fb036617ac3218a12828f5ae439d8ac713ca38ea050c66109f606cc00b96830bd50066050843d084e0e6400d802b022a06b40b9819b02661edc253848925865a2449587b90e9e067c3f887fb054615a44a8835d0f560064013828b211e39e4ad881550b0615f47c1814717110556ad881630aea12f45f9861b16ea2e24328830881430e6400d802b01420452094c133071a05549a682590041028625387b7026604a424492c32d1224ac3dc819f0ad209a423682ed00420284ac882df24d104a633084fb0366098c11b81290bd616ec1af41ad835a07820cdc4391f4504a627d81b32cde5a1a08ac489005624acb4488030f6e0e6400d84a70d0204541c1843d07ae04a474f85af0ce2108c934955f03624cb499383d308d65a5a094c02b036e00ac40184890f72198c1cc801b2d121d3c0948115070610f43db83d7094e066c0df846b07220e3c01381cf05021cac11482dd0c860f14a1141bf8732006c244802b0f72198cb44874f0252200c1c1843d0f6e066c0c9805f0cde0f5c3a1892b033e0f3c1f68243058e591c250868d0d16186c32895b116e90456244802b12565a243db839900360454aaf81b1036e3a7cb629269037e10f41eb820505de0fea0dfc7e3037d06de0d881b6822b1a0408a85af0ce2108a08ac02b0cc65a2496184890f6e0e6400d84a70f721d3c0948193047e067c23682ed04b61e7c3fd8951039e0fb401093c7022a4c9404092cf1d6e2b5a12dc4a7091211b4176892b0f6e10f41eb8c5707da0084a73959105be1da211fc4890f72198cb4484a7071e15a409b81cf03d213ec0d9830e8327198c0c9408b80d22f9c5eb8b7b006f14dc5d0402b81160e6400d823f06d204cc12d803700d2129c24487b12ade11b419e822300562a1c26c86b2868349a41b1433d84b60e6400d84892ade00dc045823f06da0dbc1b486712cd61a2c4ac897d04fa0f0c41687432a9909f6034812b17e508fe11f827d09ed02f63da80bc84fb0e6400d834101160d944528671089e2fbc30b8f4712be23dc5ed844b1726105c5e7423f806e01a433886810b5e096c13e842300be0e6400d8489242a08fc5f786171e8e257c47b8bdb174a155cac7427d8d0216bc33889df1072046c1b0872d1d35096e01b80690ce2022c1cc801b05ce096c1b7836d0f620d54208827d00560e6c914815b2bfa2fba13ed66b0d1625544af887311ee112c5e9860516e5096e1cc801b01160d1417782e7006e129c12d83990036022c1a282e7094e0e0c21c87b106a104ae345895510e60c2413e408b8732006c19e80370256129c17384851aa604cc717808b0206229403484d306b21c643b495bb2bb613641f6412b8732006c19e81330256) (q (ReplayFast.packedGroup 6 0x17c9d381c1034d06de1178231036d06ce0d980ab80a602ac21b8ddd03c6082c11880eb29f2350a075c2050cde53e49318121194603ac66b420b83c602ac21b95c900a631146018c15041630b20f1c0ab24c6048421b8ddd00a659ac11b823103c608fca7c8ca519b219c4075423fa9f234f20f1c437274e498c0e081210cde078cae493a729f2006c30b81ff038234746508cd5070e125c41695050f82480c49a8da1296508de05584371bba5724029966b038a305c6178c47180a082e24b82e524c604842ec41c58ce24e9c0e09263024257240e281e329f230da0e2c617274e07049318121038a078e30b85550d0a254c92089330b3e57c490141c5803612b460081c5208623d2055c1e3046202ac1004205a9f234ea100d4f91a89078e0558c4e83c353e461c40ab80a659ac055823103bf53e409740d1893a00ac068801a825f077c0ff802b1a9232a4683947128d2519440f847b024212440978cdc83bf185c337802b1a8232a46838da310e64cc2055d4f90155045e24e80d180b2423c099836f03a607340af85db151102ae068811700a659ac06880aa838b11dc6098c371856104c96a40d18056014c613881f1c4a314c05fc6170ce259ac342895f11ee3024035cc33187e104c24980be80a7014c328864d180601ac0688afc80d7194432686270c9618a462784370cfe498c164806b02421dcc24a8346831b572459c9263024220d488f92752d5e1d7c1e08b2080a7063402941bfa8e2017a0dbd4f9168506cea7c819a8363185ca06805e834f0b34901885112ae1a120cfcaff01a353e40684053a9f2014a04bd471012d014e029819a832f2bd41198c1e83031ecca19840d0816071414484630e82009c3d6960082e707541cf81fb263602a41c983f482d70ec49014053a9f2014a067cbf918661d8c12282712045014e02980cf04620fcc095c01b025647bca3594710c8a048466e86711a8a35240c487630c2e16d4342866512aa260443982950ef235fc2ea80c18e86035c060412b803611e40ff8cdd025651a4a328121092204ba0a3c0b32b8104be3388d2119520e1c3b182e5057104ae66e876f0ce211e40ff8d451a4232a46a48189092e0e1c3b182e50c2e16d4342895312aa256492088df052a25f431b8d9d0baa1dec2cc85a70a4234e2067c05307e6014c0678117a8d651c40908c3f0ce2313c6048c1b18a60b9424a87630c2e0ef419f40cf80a602ae6278097987e006c23896e90ce230246198c1b082612cc47688f5117e249430386850242185ca348c52810711c41bd876f18122fe46198c1b0ec60b946c48d871e91014e40f8437211e04cc71280a103a6073412082b501560c6402982311a8a00c6338802b1a0e31a46908d3919520e1c0c48477048a10540188fec80a719c4015802300a6313a011c023187d014e3428fed0c2e3102011c95f11ee2fe46198c270926008a025c64d0ca2313a015c02b032e012c029938d06ae065c025802b2656014c0258aec80a7012c1cc801b032e00ac21b80530d8201d604b8bda80a70e64025801b086e065c5ed802b0732012c00d908f00a601a49fd8a130c7a10dc04b827900ea020404183990036284c31e8437012e121c10d8ea10266129c1cd96cf1d3e49a41b182f705de056ca658f830a9e2f8a029c399003604cc02981df071a109c3cf40ab820a169c055816080a700ac1cc804b0036065c55e908f002e284c31e96cf0266045c9e387b10d4a122432181730256014c06796752581033e00b84b907aa1fec1c796212c8e153a029c39900362af48478133142618f4b6781170d4a014c0b98437012e190c17c8bd1019e067cb1081610b064b22067c017279a033a095c02b0732012c00d8197157a423c509863d2d9e04cc08b86a502e610dc04b86430b4e15d417c8bd12592033e00b92c1019d045e21e836d09b60f42067c4b90ff6002c0a3409784622dfa025c3990096006c02c908f03a610fc04b80a1019d025e340804b0732006c0c0843f211e074c509863d1c4a04cc21b87b12d9e3a7c934809726de5a449ee8332812f1ec4244843f211e07340e98e250266129c2d581170366078c0ad8096822f10fc05981fb03fa0db4b34873104fe0b843b283cb025e0bd4095404b80964d549e591fb0c7a10fc1cc801b094e05ac114404b887e0e6400d81b1017a498c15781a707a6012c08b40d1845e08cc61c4097894e025c06881f7039a09040e781b6812f129c04b8117048206de11482ed241906ce0d380af03f906c60cb819b005506b69e988410a99066e31d860a832f0e6400d836b065105ae9ac811680570e64015801a82c72cfca2d8c3282ab1b2c40041158ce2518203dc07b2cf100ae00c8681094e00aca3284371c4a423c0e98059087e04541b682df249a07f43b283db1f12031a08ac019005610fc84781d3039a284c31e8e25086e129ca32813309121ec435296cf2d22078c235850309f2538c1a04059a11e074c0e68a130c8a389409984a7015202cc120805906b900ae08a84a7003200ac21f80c5017a498c09a81370eca0f4c26f815502d6200440287d510320acc1ad82c50705055600c843f0056045c93141418706479a05ec7a5017904ae2a6854f0a2e15dc10a4117826a04dc067402b894e006401593552796068c8fd863d04524d64b2c40d1832e069c0f583ec812f) (ReplayFast.packedGroup 6 0x8c04685a3018b00eca34408d80f2014c01181190c2e19bc326801b284e48a401d818301ae51acb7480c50119046601580eb894e509ca3f9229047a123c08c82ed077101e602980790045023658c8b2501562cfa03cd55b0cd200ac03c952528d2075ca32881f2d62118410d810f266601cc03f8411088e184c9c1837904ca02340f28fc718d208cc58540798b46185c03c84d729f233743b7837f0ec6444a062c02b0d8e08cc916407980561b1c25685a30c2e19c432684d7284e48a402a801b0306065406b810f0ede0dfc03c8495245a08cc58c80ab0ec62cfc22e8283161501e6256837f0c9a2c9411982db080e0e947c6405380a60804029807929f232a203cc053004601e40bc94f91a9101e6029802300f2185c1e6801b08ee042491494f901ae165c6a0407980a6008c1e694f919b9014e0118053196e0f3467783cd00f2006ca1392290306035c0558d2c80a7008c0bc80531976193430b81090ce201e464e83cd0036509c914818301ae32cc342895511962454167842880a7008c02980c5079a01e400d8179284e48a40c180d7015634ba062c3cd02f233ca029c61700a60f3400d847100f20424a1392290306035c05585971a5502ae172847108260ff4043842911de1e4c45a95bd150d014e03c83cd003619c40294079879a47bc1dd84a3086618f40d0931b08c60e4c15b40538c2e1934b7484710d0a257c47b84b308263342011c0ab01d6008ca7c8ca28047014c01180790156031400d80eb0256517405580eb03c104ae5898aff168611dc0ff95c9106a2ce46be8387031903ae03c8409018a006c23880ab0046014c051866f01d6300c63f865109a903ae075945d04a103ae57f8b210ae606ba062c0c5015601e409580eb194504ae41a88b881d7008c03c80ab018a03aca2e81e081d712ac0cf40c580f2102401180a30cde02ac03c802300a60314075812b28b6165464b412b98060c0c31c8c4481d72c4c57f85370c722d52055c079081201e4255867f0046014c09780eb014619bc25f895312aa24cc4398829025602aa075c12f01d653e45ff40eba9f205ac09780eb00f2008c029805f181e185cb53882d185249d424b875f044905ae09780eb00f2008c02994f917fe193402f84bf12aa245431c85e5186d04be075864d00f2008c02984ad00be19bc30b84bf12aa21cc097882908ea518400d802b018a321c249842c825f014c01184ad00be12fc4af88f700f204bc00d8471021a26e4b538c0c825f014c01184ad00be12fc4af88f712aa16d43268079025e04340b580c517f905ae029810d004612b402f866f00f2563c22b845911c603142aa8639185504be0298023095a017c25f895f11ee01e40158bfb2b1e124c0628c1c81d701e4255867f0046014c01584a5097e254c4aa893310e603ac39f812b844e07040b540eb80a6008c25284bf12be23dc4aa88730256006c41480ea8257014c01184a5097e257c47b895510e601e4015812b10522c3cab480c5164d04ae57a810d018a2bda03cc12b00f205cc09741a7ad6249240de81f6833f50345a14173a8ba32da097c07900462d82095c079189d02ae015805f165218d4644407980f2008c029864d00565c1c055411780562cd4a2e8c94815720a459a950f192901e603c80aa81d72bc40d78af280f301e4075801b08e21934029879c81d7125460d40bf885e50ca051d4f900bd01e6326881f0ce2014c01184a703621a244af88f700f2028c055d4f9187d028e0158053184e19c4344895f11ee19dca35813503aa2fe405191f280f300ac03c940d187d01e6613810d1865008ea7c8023086e01e40558ddd017e33ac0e48d42817f01e40558023274e073421b8ddd00a602fc0a580ea817f19bc21b801b08f21944ae481c9017e332a03cc0ab0046014c60181e1086e3054ae48c2d092e498c090801b021a01e447640ab8046014c0558437003620a44398955087502aea7c80231bba19c432684370036572402980ab180a30bc61d8477017f124c91940ab8c9a008c9d38ddd039a10dc0a581c48063128c0b94023804600c405594f91a8a072467740ab8046313a018c02300a600ac02c81331c4a19c4627865100620dbc68b815f01ae025e34589230b5900c601586510ce21a2c4af88f71a8a345c0868d2c8047014c3268023003600c4414847910e623bc4aa80bf03be12fc00d864d022e157c04b84b523de075420884190cda1a2430e80aa817f014c011803129f2006c414887311de193405f812b022f51c400d810d0d99034605483ee817f006c414887312aa12fc47784790c9a19c4344861d0256157c25a8097082210640ea80ab873e07ec05a8c6e812f043466681af193100c6a7c80230c9a00c404b8c528063008c029802b097e25544af887311ee30243a981af1835008e32680530ce2008c01880d128ae20a2018c023211e07340e9881f0ce23894099864d00a600c409780bf0156045c5218828822f00ac1ee8c90815712fc05589550926144205fc6591aae02ae23a864d0c2e48b2018c6710c9a00ac15a833b06321a2c01889550c4221cc249882919f5008e0158117211e07340e9881f0ce23894099864d00a600ac0118c27017e30ec61785cf188d008e338802b056a0c64011868a80a702ac02981b70156067c029c1b30956377405580532cd606c4a7c8ddd0ce2))) (q (ReplayFast.packedGroup 6 0xe6400d409388d6024a08bc22f0739009601281568213008c08b82310212027c6a0410984620116011809f00461d6c085848d029e070c05b86510f5e1dbc3fa87f70fd20424022867119ba046434296d702373fb4b66404583ae51a412a867d2666051c0fb812d008904664ac897d1a8a34e43b1861d075644441b98c68822f008c08b809f1895045e01180df01d703ac3268023091a1d6c0e18fad105a313a075c0230eb6042c24681c3016e3eb441687f701d6032c084c0b5139e0cec0fd817502f5032e33880cb0d0903ae01181c3105a00c4073c95f11ee021e61f8471010e30ca06fc2390035031e1d283a3080d031611783e48147037c0fe409d84660c0a043c4932ddd020e3c983a501ce2a1a02fc6390ded016e3388684808750a40de40238046016c00940238046010c009805f0d0216bc25581a50f5e24ac41680a308c649d4a82935d0f1a08ec0c886ed023a0b0c0f685e880d719842f385e90b7a13ec110405f80260ac40114013a9f2008c009804300be16e40eb867d00d600ac34086630f5e21242d785e30352066446d809d000a006c1bf910d22120dc41d290d680d7008c0098043014600a6330867d03ae16e430793730052156c9ea4047836a1a2a009c02308b653e400980430d0216bc08d8087008e08bc73280e30c21011e04380230026010c34085af023619bc0cd806b1fea3994041861b16220754219828f002a011a043c01300861a042d78b050236066c604867b1895004e01188b10025011e5a481c91649004ea7c80470cde010c009808382c63272009c4a303aa010c01186810866004c00a837f0f5e020a035c66f022e01ac328945b0d16257c47b80ef195101ae08b86510cde1a2c4af88f701de2d22023d4f900461ebc011804300d60dfc043953f0306011c00d84790ca219bc0cd80b1a8ae0832043c6810b6244042288fb8810717bc34094f5044e088c3218ec325ae222c27885751e9e3dd488085f521e901ae011808707b217bc06380c50046021c25380470ca219bc02181cd0482073c10a822901ae190ca1192d70306160c7d6846f042221cc4aa819b0d15011e021806b008e53e41ec837f187e104c041819b2d29011e253940d016100561f6819903ed004e00a8013035213ec147826f0b62011c83440b180461ebc01183d90bde021c05880c7818e0fb40cc85bd2845031e25381cd29ce073ca118643045102c60118087016203161f6819903e902c60118087094e010c03583d90056074c0e68241039e0bb410a81410452111c32192d711b613c42bb80050162066c7e540b188260e9461a861b2349021e0d484fb0bd101ae0158c268087010c21b805b80a6008a02cc49509e9014e41692752ace1cdc9ae4043804601640218031083a34bca928abd1a42046466840319c4a00c2021c0590046014c20e8043065e00c46958c331006348411890ad1939016602d802300b201e465d40598046016c063806b010e00ac02d80b100b22af4062406b8046016c063802b0162014c11884930826547c6ab8abd00d633a2063c41d18a601e633e946503ae16e4307934501d60c5c331846100f21922058c01b157a346202dc023083a010c197801b0cde014c02d8cb31812200c65482310dd603ba02dc0230086014c02d8087865e006c23b8387092e014c03594f90ca207fc6a080e90e960c9c10388bb0c6e2612035c1ff065e12b4118841302de130202dc32f003610746258803187e104c043876d11e5010e33785ef0086016402d8cd1006310cc018405b8046014c5098e25079a34ac6198c9d1006193c23c80c701610166029802307b201646748c850c9e200c22d8cdd18365ba4118841301d250e202cc3d900a6008c34083cd00b2016c6548cb3181208c438280ee80b704cc1e68a130c8618f4322908f03a6016c1ec868100b201aa063c2310a6d01ae328847700d602c447780ee80b3423c0e980590266129c1b7844523c60e14151816702be11940638f89283502c631e86430162350448e80e90f0503be118810c80d7194448a806b29f202c66a080e9273901ae328823108260b6a02dc3d91896200c3d785e30bce138c07782ed01aa035c959891d11ee01aa021c053004600ac00d8d13192a0f343278803184e341c07482310086548a029c02b0046014c33091ef28d60eec0ea80b10c8a04b40ec83af0602008407780a900b5031666e952519e501e638d81c680a7008c02981091006031403c80eb19e635240e48c5281d716e419640798046014c3b7801b021201e40758d210233072461940eb81d618ac3168651187e125c1c3847108264b545128c0881d703ac65481190c3634e208cc2e508ee125c1c3866f187e07fc3b186851b3e52fa075c4970cde11c420980eb0232186c65641198d8608c460440eb882619bc04388f5124a1a1430d81c9188501e60118053021201e43288c1a80f3008c029810900f23372062c7af016a082427885a70aa21d540c24079add219bc3108c1a80a7284c84780a10c86074c0e683348047008c1ab8053018a01e4a7c8cef0a463512029c07900a62d82062c053004600ac046c4d701d501e6029802300f20314011805300f202342d1922901ae509c0c181190b6a185c337864d0d0a254c4aa9241122a0a542eb8793150e1d0c09594f91a82177c66e412ba8ea2d6a046c07900a6) (q (ReplayFast.packedGroup 6 0xf745cd828701a60da41d0845f17b500de017806900ba01e45bd803702ad01e602e80790266117c0e0802f0cde04a4345895510e6025203cc02f00ba01e45f5866f005e548c4aa88732a4e2e9203cc66f08e204a4919849316fe5a9c5b8405d8266129c017806906d20174022845e80bb359c1b484a702660b9c1ac8719005e01a42468287008a08ac934863d1f5a205c3c9805c809f010c017801b009e01e45e98b9b17561b245b94079809e00bc034847100f201ec5d8856f02ad01ee017847100f2013c094866f09aa01ea04ad6a7105a54143e082d9020101ee5d783dd1729013e04f804e80f304a40348b7b0bf62db2027c02f00f22ed2021c04f008601ec01783750056021e383940b10061a8a03dc04f00860dbc00d802586ea00bc0348025005e2fac1ba836f06ee00ac24188390d562174146802f0ede2ed43b191ad219e056c39c8ea501d2033a021c07b086e013c03d83690056010c0178069211e1a8c00bc36d06d206ac847801704ca2f0c5d28b93048a00140ad922880f7010c1ab801b0086013c0658075805e2f6c2388095023201a4914947f0e0e03d417d8671176a01d407d868480eb257c47b86d125a9010e0178043086e01d2021c02f00d2026c3378129015201ec043868512a64904021807924c6048441680d0815300bc02780a906d2284c847802b0c8618f41a140a9805e010c0298078809f0ed4027802f00d202a45098133211e18f40738217108e005c01585fc81cf10dc06fc02f00e902a602780a906ae036e00d802f02323164914942728fe46a406b818301d6037c3b780db01ce1d0c45b8a870fea4442075c48f094649f418888b7150e1fdc3f481ba81cf19c404a80db083d037e5d78bd3178e02ac5ce40db80d203ea054c02f012a01a40218087013619bc03d80a924c6048437a40d1899649d203dc09b0d020b5430b823116f1013e0688a130c8a18f4321908f0266129c21b802f00d20114015804f03560074247942700ce010602093c900f6487c3ae8fac809f00bc027949281a3200c02980cb815202ce91480d7091e00bc9cd8bdb035604647d68743176a2e943688284815300bc03c804281372f5c1188b7a810f2ddc1188bd280f318c45ed404585ce0a1c36d404396da08c45d5402f80461204016c02f005a008c06f839902160da41b98087091a027c0e1875b0cce02dc02280312dd2084c3fb815314de0cac0c182e901b607da017c02d005e02a405a802306d20dcc246809f0ede010ca3294690696039c12a846708d2053414e809b025628142ff869107dd010e016802f00f2008c1b48031013e010c3388373010e19440ff8cdd1a8a35046908d4918d215543b182710c2e0a6c52e407980460da4054803101be027c0218671091a02d41b980870ca2080c03c8fad0e860344345810919ba34846a48c690aaa1d8c1c3841504e21de44bc924111a216648cd85f907d102a6011809f01520da41b980870ca23374b6586710d0a25644be8d3909c231a2054c681004616ac06f8399006201e424687af01523eb4065830b063a56840b0846d025a04c410f84a8805f00b4018802306d2021c328809f0ce25ba4310402d804608e40b28023005a037c1cc810b0cb6070c3ad8667016e0ba40e582130fee054c8e48241028d00b608c876f004600bc05a802d28ca075ca34825508ce11840a38131064a0a7404d812b140a0982016c0b30ce2008c06f80870ca203ac01686851a92185c6a2402d8ce2021c340895312aa49044398d411a8a33746bf80d70dc200b2075c023091a02cc33880b5010e19441018fad0cc61ebc3a180d10d16042466e876301da1a0494b947509c6035c2f185e9005a16f40d483ee81a319c44a9895512b2490448a897d1a8233743b187770aaa4a5c2cc872320f902ce01880870046037c23c96e90206021c118895512be21cc47b91cb096a060c20889ce805f021c1018023005e03ac05986810b5619c406880312ada021c3288023091a02a408389530d0a046c69c41078ce21dbc9208d4119ba1b8429740a981523eb433187af1e06178c2f486430b7a539c22640eb8d0216ac33880d10046037c043816901ae03ac6a28d7f10e625547f68d3881a3041c043402f865a51a401785c101a1041e3b782311ff227244fa861b1fe9010e66e84971a4100be196946528d219f403c80e70c7e191c2e0846108d204c4021802f2d55040e33880870462194434540eb82ce05a409681310206090425440e783ae07d2065c6630bce04442f140878046120401181070196021c01180df0472303c61f9263024219c429e80eb186d032e065815f010e039c0b7823524c61d8c090876a82df032c54080228197057c32780cb01d6312a0afc15f02cb027c011415f810e032c07384710ce2135460d40e78472008a065c0df004500b60af802d02c9021e0118087013e008c0838c3e810f008c04f8023020e042411c80df019600c460d8087091a3eb43b185848197193c0118239020e19c406f847102de039c0658c5303ae51a451d81210822306c96a86f111d9039e073947118a505be3278023020e19c406f803101ce1a1430b8c4e82d701a45eb41638d821ad2012d4f907e1007600e802480b7193c02d415780d22f9a0a0c34f24c5026e3f8809a825f08ccb634095812a007a095c7d10b7d04760bf83968233) (ReplayFast.packedGroup 6 0x126c01183672975009e003966b008e027c337868912be23dc01380b3021a011402ac007005a30cc0608d2c808b00b40038047013e038cb35866f0d12255443980b30d0216bc02a805f008a268c02e4045800e011c04f866f005a313c62585b50089017e003802d188603046a740558866027c01180132286106401f83650e6213aa01fc007005a2fe40608c76804f001ca7c8046800f00b402f80cf0276025404e80191786123c00385a3004e2f3c08688f5124a064c21d8bee804f033c09d80070b46017c016809d0026025433484a72ca2079c09b81350c2a1f7c5f781810c9a104416d4007819e017c01680130276025406f8ba5013a00645e18477091e129c337808317de1ebc0038bcf0da2124c0868387025e01ec476861b0c5618b45f188df09e20b8cb5a92d6800f0254247802d00be033c009813b01be2e9404e80191786020c5f78fad0e9e1d0c3d78e4d0f720c142f784ad00aa129c09392f9004e0a2401f90a5043a2f8c00389d1033a2e4c1c181cf048a0974151903b02465234816403f805a00645e1801312b2257c4be88f70ef219dc3af8b93007e093204ec02d00be033c09d80bc812b036c02f802d17d6193c067813b01960254345895f11ee00645e1810d179e004c04e844b174a10640798b9281b7017c01680cf0276036c5ed40df822611f43ad8352819f007406740d1957a2fca067c02d15da017e00985cd0045004e009805f013e00b45da409f804600bc27b405f802600b45da94f900be027c0208013005a2ed466e8c1b164a008c32884bb2aaa25541658ce880bf017c04fc013005a027c0688bb4813f19bc009801b005a2ed466e8cef00464754238864d097e48cc67480cf12a5017e009801b005a33bc0608c1a809f51745d240138026006c016805f009e2dfc328809f01be2f6c24a9555174a0ab45768a6f004a060c4248bf281bf200c04fc02d0026017c0278b7f00360e645f781b90312027c5ed849514dd027e41c8ef6809f006c011802f009e555424a84f70cde012c03d80e2809f027c00d94f9005e008c27b802d076e013a02fc01300360e6400b80bb008e008c27b866f01be125403d801709ee19bc05d805e81c700b45b08b050183030441440df8036004c06f8047817600b400b80cb16fe2fac5768095008d037e00b801b004613dc33794f9012d02ee01686510c9e312a04bc02d002e30fcb518651012d02ce337802d002e30fc6a296a30312185c05d4013805a004c06880b328562bb4291802d285602f60bb8bda816700b400980d10036005c06585a30cde2fac327871510062f6a009c01b005a02cc0098471018e2fbc32685188027006c1cc802d23aa004c5ed8c590d4650acb58940a8167006c00b80cb0b4619bc059802d0272005c06585a30cde1a2c4a99241017a005c06dc83909fd02f601680171a82177c5a440b3892a00b409c8017073201ec02f404b805a012a04fd555004501ee238842c80bf00b438a8b34805b00b402f807b005619fc255801b274e498c4a484372bb622940e7800f03d210fc05e95d880f700b4059801b086e0d5c0cb8231045e2ca202fc05f00f600ac00c843f017a027a03dc05f01b6017c31c807b00be00b43418023172e2b7404e8bbc80f7017c059802d17721a0c011405f803600b61ab80b300be00b49c680410812026a02fc07b00be036e31c801680bf017c03dc0db008201ec016835701be10240e48bb081bf10245bd40db805a19fc255963924c64e9c41696b108a501ee03d802d016601042048bd680f70d5c01680b316e6194457092630242267c03d8b9b01c62a045e9402d816600b40118399015312ac41696a7091a1a0ca8287cf0151017e340805e81a3496401140cf8aaa115c06740c7a3aa008a060c873077d020e32684710cde185c25f85b5085a04bc4aa845508ae116406388b5052a020c471969b05fa174c2a980c0819f11643c240cb80d2003c01140b38282006c418849f09060e64a8293e909ce4e9c93181f308021fb463987c32ded02a633f82ea813f576415740958cde2fca027cc3f009e3512043d453105232da029d2752ace1cf4a8287d527a2014c0c5867f0cce052c4078789095d01ee43785ac80f30494172858b0c6501d61608a050f861dfa033c2e508f2091417f88b3117e15fc5e5405d9aaa353433880fe80b30e1c20a87e0809f185c14840458c9a13943438955052a17542e983a9000a145c7ee4041805e009400d80410087005c31c8bc28083005c14f802a804b009433f85ef002e199c31c82b1105a559c93a86bf0ab6520451c85c2806f042c3ad848d029d009600b942b005e00dc0128b7f0ca212ec4aa88731052200c5f74025806e0e6400b802f0cce2f6c5bf80410c3605c40128be2808319bc017950b12be23dc0868bcf00b219dc5da813f172500963d78024806f0e642f7802f01be2dfc41c880303722fbc07d8ad2804b1264278953f020a05f42f1401da856005e00b849d0be2007401780170086006424e80871e79007600d8017004a0ed200bc037008a00bc021801900d204cc509863d0c8a0074423908f086e129c247942702c61a8c03380170081011601b8357003600dc059807501b500de0178043003201a402784a7026600dc5dc8b6f177a14dc5cb8369008a117c5e140378266129c0178069006e2f4c0b58b730cde)))) (q (q (ReplayFast.packedGroup 6 0x1c00983571a3500660038d1a80271a6c003801306ae33d2009c69b002600741ab922901ae509c0ca818328fe12b400c837f004603f40878241004a001c65e80ab1a610096a3584331f39008e003931f0ede16bc8834019800e116c8ea931f0ede16bc0038d591aba16d43298673024a00642e8401d86ae001caf4401b8a3a0262009c69b001f001c1ab8b6680131dbc0c740078026003c0038009046200b400e8b7e802f51fc35b40138012001c0078233010d003e0038009046608c4007802f005a2c12007c0230b9a001c0048233005e008c00784f3046200b43408b05164a49648ea8b610ede16bc30b8763234500260098025004e001c1018009157a01046f0809a8013004c0128027005600dc24e80410036046400b802d0906199c12488390d56002479e93f51026132435c87430fda01d45d889f51742019c5c74037953e005a015c025005a2f6a013c007045e080c9c68483093a009c41c8799100636949cf854710ba017a013c007045e2b6c08c8203271a127424188390d56200c2648adf03721cbc2218567051a0f22012d4f9000e00b40098203005e066a00ccd9d0aaa366c5c14013800e004c09d802d0032066ca7c8b7e8033004c00c813b02ed006609d802d17b6008c92c85cd018e003c6a28cdd1a82168c30b831300b5004e009802d003a011a009c02d160a05dc5a44007804a006400380130926009c23a8651013e19bc9194013800e009c328802500560064017856d013e19bc0168b3f0bda14546954007804e1944012802b0032004c173802f094e15b404f866f02b21214003802d1692034c2f695db1a825a8c345895512b221cc4389605030610fc3d895d90d8a0f4c0e78149011207e40e99671062a529404986412d9d009e012802b0032004c173802f0ada027c3378159090a001c0168c3f1866034c2f680bb0d16257c47b950908962fe4208825306ca03248eb83230f625afc2e44025804e00bc01280430025009e01b8803004d00de0128045013e19bc01180370ca2009c0129457007d01160168bc2807f00b459a8d07106655546894037800e00940168c26804f00b40128bc3000e012c012802d184e345c59a8023013e19bc30b950b0b6a25544398295004e02dc3ad87930ba6138c01b8a9f1a0d00de0ff858d2322116406b93030aa648e2013c007005a0094613809f0c2e542c4aa891510e6254c59a81171a2500562198014804b004c013849b090600940178017006e0dbc33388391006092442584c7102621742088793000e00fc02c8e8b171a20ac5c2403f96d23a2c5b54025804e20e40098483273e00940228803009e00fc27b805500d213343a1805c80b32e645c08059173d017e0dc8ad915ae1cbc2f0405d88f219440168ba515da2e4c070820e80ab00b407d404f8026009c2418839273e200c0228025000e15ec02793d909ee099c5b48f6716d5013e0658b7a808b0114013c027005e013c02080950ca200b45ed8bcf17e603bc47788732dda20a40c1884917dd013e009804100b9009e0128027009e19440168055013e13dc5ed8aed0da2025a02ac025004e013c328802d00aa2f6c57681710da202cc04b4055804a185c3378027009e11e432880130046034c08e80550cc61ebc2f38183016101563378007005a038c02a8d45092601ea027c007005a30cc5828c3f09262dfc003802d0046027c3378617189e555405d807a804f00b4013809f28e22fca013c025004e00b42f7866f0c2e186c02f8aed01f602cc027405f804a009c3288013005a008c219848d05ce0754345895312aa257c920887311ee16b4b7680d7030607e402f86672aaa1d6c1098d4f065602bc05c826a80bf10cc0ea86512dda060c0fc85ad01ae004c011807d05ce11e4016808327da35546a687af015e0294b6881cf01a9009e003802d16fe001c0168023013e123430b861b189e310c21987af1f5a1d5c3a8812725f20552012c027005e004c016802501a10176017802d11522fca023c02f16fd00560ea85890029009e0138803004e017c023805d0ca200b4059809d0da2021c04bc3371749021e0168aec80bb008c04f866f2a1625544af887311ee200c003802d2aaa025c0778d2b10662cfa023c05f004e021c05e80470ca200b457680c51749011e003801300ba011a05ec0b3037e00b43378aed28c22e92059c0072aaa011a043c01300be009c011842b0026008c328809f2a16255443996ed12be23dc4a992410cde001c0169555012e020c4d1812f08320e9c63a87af06ca4452041c007013e19bc04b8023002600b45ad82190cee2c2a02fc027005a001c02f8b7e80bb120c02e405f800e00b4346895f00be23dc619810d100630fa02fc023091a198c4ac897d0f5e3eb421982130e861d443be812728910176173836726961082013c007005a012c02e8471004e017c04f86d10106021c43988ef01de2f3a041c007005a03e4619405f88e2001c025866f00aa124c372402780ba12b40df8007005a009c041403f805a017a013c00701c601740138023016e070c00987e9025e075420c80bf007d0276003802d187e2d2408a8ca880bb001c02588ff004e017404f8095010f13dc04f8007009600b40438aec812b001c0168b7e80bb001c025802d0cde1a244aa88730ea60174041cb7f00bf03045f7405d953e008a022c4830026) (q (ReplayFast.packedGroup 6 0x7a027d031009215148198541205614ec81686ff009e4b1c14b80af1df6286c7af809900de02ca027c049206225bc9398098809b40c42f785f529ce3d7a024d031009e40b40499033207a01243fd9028809340c4027902d012640cc045902b0dce40f43f7903b000a013481790190e1601c41f08049126e09ec14b8aa7283239b47654049a062013c81680932066022c815903d0fde40ec2f980490b8a22ac939809a809f180c00289e9206e40c43889033013a40aca4d8775206900068188001012900d63f9903280030014055902b0a7e40c402785f51ebe029c032808920661bfc01a902905c20aac2029019018e25ac4b8877126b609dc00d80010066049473980a31d95031e818897f24ca40e201ac065206640c402785f51ebe029c0f68efb006a032414b80c70035032677d9033011240c420290191c0a163c063d35b12e225fc060c7ed2071013e05380ab205601940449031009e14fc060404fa07a141c3f7804e818740c4060d0330dfe0264059d2a1013d029e0539030815740c405385070112138c2a690310fd640e404bc5cb278248c404b40a98fde008a053c0bb207501de040803b206601dc81540a58056003a04cc51d0131028628e92d2812f147404b409f8a3a1432000c51d000100ee296803a813b14ac01d4091812200ea047c08f00750256293803a8127149401d408b8a3e00ea041c50b00750206298803a8043128c0104027804e24c2024c6e7009101f6443802e80ef1b9c1fb40758b4218bc2ce4069805600fa033c433088e4f7202ec023001d0166059800e80a7169c2d2800e805f00ac01740518a1200ea027c54f018200ea01fc045001d00be00780b3005e3884267835700f500b60168022805f003c01180b3288a53e4016c82d0059003e007802e80771a6c013803b007e01164168022802f01d403f81890125002e00581d70016005c32e9346802f014c00b802f008a2104028800b009e22041fc808124ba1adc76f8e3e802f002c1fc8081009e005c92e40538016210402280510a9e182402783f90102284c92e4051808a2104028937501810146034865d268e002a027c04500162104b40871f0e3a030433e860d0c7e19f434a8068808b002c1fc82bd008a19f40534045857a002c18f81ef008a07bc00585b9057a4bac356831f09da2104183901f01ee01dc0508504808b2af4061400ba86a210400580450a9e013c989803e809f0fe4040804f1b8a58fa027c841008a153c00584471d6601a2022c3f903de0af473c831f08822f14015400b90820fe428e80c1057a002a017c02f008a113c054402f805e5a9c022402f805e127441c84831e7a13241f5804f06f900be02c80ab00ce014404f802f09260174022951f105a027431c805280bb02ac04f806700b2020c6d68045092637749d39263105a13cc0e081212a0a49d433987c10ebe252c46a88c510a6181c8c180a50c72027202cc05d1c4236b402880671c4201146ee84f324c607fc33994b5105a022c6e883c3013a01642d79275012a192c3a185552bde16d46c293da80bb011402e94b50139017603386d700a1015602e807d08ea015202ec47108f20172021c043008207fc23880c68043091c1908020818f0384066401d8276007202cc059013a03a4028405981ca038402c40c58eaa0572060c4352bea14c4293918a817f16a400f40bda96e07ea027c36f0986008c222804e816320e40114073a3aa36b2036d22f10425002024c543009a4f32006d0030092003480582d3071215147fc400d817e3f4c0a8804900e63fbc0588faf054202f428e852b2bc21aec7f182c51eb64f7c47e8f9900da404438d83a527c2003205ec0731fde02f429d8ff8817b01cc7f780b11f5e02fc7e981510092578435d82c51eb6567c7cc40b18e3e0a4a039c0bf1fa60544024812100e60a5c1508a1b07123ebc75a8f5b0a3a58bc037900301620032039c6ff02a23fe40398f990daa400c29280bc80e705440398049058a286c1c491bf06363d6c801851d2022375c7f140bd817a1c9a05fc04903e2253205ec6d500e6012437f896b25a2400c9848f5b03d605d44d285931f5d01de15e8076800f001c98f401f800e007a05dc00714a502e600395128167001c1d940b1800e41ba057c00724cd02ae0038b3c814b001c591409f800e2d1a04ec00716b1026e003861e8133001c3114097800e189204ac00716bd024e0038bec811b001c6ae4087800e2f62041c007166501fe0038bc080fb001c682407b800e2fd203ac00716f901a60038be080cf001c58b405f800e2e4202ec0071879016e0038c5480b3001c6244055800e3092028c0071605013e0038aea8097001c6a54047800e3562022c00716cd010e0038cf48083001c65e403f800e354201dc00716a100de23d8e66805f001c5a38b3d08262cca016c00718aa08b46a5402b800e0142013c0070d360142012c007003a004c2d180250cd6009c83d8b66803b004c2d1801d0cea197c34b802528d2075ca32881f2d6211842ac9583021e01fc9c19332803b009400985a3003a51a2013c187098a20b40e891f8803b001ca1381952452004c2d1803b021e036499987f10039009600985a30576004c34f85a2803b076c03f86128027007421f81a3002617349aa93cb094e5a148fd4023800e036200ec0130b9a0232009c69b288a) (ReplayFast.packedGroup 5 0x487182a70532447484b8713007a1cca008c83700fa0bc45c380112a9e2e4a008c76121c5002e12280008007004c2d140018092376c81880011ebe01840059029002240cc170808100060f641ef901927fa40b42fa80c2800701246ed800b2052004481982ab206202040008f5f00c2000c00d885910be1dc4939928d013240642f785f5286a40b2001c0491bb600448199031010200047af8061000600e481580330bea01c2019d317013100460248ddb2062144c81d80bb205a013481880491bb6144c81d80bb205a002c01d902b26ea0b5c06e400b8092376c8188033010240cc3f980491bb640c40198081206600ec815800527ce39cc005902d13a63b2c09e80111df600047af903b23d600d414b82bf00da0f9c80c40358092376c8188033010240cc01d902b0016037481640338092376c005902d206200cc0088efb001640b48189033015e01bc8154011801640b40248ddb00023d7c8188011206602040028533205600e436983812032021438f803523d6026449e923f01421584033801e806b004481990310092376c005902d01020014299902b012e0302008c00b205a40c40248ddb00023d7c01a803b00ee001481586e70022015c2b59039069a4f3480c85c5220a03c481d91eb0f021c241f3809b05a21f2a01ac00b205a01246ed9031006714d4815809702d9002e0248ddb00023d7c0309031012a17d405d8099207624ec968809f0dfe00d2000c0491bb6013c8168001206200cc815803b0a92002c81980bb003e40ec2d280a900a5013e81880491bb600cc815803b001640cc026c539000900ce00590330092376c8188033001640cc29f8004806702549dc902c801701246ed90310e46002c14b8e0505561014814903b27a602ec816400b809e013400589710066018a005c04f001601246ed903101020134b0986cf206a15d4002400b8092376c81880810e461bfc38086fd205a406481d853300160b8420240338092376c0198e730aee0012031c94126b601246ed90310102018c80c8099003617bca1a80652059018e0248ddb20620204031801a809f01342b080491bb640c4040902b0112022c01c86d3258e48ac050404d8092376c81880810e460134815854d0112022c1ff8efb009e0e0480c404f80921c8c02782e127fa007c0ee9434811701246ed903101021c8c14b8e05055606b481440898e4601246ed90310102153437e8ebd207501360248ddb206202040268071a05a01be2998004809f07b400f404d8092376c000801e8093001402490310a8a14ec2a09033205a40ac0578efb00de013c2f985f5009a40ec7af9211143501be02480b50b4e))) (q (ReplayFast.packedGroup 4 0x9c00b80090242004c576807b003e13440008331106e2dfc2188ba5133e19545f7850126ba1ebc3ff87dd0189005e0048017094e00445ed801315da01ec33c801b004f08b411384e916fd006e00b807b0036158c5bf401b80222f6c23a8bcf0926006c258807d0da1006e0098aed0012048403d801f11e621c40a280e106622e9200bcbcf001204840098aed00222f6c5da801716fe006c5d2807b0662007a00dc22d03fe03844cf81450c56215419c4017802e004c576801117b62ed42498009024227bc00f91d50836143c3b78ba506fe4c2c6c48e0708e6361c7e088c1118e01e40a1808f01220f1c45a891b0716233430080750e921d1412780830159005e03d801f0b4a00445ed801315da143c3b7910706fe47545bf822d1ff100260098aed00222f6c00f8009174a47545bf822d00f6047c5da801315da143c2ee40098022004c57682f300f6047c5da837f0a1e0022009c0bf00f50046178807a80030044178801f002220dc19880010d320e0a008c00100fa007c015800f00fe017c0118839010e0e0c20c80b72aaa009c03987f7002e3bc2000c001001700ac007804500f5000600f807d106e0cc49ec82670002004417884490ae22f0c00f833100162e92008c00105e201f4224857117250006008801f106e4f6403e833104ce) (q (ReplayFast.packedGroup 3 0x11c00c8829011a00a43d795550b8e010400180370306002c00385e90b620be402888db002e0012005c7af2a7d00060348000800f1594035400380860062000c00100560174001800b03aa10cc00a946b23de07ec0fb881d000e00347e040038016103c0048031001e000c009822d1006012a005c00b0946075411194710056003c0088059003a10cc0ea81a7005601742e38011026e04d40ea801b0b020d247db8f530bea3eea00dc43303aa02f40104011802200ac0079471000600b200bcf4107524632009c02b007e016a008c02b0162003a004c00100d220bc00f400180f600445ed867900262bb400480170946) (ReplayFast.packedGroup 1 0x1a6c05280b10002011402540018012008c416813b005e0094009822d095a01540008023017212dc20188ef10e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41513 : (runProg 6 (evenMask 217) (s41513,get4 s41513 0) p41513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h40 h56 h63 h64 h79 h80 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 (R Z3102 u108 108) 124),(R (R Z7468 u80 80) u108 108),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4142,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1402,Z5093,Z1402,Z1402⟩,⟨Z2215,(R (R Z6821 u24 24) u40 40),Z2215,Z2215⟩⟩,⟨⟨(R u65 Z128 65),Z3418,(R Z7563 u64 64),(R u65 Z128 65)⟩,⟨Z969,Z4496,Z969,Z969⟩,⟨(R u93 Z1529 93),Z5425,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z6972 u24 24),Z2435,Z2435⟩⟩,⟨⟨Z284,Z3637,(R (R (R Z7660 u24 24) u40 40) u108 108),Z284⟩,⟨(R Z1118 u24 24),Z4762,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1761,Z5601,Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z7206,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3831,(R Z7758 u64 64),(R Z455 u77 77)⟩,⟨(R Z1252 u120 120),(R Z4937 u12 12),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1968,(R Z6371 u40 40),Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R Z7361 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3255,(R Z7494 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z768 79),(R Z4186 u63 63),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1440,Z5118,Z1440,Z1440⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6840 u40 40),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩⟩,⟨⟨Z173,Z3495,Z7585,Z173⟩,⟨Z998,Z4572,Z998,Z998⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z7029,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z300,Z3683,(R (R Z7681 u24 24) u64 64),Z300⟩,⟨Z1140,Z4819,Z1140,Z1140⟩,⟨Z1821,(R Z5662 u63 63),Z1821,Z1821⟩,⟨Z2626,(R Z7226 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z496,Z3868,(R (R Z7798 u40 40) u108 108),Z496⟩,⟨Z1318,(R Z4960 u12 12),Z1318,Z1318⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z6651 u64 64) u108 108),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7412 u80 80),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3318,Z7513,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4310 u63 63),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1456,Z5151,Z1456,Z1456⟩,⟨(R u109 Z2315 109),(R (R Z6862 u40 40) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z191,Z3538,(R Z7613 u108 108),Z191⟩,⟨Z1025,(R Z4671 u63 63),Z1025,Z1025⟩,⟨Z1647,Z5510,Z1647,Z1647⟩,⟨(R u113 Z2516 113),(R (R Z7075 u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z358,Z3730,(R Z7704 u64 64),Z358⟩,⟨(R Z1173 u24 24),Z4849,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1857,(R Z5724 u63 63),Z1857,Z1857⟩,⟨(R Z2731 u125 125),(R Z7257 u40 40),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z512,Z4031,Z7846,Z512⟩,⟨Z1348,(R Z4986 u12 12),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R Z6778 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z7430 u24 24) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,(R Z7538 u64 64),(R u1 Z90 1)⟩,⟨Z928,(R Z4420 u63 63),Z928,Z928⟩,⟨(R u93 Z1484 93),Z5353,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R Z6935 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z261,Z3591,(R Z7641 u24 24),Z261⟩,⟨Z1041,(R Z4740 u12 12),Z1041,Z1041⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5545,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7121 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3765,(R Z7733 u40 40),(R Z401 u80 80)⟩,⟨Z1199,(R Z4888 u63 63),Z1199,Z1199⟩,⟨Z1924,(R Z6025 u64 64),Z1924,Z1924⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7311,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4094 u12 12),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1369,(R Z5016 u12 12),Z1369,Z1369⟩,⟨Z2182,(R Z6798 u40 40),Z2182,Z2182⟩,⟨Z3038,(R Z7448 u80 80),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u126 Z3195 126),(R (R (R Z7473 u64 64) u80 80) u108 108),(R u1 Z10 1)⟩,⟨Z692,Z4148,Z692,Z692⟩,⟨Z1408,(R Z5101 u63 63),Z1408,Z1408⟩,⟨Z2233,(R Z6826 u24 24),Z2233,Z2233⟩⟩,⟨⟨Z141,Z3430,(R Z7569 u24 24),Z141⟩,⟨Z980,Z4520,Z980,Z980⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5432,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2458 u64 64),Z6983,(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨Z288,Z3644,(R (R Z7664 u24 24) u40 40),Z288⟩,⟨Z1124,Z4789,Z1124,Z1124⟩,⟨(R u39 Z1770 39),Z5608,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2590 49),Z7211,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3843,(R (R Z7769 u40 40) u108 108),Z478⟩,⟨(R u29 Z1266 29),(R Z4942 u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,(R Z6479 u24 24),Z1973,Z1973⟩,⟨(R u113 Z2927 113),Z7390,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3261 u125 125),(R Z7501 u24 24),(R u65 Z30 65)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4258,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨Z1444,Z5127,Z1444,Z1444⟩,⟨(R u45 Z2299 45),Z6846,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z178,Z3501,(R Z7590 u108 108),Z178⟩,⟨Z1005,Z4595,Z1005,Z1005⟩,⟨(R u93 Z1594 93),(R Z5463 u63 63),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2499 49),Z7040,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3707,Z7688,(R u39 Z319 39)⟩,⟨Z1145,Z4827,Z1145,Z1145⟩,⟨Z1828,Z5675,Z1828,Z1828⟩,⟨(R u124 Z2662 124),(R Z7235 u24 24),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z500,(R Z3974 u12 12),(R Z7810 u40 40),Z500⟩,⟨Z1327,(R Z4967 u12 12),Z1327,Z1327⟩,⟨Z2071,(R Z6724 u108 108),Z2071,Z2071⟩,⟨(R u126 Z2979 126),(R (R Z7416 u80 80) u108 108),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,Z7519,(R u65 Z63 65)⟩,⟨Z904,Z4334,Z904,Z904⟩,⟨Z1460,Z5160,Z1460,Z1460⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z6867 u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R u1 Z195 1),Z3543,(R (R Z7617 u64 64) u108 108),(R u1 Z195 1)⟩,⟨Z1029,(R Z4691 u63 63),Z1029,Z1029⟩,⟨(R Z1655 u80 80),(R Z5520 u63 63),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2520 113),(R Z7080 u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3737,(R Z7713 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1180,(R Z4858 u63 63),Z1180,Z1180⟩,⟨(R Z1866 u108 108),(R Z5742 u63 63),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2747 56),Z7285,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4048 u63 63),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1352,(R Z4995 u12 12),Z1352,Z1352⟩,⟨Z2147,(R Z6782 u80 80),Z2147,Z2147⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z7435 u80 80),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3376,(R Z7542 u40 40),(R u1 Z100 1)⟩,⟨Z932,Z4432,Z932,Z932⟩,⟨(R u93 Z1490 93),(R Z5372 u63 63),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z6940 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3596,(R (R Z7645 u24 24) u108 108),Z267⟩,⟨(R u93 Z1076 93),(R Z4745 u12 12),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1734,(R Z5558 u63 63),Z1734,Z1734⟩,⟨(R u113 Z2552 113),(R Z7152 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3774,Z7739,(R Z405 u80 80)⟩,⟨Z1230,(R Z4905 u12 12),Z1230,Z1230⟩,⟨(R Z1948 u40 40),(R (R Z6301 u24 24) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7320 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z562,(R Z4102 u12 12),Z562,Z562⟩,⟨Z1381,(R Z5024 u12 12),Z1381,Z1381⟩,⟨(R Z2186 u108 108),(R Z6806 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z7454 u80 80) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R Z3206 u125 125) 126),(R Z7483 u80 80),(R u1 Z18 1)⟩,⟨Z696,Z4163,Z696,Z696⟩,⟨Z1413,Z5105,Z1413,Z1413⟩,⟨(R Z2238 u108 108),Z6830,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z160,Z3455,(R Z7574 u24 24),Z160⟩,⟨Z985,Z4532,Z985,Z985⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨Z2469,(R Z6991 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z292,Z3651,(R (R Z7668 u24 24) u108 108),Z292⟩,⟨Z1131,Z4803,Z1131,Z1131⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z7215 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3850,(R Z7776 u108 108),(R Z483 u12 12)⟩,⟨(R u93 Z1287 93),(R Z4947 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1989 39),Z6533,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2942 u125 125),(R Z7402 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3294 126),(R (R Z7505 u24 24) u108 108),Z35⟩,⟨Z793,Z4270,Z793,Z793⟩,⟨(R u124 Z1448 124),Z5133,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2304 45),Z6850,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z183,Z3512,(R Z7598 u108 108),Z183⟩,⟨Z1017,Z4604,Z1017,Z1017⟩,⟨(R Z1627 u24 24),Z5476,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2508 113),Z7057,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3715,Z7695,(R u79 Z331 79)⟩,⟨Z1160,Z4832,Z1160,Z1160⟩,⟨Z1838,(R Z5701 u63 63),Z1838,Z1838⟩,⟨(R u124 Z2674 124),Z7239,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z504,Z3986,(R Z7819 u108 108),Z504⟩,⟨Z1335,(R Z4973 u12 12),Z1335,Z1335⟩,⟨(R (R Z2081 u103 103) u120 120),Z6751,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7421 u80 80),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3333,(R Z7523 u40 40),(R u65 Z67 65)⟩,⟨Z908,(R Z4366 u63 63),Z908,Z908⟩,⟨(R u29 Z1472 29),Z5178,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),Z6878,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,Z7630,(R u65 Z232 65)⟩,⟨Z1033,(R Z4707 u63 63),Z1033,Z1033⟩,⟨Z1659,(R Z5531 u63 63),Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z7095 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z385,Z3756,(R (R Z7717 u64 64) u108 108),Z385⟩,⟨Z1186,Z4863,Z1186,Z1186⟩,⟨(R Z1870 u108 108),(R Z5782 u63 63),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2769 126),(R Z7294 u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z542,(R Z4058 u12 12),Z542,Z542⟩,⟨Z1356,(R Z5002 u12 12),Z1356,Z1356⟩,⟨Z2156,(R Z6787 u80 80),Z2156,Z2156⟩,⟨(R u124 Z3028 124),(R Z7439 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,(R Z7547 u108 108),(R u1 Z104 1)⟩,⟨Z941,Z4452,Z941,Z941⟩,⟨(R u29 Z1501 29),(R Z5381 u63 63),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6945 u64 64) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z272,Z3616,(R Z7650 u24 24),Z272⟩,⟨Z1091,Z4753,Z1091,Z1091⟩,⟨Z1749,Z5572,Z1749,Z1749⟩,⟨(R u113 Z2556 113),(R Z7191 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3799,(R Z7743 u40 40),(R u1 Z421 1)⟩,⟨Z1238,(R Z4909 u12 12),Z1238,Z1238⟩,⟨Z1960,(R (R Z6319 u40 40) u80 80),Z1960,Z1960⟩,⟨(R (R Z2838 u103 103) u120 120),Z7330,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z605,(R (R Z4118 u12 12) u63 63),Z605,Z605⟩,⟨Z1389,(R Z5042 u12 12),Z1389,Z1389⟩,⟨Z2191,(R Z6811 u108 108),Z2191,Z2191⟩,⟨(R u124 Z3085 124),(R Z7459 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3242,(R Z7489 u24 24),(R u65 Z22 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4168,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1424,Z5110,Z1424,Z1424⟩,⟨Z2244,Z6836,Z2244,Z2244⟩⟩,⟨⟨(R Z165 u12 12),Z3488,Z7578,(R Z165 u12 12)⟩,⟨Z991,(R Z4551 u63 63),Z991,Z991⟩,⟨(R u93 Z1580 93),Z5448,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),(R Z7013 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z296,Z3675,(R (R (R Z7672 u24 24) u64 64) u108 108),Z296⟩,⟨Z1135,(R Z4812 u63 63),Z1135,Z1135⟩,⟨Z1815,(R Z5642 u63 63),Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z7220 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z489,Z3856,(R Z7786 u64 64),Z489⟩,⟨Z1307,(R Z4954 u12 12),Z1307,Z1307⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6599 u64 64),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7407 u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R u124 Z3303 124) 126),(R Z7509 u24 24),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4293,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1452 124),Z5141,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2310 45),(R Z6855 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z187,Z3531,(R Z7604 u64 64),Z187⟩,⟨Z1021,Z4652,Z1021,Z1021⟩,⟨(R (R Z1631 u24 24) u64 64),Z5494,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7071 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3721,Z7700,(R Z349 u103 103)⟩,⟨(R Z1169 u24 24),Z4842,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1850,(R Z5716 u63 63),Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z7245,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,Z4012,(R Z7830 u108 108),Z508⟩,⟨Z1343,(R Z4980 u12 12),Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R Z6757 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2989 126),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3351,(R Z7531 u40 40),(R u65 Z71 65)⟩,⟨Z923,Z4395,Z923,Z923⟩,⟨(R u29 Z1476 29),Z5322,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R Z6902 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z249,Z3582,(R (R Z7636 u24 24) u108 108),Z249⟩,⟨Z1037,(R Z4736 u12 12),Z1037,Z1037⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7111 u24 24) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z392,Z3761,Z7728,Z392⟩,⟨Z1195,Z4871,Z1195,Z1195⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5810 u63 63),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2779,(R (R Z7300 u80 80) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z546,(R Z4074 u12 12),Z546,Z546⟩,⟨Z1360,(R Z5007 u12 12),Z1360,Z1360⟩,⟨Z2170,Z6793,Z2170,Z2170⟩,⟨(R u124 Z3032 124),(R (R Z7443 u64 64) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3410,(R (R Z7551 u64 64) u108 108),(R u65 Z118 65)⟩,⟨Z960,Z4487,Z960,Z960⟩,⟨(R u29 Z1506 29),Z5403,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6954,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z277,Z3620,(R Z7654 u24 24),Z277⟩,⟨Z1112,Z4757,Z1112,Z1112⟩,⟨Z1755,Z5593,Z1755,Z1755⟩,⟨Z2575,Z7202,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R Z7750 u108 108),(R u65 Z441 65)⟩,⟨Z1248,(R Z4914 u12 12),Z1248,Z1248⟩,⟨Z1964,(R Z6341 u80 80),Z1964,Z1964⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7341 u24 24),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z615 u108 108),Z4130,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1394,(R Z5087 u63 63),Z1394,Z1394⟩,⟨Z2209,(R Z6817 u64 64),Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R (R Z7464 u40 40) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 (R Z3103 u108 108) 124),(R (R Z7470 u80 80) u108 108),(R u1 Z5 1)⟩,⟨Z671,Z4143,Z671,Z671⟩,⟨Z1403,Z5095,Z1403,Z1403⟩,⟨Z2229,(R (R Z6822 u24 24) u108 108),Z2229,Z2229⟩⟩,⟨⟨(R u65 Z129 65),Z3420,Z7564,(R u65 Z129 65)⟩,⟨Z970,(R Z4510 u63 63),Z970,Z970⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5426,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2442,(R Z6973 u24 24),Z2442,Z2442⟩⟩,⟨⟨Z285,Z3639,(R (R Z7661 u24 24) u40 40),Z285⟩,⟨(R Z1119 u24 24),Z4763,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z7207 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z3832,Z7761,Z459⟩,⟨(R Z1253 u120 120),(R Z4939 u12 12),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1969,Z6387,Z1969,Z1969⟩,⟨(R u49 Z2901 49),(R Z7369 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3258 u125 125),Z7497,(R u65 Z27 65)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4187 u63 63),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1441,Z5120,Z1441,Z1441⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6841 u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩⟩,⟨⟨Z175,Z3496,Z7586,Z175⟩,⟨Z999,(R Z4586 u63 63),Z999,Z999⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5457,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2493 49),(R Z7030 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u39 Z307 39),Z3684,(R Z7685 u24 24),(R u39 Z307 39)⟩,⟨Z1142,Z4821,Z1142,Z1142⟩,⟨Z1822,(R Z5671 u63 63),Z1822,Z1822⟩,⟨Z2628,(R Z7227 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z497,Z3875,(R (R Z7799 u40 40) u108 108),Z497⟩,⟨Z1321,(R Z4961 u12 12),Z1321,Z1321⟩,⟨(R u39 Z2003 39),Z6681,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u124 Z2975 124),(R Z7413 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3319,(R Z7514 u40 40),(R u1 Z44 1)⟩,⟨Z883,Z4314,Z883,Z883⟩,⟨(R u124 Z1457 124),(R Z5156 u63 63),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2318 109),(R Z6863 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z192,Z3539,(R Z7614 u108 108),Z192⟩,⟨Z1026,(R Z4672 u63 63),Z1026,Z1026⟩,⟨Z1650,Z5511,Z1650,Z1650⟩,⟨(R u113 Z2517 113),(R Z7076 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z364,Z3732,(R (R Z7705 u40 40) u108 108),Z364⟩,⟨Z1175,Z4852,Z1175,Z1175⟩,⟨Z1860,Z5732,Z1860,Z1860⟩,⟨Z2734,(R (R Z7271 u40 40) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z528,Z4032,(R Z7847 u64 64),Z528⟩,⟨Z1349,(R (R Z4990 u12 12) u63 63),Z1349,Z1349⟩,⟨Z2133,(R Z6779 u80 80),Z2133,Z2133⟩,⟨Z3015,(R (R Z7431 u24 24) u80 80),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R (R Z7539 u40 40) u108 108),(R u1 Z91 1)⟩,⟨Z929,Z4422,Z929,Z929⟩,⟨(R u93 Z1485 93),Z5358,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6937 u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z262,Z3593,(R (R Z7642 u24 24) u64 64),Z262⟩,⟨Z1042,(R Z4741 u12 12),Z1042,Z1042⟩,⟨Z1712,Z5546,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z7126,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z402,Z3767,(R Z7734 u108 108),Z402⟩,⟨Z1200,Z4889,Z1200,Z1200⟩,⟨Z1943,(R Z6027 u64 64),Z1943,Z1943⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7312 u40 40),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4095 u12 12),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1370,(R (R Z5020 u12 12) u63 63),Z1370,Z1370⟩,⟨(R Z2183 u108 108),(R Z6799 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3043,(R Z7449 u80 80),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u126 Z3199 126),(R Z7475 u80 80),(R u1 Z11 1)⟩,⟨Z693,Z4152,Z693,Z693⟩,⟨Z1409,Z5102,Z1409,Z1409⟩,⟨Z2235,(R Z6827 u24 24),Z2235,Z2235⟩⟩,⟨⟨Z147,Z3451,(R (R Z7570 u24 24) u40 40),Z147⟩,⟨Z981,Z4527,Z981,Z981⟩,⟨(R u93 Z1534 93),Z5433,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6984 u40 40),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩⟩,⟨⟨Z289,Z3645,(R (R Z7665 u24 24) u40 40),Z289⟩,⟨Z1125,(R Z4798 u63 63),Z1125,Z1125⟩,⟨(R u39 Z1771 39),Z5610,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2591 49),Z7212,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3847,(R Z7770 u40 40),(R Z480 u12 12)⟩,⟨(R u29 Z1267 29),(R Z4943 u12 12),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,(R (R Z6489 u24 24) u64 64),Z1974,Z1974⟩,⟨(R u113 Z2928 113),(R Z7398 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3263 u125 125),(R Z7502 u24 24),(R u65 Z31 65)⟩,⟨(R u79 (R Z776 u77 77) 79),Z4261,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1445,Z5129,Z1445,Z1445⟩,⟨(R u45 Z2300 45),(R Z6847 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z180,Z3503,Z7594,Z180⟩,⟨Z1009,Z4596,Z1009,Z1009⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5467,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2505 49),Z7042,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3708,(R Z7689 u40 40),(R Z321 u15 15)⟩,⟨Z1146,Z4828,Z1146,Z1146⟩,⟨Z1832,(R Z5679 u63 63),Z1832,Z1832⟩,⟨(R u124 Z2663 124),(R Z7236 u24 24),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z501,Z3978,(R (R Z7811 u40 40) u64 64),Z501⟩,⟨Z1328,(R Z4968 u12 12),Z1328,Z1328⟩,⟨(R (R Z2077 u103 103) u120 120),Z6729,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2982,(R Z7417 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,Z7520,(R u65 Z64 65)⟩,⟨Z905,Z4350,Z905,Z905⟩,⟨(R u29 Z1468 29),(R Z5164 u63 63),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R (R Z6868 u64 64) u108 108),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z221 65),Z3564,Z7625,(R u65 Z221 65)⟩,⟨Z1030,(R Z4692 u63 63),Z1030,Z1030⟩,⟨(R Z1656 u80 80),Z5525,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2521 113),(R Z7083 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z380,Z3738,(R Z7714 u108 108),Z380⟩,⟨Z1181,Z4859,Z1181,Z1181⟩,⟨Z1867,(R Z5746 u63 63),Z1867,Z1867⟩,⟨(R u56 Z2750 56),Z7288,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4050 u12 12),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨Z1353,(R Z4996 u12 12),Z1353,Z1353⟩,⟨Z2150,(R Z6784 u80 80),Z2150,Z2150⟩,⟨(R Z3023 u60 60),(R (R Z7436 u40 40) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,(R Z7543 u40 40),(R u1 Z101 1)⟩,⟨Z933,Z4443,Z933,Z933⟩,⟨(R u93 Z1493 93),Z5373,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6942 u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z268,Z3613,(R Z7646 u24 24),Z268⟩,⟨(R u93 Z1077 93),(R Z4746 u12 12),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z7165,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3793,(R Z7740 u64 64),Z406⟩,⟨Z1232,(R Z4906 u12 12),Z1232,Z1232⟩,⟨Z1951,(R (R Z6303 u24 24) u80 80),Z1951,Z1951⟩,⟨(R Z2835 u120 120),Z7323,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z593,(R Z4103 u12 12),Z593,Z593⟩,⟨Z1382,(R (R Z5028 u12 12) u63 63),Z1382,Z1382⟩,⟨Z2187,Z6807,Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R Z7455 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u126 (R Z3207 u125 125) 126),(R Z7484 u80 80),(R u65 Z19 65)⟩,⟨Z714,Z4164,Z714,Z714⟩,⟨Z1414,Z5106,Z1414,Z1414⟩,⟨(R Z2239 u108 108),(R Z6831 u40 40),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R Z162 u12 12),Z3456,(R Z7575 u24 24),(R Z162 u12 12)⟩,⟨Z986,Z4534,Z986,Z986⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2475,Z6996,Z2475,Z2475⟩⟩,⟨⟨Z293,Z3671,(R (R Z7669 u24 24) u108 108),Z293⟩,⟨Z1132,Z4806,Z1132,Z1132⟩,⟨(R Z1812 u103 103),(R Z5624 u63 63),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z7216,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3852,(R Z7779 u108 108),(R Z485 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z4951 u12 12) u63 63),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1990 39),Z6535,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2946,(R (R Z7403 u40 40) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3296 124),(R Z7506 u24 24),(R u1 Z36 1)⟩,⟨Z797,Z4275,Z797,Z797⟩,⟨(R u124 Z1449 124),(R Z5137 u63 63),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2305 45),Z6852,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z184,Z3527,Z7601,Z184⟩,⟨Z1018,(R Z4618 u63 63),Z1018,Z1018⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5480 u63 63),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7068 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3716,(R Z7696 u64 64),(R u79 Z334 79)⟩,⟨Z1161,Z4833,Z1161,Z1161⟩,⟨Z1845,Z5708,Z1845,Z1845⟩,⟨(R Z2677 u120 120),(R Z7241 u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z505,Z4002,(R (R Z7822 u64 64) u108 108),Z505⟩,⟨Z1336,(R Z4974 u12 12),Z1336,Z1336⟩,⟨(R Z2082 u120 120),(R Z6752 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z2986 124),(R (R Z7423 u24 24) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3335,(R Z7524 u108 108),(R u65 Z68 65)⟩,⟨Z920,(R Z4368 u63 63),Z920,Z920⟩,⟨(R u29 Z1473 29),(R Z5182 u63 63),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z6880 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,(R Z7633 u24 24),(R u65 Z233 65)⟩,⟨Z1034,(R Z4708 u63 63),Z1034,Z1034⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5532,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z7096,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z386,Z3758,Z7725,Z386⟩,⟨Z1190,(R Z4867 u63 63),Z1190,Z1190⟩,⟨Z1871,Z5797,Z1871,Z1871⟩,⟨Z2770,(R (R Z7295 u24 24) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z543 79),(R Z4060 u12 12),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1357,(R Z5003 u12 12),Z1357,Z1357⟩,⟨Z2157,(R Z6789 u80 80),Z2157,Z2157⟩,⟨(R u124 Z3029 124),(R Z7440 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,(R Z7548 u108 108),(R u65 Z115 65)⟩,⟨Z957,(R Z4466 u63 63),Z957,Z957⟩,⟨(R u29 Z1502 29),Z5385,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6947 u24 24),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z273,Z3617,(R (R Z7651 u24 24) u64 64),Z273⟩,⟨Z1095,Z4754,Z1095,Z1095⟩,⟨Z1750,(R Z5576 u63 63),Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R (R Z7194 u40 40) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z429,Z3800,(R (R Z7747 u40 40) u64 64),Z429⟩,⟨Z1239,(R Z4910 u12 12),Z1239,Z1239⟩,⟨Z1961,(R (R Z6321 u80 80) u108 108),Z1961,Z1961⟩,⟨(R Z2839 u103 103),(R Z7332 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4119 u12 12) u63 63),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1390,(R (R Z5046 u12 12) u63 63),Z1390,Z1390⟩,⟨Z2197,Z6814,Z2197,Z2197⟩,⟨(R u124 Z3087 124),(R (R Z7460 u64 64) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3243,Z7491,(R u65 Z23 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4170,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5114 u63 63),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2247,Z6837,Z2247,Z2247⟩⟩,⟨⟨(R Z166 u12 12),Z3489,Z7579,(R Z166 u12 12)⟩,⟨Z992,(R Z4552 u63 63),Z992,Z992⟩,⟨(R u93 Z1581 93),Z5449,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7015 u40 40) u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z297,Z3677,(R Z7675 u24 24),Z297⟩,⟨Z1136,Z4813,Z1136,Z1136⟩,⟨(R Z1817 u103 103),(R Z5646 u63 63),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z7223,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z491,Z3857,Z7789,Z491⟩,⟨Z1309,(R Z4955 u12 12),Z1309,Z1309⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6613 u40 40),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R Z2970 u60 60),(R Z7409 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 Z3306 126),(R Z7510 u24 24),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4294,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1453,Z5142,Z1453,Z1453⟩,⟨(R u45 Z2312 45),(R (R Z6856 u40 40) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z188,Z3533,(R Z7608 u40 40),Z188⟩,⟨Z1022,Z4655,Z1022,Z1022⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5498 u63 63),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7072 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,Z3725,Z7701,Z353⟩,⟨(R Z1170 u24 24),Z4843,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1851,Z5718,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,Z4015,(R (R Z7831 u64 64) u108 108),Z509⟩,⟨Z1344,(R Z4981 u12 12),Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6761,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u126 Z2990 126),(R (R (R Z7427 u24 24) u80 80) u108 108),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨Z87,Z3352,(R Z7532 u108 108),Z87⟩,⟨Z924,Z4403,Z924,Z924⟩,⟨(R u29 Z1477 29),Z5335,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z6932 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z255,Z3585,(R Z7637 u24 24),Z255⟩,⟨Z1038,(R Z4737 u12 12),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5537,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R Z7112 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z3762,(R Z7729 u64 64),Z395⟩,⟨Z1196,(R Z4875 u63 63),Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R Z5842 u63 63),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2780 126),(R Z7303 u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z547,(R Z4078 u12 12),Z547,Z547⟩,⟨Z1362,(R (R Z5011 u12 12) u63 63),Z1362,Z1362⟩,⟨Z2171,(R Z6794 u24 24),Z2171,Z2171⟩,⟨(R u124 Z3033 124),(R Z7444 u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,Z7559,(R u65 Z125 65)⟩,⟨Z962,Z4488,Z962,Z962⟩,⟨(R u29 Z1508 29),(R Z5411 u63 63),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),(R Z6964 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3632,(R Z7657 u24 24),Z281⟩,⟨Z1114,Z4758,Z1114,Z1114⟩,⟨Z1756,(R Z5597 u63 63),Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z7203 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3827,(R Z7751 u108 108),(R u65 Z446 65)⟩,⟨(R Z1249 u120 120),(R Z4915 u12 12),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1965,(R Z6343 u80 80),Z1965,Z1965⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R Z7342 u24 24) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4134,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1395,Z5089,Z1395,Z1395⟩,⟨Z2210,(R Z6818 u24 24),Z2210,Z2210⟩,⟨(R u124 Z3096 124),(R (R Z7465 u40 40) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 (R Z3104 u108 108) 124),(R (R Z7471 u80 80) u108 108),(R u1 Z7 1)⟩,⟨Z682,Z4146,Z682,Z682⟩,⟨Z1406,Z5096,Z1406,Z1406⟩,⟨Z2230,(R Z6823 u24 24),Z2230,Z2230⟩⟩,⟨⟨(R u65 Z130 65),Z3422,(R Z7567 u24 24),(R u65 Z130 65)⟩,⟨Z971,(R Z4512 u63 63),Z971,Z971⟩,⟨(R u93 Z1531 93),(R Z5430 u63 63),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6974 u24 24) u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z286,Z3641,(R (R Z7662 u24 24) u40 40),Z286⟩,⟨(R Z1121 u24 24),(R Z4767 u63 63),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨(R u49 Z2588 49),(R Z7208 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z465,Z3841,(R Z7762 u64 64),Z465⟩,⟨Z1254,(R Z4940 u12 12),Z1254,Z1254⟩,⟨Z1971,(R (R Z6463 u24 24) u40 40),Z1971,Z1971⟩,⟨Z2916,(R (R Z7376 u40 40) u64 64),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3259 u125 125),Z7498,(R u65 Z28 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4188 u63 63),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1442,Z5122,Z1442,Z1442⟩,⟨(R (R Z2268 u12 12) u60 60),Z6842,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩⟩,⟨⟨Z176,Z3498,(R Z7587 u64 64),Z176⟩,⟨Z1003,(R Z4587 u63 63),Z1003,Z1003⟩,⟨(R u93 Z1592 93),Z5458,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2494 49),(R Z7033 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3686,(R (R Z7686 u24 24) u64 64),(R u39 Z310 39)⟩,⟨Z1143,(R Z4825 u63 63),Z1143,Z1143⟩,⟨Z1826,Z5673,Z1826,Z1826⟩,⟨(R u56 Z2647 56),(R (R Z7231 u24 24) u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z498,Z3881,(R (R Z7800 u40 40) u108 108),Z498⟩,⟨Z1322,(R (R Z4965 u12 12) u63 63),Z1322,Z1322⟩,⟨Z2067,Z6683,Z2067,Z2067⟩,⟨(R u124 Z2976 124),(R Z7414 u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,(R Z7515 u108 108),(R u1 Z45 1)⟩,⟨Z894,Z4322,Z894,Z894⟩,⟨(R u124 Z1458 124),Z5158,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),(R Z6865 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z193,Z3540,(R Z7615 u108 108),Z193⟩,⟨Z1027,Z4675,Z1027,Z1027⟩,⟨(R Z1653 u80 80),Z5515,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),(R Z7077 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3733,(R Z7710 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1177,Z4853,Z1177,Z1177⟩,⟨Z1863,(R Z5737 u63 63),Z1863,Z1863⟩,⟨(R u56 Z2738 56),(R Z7272 u108 108),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4046 u63 63),(R Z7848 u64 64),(R (R Z533 u12 12) u15 15)⟩,⟨Z1350,(R Z4992 u12 12),Z1350,Z1350⟩,⟨Z2136,(R Z6780 u80 80),Z2136,Z2136⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7432 u24 24) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3373,(R Z7540 u40 40),(R u1 Z92 1)⟩,⟨Z930,Z4426,Z930,Z930⟩,⟨(R u93 Z1486 93),Z5363,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R Z6938 u40 40) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z263,Z3594,(R Z7643 u24 24),Z263⟩,⟨(R u29 Z1044 29),(R Z4742 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1723,(R Z5550 u63 63),Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z7127 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3771,Z7735,(R Z403 u80 80)⟩,⟨Z1228,(R Z4893 u63 63),Z1228,Z1228⟩,⟨(R Z1945 u40 40),(R Z6055 u24 24),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2828,(R Z7313 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u79 Z556 79),(R Z4096 u12 12),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1374,(R Z5022 u12 12),Z1374,Z1374⟩,⟨(R Z2184 u108 108),Z6804,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,(R Z7451 u80 80),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u126 Z3202 126),(R Z7477 u80 80),(R u1 Z12 1)⟩,⟨Z694,Z4154,Z694,Z694⟩,⟨Z1410,Z5103,Z1410,Z1410⟩,⟨(R Z2236 u108 108),(R (R Z6828 u24 24) u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z148,Z3452,(R (R Z7571 u24 24) u108 108),Z148⟩,⟨Z983,Z4528,Z983,Z983⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5434,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2460 u40 40) u64 64),Z6988,(R (R Z2460 u40 40) u64 64),(R (R Z2460 u40 40) u64 64)⟩⟩,⟨⟨Z290,Z3647,(R (R (R Z7666 u24 24) u40 40) u64 64),Z290⟩,⟨Z1127,Z4799,Z1127,Z1127⟩,⟨Z1789,Z5611,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z7213,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3848,(R Z7773 u40 40),(R Z481 u12 12)⟩,⟨(R u93 Z1281 93),(R Z4945 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z6491 u24 24) u64 64),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R (R Z7399 u24 24) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R u124 Z3291 124) 126),(R Z7503 u24 24),(R u65 Z32 65)⟩,⟨Z791,Z4262,Z791,Z791⟩,⟨(R u124 Z1446 124),Z5131,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2301 45),(R Z6848 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z181,Z3505,(R Z7596 u64 64),Z181⟩,⟨(R Z1010 u24 24),Z4602,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1606,(R Z5472 u63 63),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z7051,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3710,(R Z7690 u108 108),(R u79 Z328 79)⟩,⟨Z1147,Z4829,Z1147,Z1147⟩,⟨Z1833,(R Z5692 u63 63),Z1833,Z1833⟩,⟨(R u124 Z2668 124),(R (R Z7237 u24 24) u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z502,Z3979,(R (R Z7814 u40 40) u64 64),Z502⟩,⟨Z1329,(R Z4969 u12 12),Z1329,Z1329⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6730 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7418 u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R Z7521 u64 64),(R u65 Z65 65)⟩,⟨Z906,Z4351,Z906,Z906⟩,⟨(R u29 Z1470 29),Z5173,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2330 45),Z6876,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3566,Z7628,(R u65 Z226 65)⟩,⟨Z1031,(R Z4705 u63 63),Z1031,Z1031⟩,⟨(R Z1657 u80 80),Z5526,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2522,(R Z7087 u40 40),Z2522,Z2522⟩⟩,⟨⟨Z382,Z3739,(R Z7715 u108 108),Z382⟩,⟨Z1182,Z4861,Z1182,Z1182⟩,⟨(R Z1868 u108 108),(R Z5760 u63 63),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2759 u62 62),Z7290,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4051 u12 12),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1354,(R Z4997 u12 12),Z1354,Z1354⟩,⟨Z2151,(R (R Z6785 u40 40) u80 80),Z2151,Z2151⟩,⟨(R (R Z3024 u60 60) u63 63),(R (R Z7437 u80 80) u108 108),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3386,(R Z7544 u40 40),(R u1 Z102 1)⟩,⟨Z934,Z4448,Z934,Z934⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5375,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2382,(R Z6943 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z269,Z3614,(R Z7647 u24 24),Z269⟩,⟨(R u93 Z1082 93),(R (R Z4750 u12 12) u63 63),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,Z5567,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z7170,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R (R Z7741 u40 40) u108 108),(R u1 Z408 1)⟩,⟨Z1233,(R Z4907 u12 12),Z1233,Z1233⟩,⟨Z1956,(R Z6307 u80 80),Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7325 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z594,(R Z4104 u12 12),Z594,Z594⟩,⟨Z1383,(R Z5037 u12 12),Z1383,Z1383⟩,⟨(R Z2188 u108 108),Z6808,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7456 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R Z3208 u125 125) 126),(R Z7486 u80 80),(R u65 Z20 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4166,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1415,Z5108,Z1415,Z1415⟩,⟨(R Z2240 u108 108),(R Z6832 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R Z163 u12 12),Z3458,(R Z7576 u24 24),(R Z163 u12 12)⟩,⟨Z988,Z4536,Z988,Z988⟩,⟨(R u29 Z1555 29),(R Z5442 u63 63),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7008 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z294,Z3672,(R (R Z7670 u24 24) u108 108),Z294⟩,⟨Z1133,Z4807,Z1133,Z1133⟩,⟨(R Z1813 u103 103),Z5633,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z7217,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z486,Z3854,(R Z7780 u108 108),Z486⟩,⟨(R u93 Z1293 93),(R Z4952 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1993 39),(R Z6537 u40 40),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7404 u80 80) u108 108),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3297 124),(R Z7507 u24 24),(R u1 Z37 1)⟩,⟨(R (R Z798 u12 12) u15 15),Z4288,(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,⟨Z1450,Z5138,Z1450,Z1450⟩,⟨(R u45 Z2307 45),Z6853,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z185,Z3528,Z7602,Z185⟩,⟨Z1019,(R Z4619 u63 63),Z1019,Z1019⟩,⟨(R Z1629 u64 64),Z5489,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2510 113),(R Z7069 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3718,(R Z7697 u40 40),(R u79 Z340 79)⟩,⟨Z1165,(R Z4837 u63 63),Z1165,Z1165⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z7243,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,Z4006,(R Z7825 u108 108),Z506⟩,⟨Z1341,(R (R Z4978 u12 12) u63 63),Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z6753,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R (R Z7424 u24 24) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,Z7526,(R u65 Z69 65)⟩,⟨Z921,Z4378,Z921,Z921⟩,⟨(R u29 Z1474 29),(R Z5186 u63 63),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z6881,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3577,(R Z7634 u24 24),(R Z244 u77 77)⟩,⟨Z1035,(R Z4733 u12 12),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5533,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7100 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z389,Z3759,(R Z7726 u64 64),Z389⟩,⟨Z1193,Z4869,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5801 u63 63),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u126 Z2777 126),(R Z7298 u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4062 u12 12),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1358,(R Z5005 u12 12),Z1358,Z1358⟩,⟨Z2158,(R Z6791 u80 80),Z2158,Z2158⟩,⟨(R u124 Z3030 124),(R Z7441 u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,(R Z7549 u108 108),(R u65 Z116 65)⟩,⟨Z958,(R Z4468 u63 63),Z958,Z958⟩,⟨(R u29 Z1503 29),(R Z5389 u63 63),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6950,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z275,Z3618,(R (R Z7652 u24 24) u40 40),Z275⟩,⟨Z1101,Z4755,Z1101,Z1101⟩,⟨Z1751,(R Z5580 u63 63),Z1751,Z1751⟩,⟨(R u113 Z2558 113),(R Z7200 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R Z7748 u108 108),(R u65 Z434 65)⟩,⟨Z1241,(R Z4911 u12 12),Z1241,Z1241⟩,⟨Z1962,(R (R Z6323 u80 80) u108 108),Z1962,Z1962⟩,⟨(R u56 Z2841 56),(R (R Z7335 u24 24) u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4120 u12 12) u63 63),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1391,(R (R Z5050 u12 12) u63 63),Z1391,Z1391⟩,⟨Z2198,Z6815,Z2198,Z2198⟩,⟨(R u124 Z3089 124),(R (R (R Z7461 u40 40) u80 80) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3245,Z7492,(R u65 Z24 65)⟩,⟨(R Z722 u77 77),Z4171,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5115,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2253,(R Z6838 u64 64),Z2253,Z2253⟩⟩,⟨⟨(R Z167 u12 12),Z3491,(R Z7581 u108 108),(R Z167 u12 12)⟩,⟨Z993,Z4564,Z993,Z993⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5453 u63 63),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7016 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z298,Z3679,(R (R Z7677 u24 24) u64 64),Z298⟩,⟨Z1137,Z4815,Z1137,Z1137⟩,⟨Z1818,Z5654,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z7224,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z492,Z3861,(R Z7795 u64 64),Z492⟩,⟨Z1315,(R Z4957 u12 12),Z1315,Z1315⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z6615 u40 40),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R Z2971 u62 62),(R (R Z7410 u64 64) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3309 124),(R (R Z7511 u24 24) u64 64),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4295,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1454 124),Z5143,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2313 109),(R Z6857 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z189,Z3534,(R (R Z7611 u40 40) u64 64),Z189⟩,⟨Z1023,Z4656,Z1023,Z1023⟩,⟨Z1637,(R Z5502 u63 63),Z1637,Z1637⟩,⟨(R u113 Z2514 113),(R Z7073 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z354,Z3726,Z7702,Z354⟩,⟨(R Z1171 u24 24),Z4844,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1854,Z5719,Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R Z7247 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,Z4023,Z7835,Z510⟩,⟨Z1345,(R Z4982 u12 12),Z1345,Z1345⟩,⟨(R u109 Z2116 109),Z6762,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2991 126),(R (R Z7428 u24 24) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z88,Z3353,Z7536,Z88⟩,⟨Z926,Z4404,Z926,Z926⟩,⟨(R u29 Z1481 29),Z5342,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6933 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z257,Z3586,(R Z7639 u24 24),Z257⟩,⟨Z1039,(R Z4738 u12 12),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5541 u63 63),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7114 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z398,Z3763,Z7730,Z398⟩,⟨Z1197,Z4883,Z1197,Z1197⟩,⟨(R u109 Z1906 109),(R Z5846 u63 63),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2783 u120 120),(R Z7305 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z548,(R Z4079 u12 12),Z548,Z548⟩,⟨Z1365,(R Z5014 u12 12),Z1365,Z1365⟩,⟨Z2179,Z6796,Z2179,Z2179⟩,⟨(R u124 Z3034 124),(R (R Z7445 u40 40) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3413,(R Z7560 u64 64),(R u65 Z126 65)⟩,⟨Z967,Z4492,Z967,Z967⟩,⟨(R u93 Z1527 93),Z5418,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6969,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z282,Z3633,(R Z7658 u24 24),Z282⟩,⟨(R Z1116 u24 24),Z4759,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1759,Z5598,Z1759,Z1759⟩,⟨(R u49 Z2577 49),Z7204,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R Z7752 u108 108),(R u65 Z447 65)⟩,⟨(R Z1250 u120 120),(R Z4916 u12 12),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1966,(R (R Z6347 u64 64) u80 80),Z1966,Z1966⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z7349,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4135,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1396,Z5090,Z1396,Z1396⟩,⟨Z2211,(R Z6819 u24 24),Z2211,Z2211⟩,⟨(R u124 Z3100 124),(R (R Z7466 u40 40) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7472 u80 80) u108 108),(R u1 Z9 1)⟩,⟨Z688,Z4147,Z688,Z688⟩,⟨Z1407,Z5097,Z1407,Z1407⟩,⟨Z2232,(R Z6825 u24 24),Z2232,Z2232⟩⟩,⟨⟨Z139,Z3427,(R Z7568 u24 24),Z139⟩,⟨Z979,Z4516,Z979,Z979⟩,⟨(R u93 Z1532 93),Z5431,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u40 40),(R (R Z6981 u24 24) u64 64),(R Z2457 u40 40),(R Z2457 u40 40)⟩⟩,⟨⟨Z287,Z3642,(R (R Z7663 u24 24) u40 40),Z287⟩,⟨Z1122,Z4786,Z1122,Z1122⟩,⟨Z1765,(R Z5607 u63 63),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z7210,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z466,Z3842,(R Z7767 u64 64),Z466⟩,⟨(R u29 Z1255 29),(R Z4941 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z6477 u24 24),Z1972,Z1972⟩,⟨(R u113 Z2921 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3260 u125 125),Z7499,(R u65 Z29 65)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4254,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u124 Z1443 124),(R Z5126 u63 63),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2297 45),Z6845,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z177,Z3500,Z7588,Z177⟩,⟨Z1004,(R Z4588 u63 63),Z1004,Z1004⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5459,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2496 49),(R Z7038 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3688,(R (R Z7687 u24 24) u64 64),(R u39 Z316 39)⟩,⟨Z1144,Z4826,Z1144,Z1144⟩,⟨Z1827,Z5674,Z1827,Z1827⟩,⟨(R Z2652 u60 60),(R Z7232 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z499,(R Z3970 u63 63),(R (R (R Z7802 u40 40) u64 64) u108 108),Z499⟩,⟨Z1323,(R Z4966 u12 12),Z1323,Z1323⟩,⟨Z2069,(R Z6716 u80 80),Z2069,Z2069⟩,⟨(R u126 Z2978 126),(R (R Z7415 u40 40) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,Z7518,(R u65 Z62 65)⟩,⟨Z897,Z4326,Z897,Z897⟩,⟨(R u124 Z1459 124),Z5159,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2322 109),(R Z6866 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3542,(R Z7616 u108 108),Z194⟩,⟨Z1028,Z4676,Z1028,Z1028⟩,⟨Z1654,Z5516,Z1654,Z1654⟩,⟨(R u113 Z2519 113),(R Z7078 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3735,(R (R Z7711 u40 40) u64 64),(R (R Z378 u24 24) u40 40)⟩,⟨Z1179,Z4854,Z1179,Z1179⟩,⟨(R Z1865 u108 108),Z5738,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2744,(R (R Z7277 u64 64) u108 108),Z2744,Z2744⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4047 u63 63),Z7849,(R (R Z534 u12 12) u15 15)⟩,⟨Z1351,(R Z4993 u12 12),Z1351,Z1351⟩,⟨Z2145,(R (R Z6781 u24 24) u80 80),Z2145,Z2145⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R (R Z7433 u24 24) u64 64) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3375,(R Z7541 u40 40),(R u1 Z99 1)⟩,⟨Z931,Z4430,Z931,Z931⟩,⟨(R u93 Z1489 93),Z5368,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6939 u80 80) u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z264,Z3595,(R (R Z7644 u24 24) u40 40),Z264⟩,⟨(R u93 Z1070 93),(R Z4744 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1729,Z5554,Z1729,Z1729⟩,⟨(R u113 Z2551 113),(R Z7130 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3773,Z7738,(R Z404 u80 80)⟩,⟨Z1229,(R Z4897 u63 63),Z1229,Z1229⟩,⟨(R Z1946 u40 40),(R Z6071 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2831,Z7318,Z2831,Z2831⟩⟩,⟨⟨(R u79 Z557 79),(R Z4099 u12 12),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1380,(R Z5023 u12 12),Z1380,Z1380⟩,⟨(R Z2185 u108 108),(R Z6805 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,(R (R Z7453 u40 40) u80 80),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 (R Z3205 u125 125) 126),(R Z7481 u80 80),(R u1 Z15 1)⟩,⟨Z695,Z4155,Z695,Z695⟩,⟨Z1411,Z5104,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z6829,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z154,Z3454,(R Z7572 u24 24),Z154⟩,⟨Z984,Z4531,Z984,Z984⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5436,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2461 u40 40) u64 64),Z6990,(R (R Z2461 u40 40) u64 64),(R (R Z2461 u40 40) u64 64)⟩⟩,⟨⟨Z291,Z3649,(R (R Z7667 u24 24) u108 108),Z291⟩,⟨Z1128,Z4800,Z1128,Z1128⟩,⟨Z1799,Z5618,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R Z7214 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3849,(R (R Z7775 u40 40) u64 64),(R Z482 u12 12)⟩,⟨(R u93 Z1286 93),(R Z4946 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6519,Z1976,Z1976⟩,⟨(R u113 Z2939 113),(R Z7400 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3293 126),(R (R Z7504 u24 24) u40 40),(R u65 Z34 65)⟩,⟨Z792,Z4266,Z792,Z792⟩,⟨Z1447,Z5132,Z1447,Z1447⟩,⟨(R u45 Z2303 45),(R Z6849 u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z182,Z3506,(R Z7597 u40 40),Z182⟩,⟨Z1016,Z4603,Z1016,Z1016⟩,⟨Z1612,Z5475,Z1612,Z1612⟩,⟨(R u113 Z2507 113),(R Z7053 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z329,Z3712,Z7694,Z329⟩,⟨Z1148,Z4831,Z1148,Z1148⟩,⟨Z1834,(R Z5697 u63 63),Z1834,Z1834⟩,⟨(R u124 Z2669 124),Z7238,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z503,Z3980,(R (R Z7816 u40 40) u64 64),Z503⟩,⟨Z1330,(R Z4970 u12 12),Z1330,Z1330⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6747 u64 64),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7419 u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,Z7522,(R u65 Z66 65)⟩,⟨Z907,Z4352,Z907,Z907⟩,⟨(R u29 Z1471 29),(R Z5177 u63 63),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),(R Z6877 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3570,(R Z7629 u64 64),(R u65 Z227 65)⟩,⟨Z1032,(R Z4706 u63 63),Z1032,Z1032⟩,⟨(R Z1658 u80 80),Z5527,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2523 49),(R Z7088 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z383,Z3741,(R Z7716 u108 108),Z383⟩,⟨Z1184,Z4862,Z1184,Z1184⟩,⟨(R Z1869 u108 108),(R Z5773 u63 63),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2768 126),(R Z7291 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z541,(R Z4052 u12 12),Z541,Z541⟩,⟨Z1355,(R (R Z5001 u12 12) u63 63),Z1355,Z1355⟩,⟨Z2152,(R (R Z6786 u80 80) u108 108),Z2152,Z2152⟩,⟨(R u124 Z3026 124),(R Z7438 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,(R (R Z7545 u40 40) u64 64),(R u1 Z103 1)⟩,⟨Z936,Z4450,Z936,Z936⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6944 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z270,Z3615,(R Z7649 u24 24),Z270⟩,⟨(R u93 Z1083 93),Z4752,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,(R Z5571 u63 63),Z1737,Z1737⟩,⟨(R u113 Z2555 113),(R (R Z7190 u24 24) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3797,(R Z7742 u40 40),(R u1 Z420 1)⟩,⟨Z1235,(R Z4908 u12 12),Z1235,Z1235⟩,⟨Z1957,(R (R Z6317 u40 40) u80 80),Z1957,Z1957⟩,⟨(R (R Z2837 u103 103) u120 120),Z7328,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z599,(R (R Z4117 u12 12) u63 63),Z599,Z599⟩,⟨Z1388,(R (R Z5041 u12 12) u63 63),Z1388,Z1388⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,⟨(R u124 Z3083 124),(R Z7457 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R Z3209 u125 125) 126),(R (R Z7488 u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4167,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1418,Z5109,Z1418,Z1418⟩,⟨Z2243,Z6835,Z2243,Z2243⟩⟩,⟨⟨Z164,Z3471,(R (R Z7577 u24 24) u64 64),Z164⟩,⟨Z989,(R Z4550 u63 63),Z989,Z989⟩,⟨(R u29 Z1564 29),Z5447,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7009 u40 40) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z295,Z3674,(R (R Z7671 u24 24) u108 108),Z295⟩,⟨Z1134,Z4808,Z1134,Z1134⟩,⟨(R Z1814 u103 103),(R Z5637 u63 63),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z7218,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z488,Z3855,(R (R Z7781 u64 64) u108 108),Z488⟩,⟨Z1304,(R Z4953 u12 12),Z1304,Z1304⟩,⟨(R u39 Z1996 39),(R Z6539 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7405 u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R u124 Z3302 124) 126),(R Z7508 u24 24),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4292,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1451,Z5139,Z1451,Z1451⟩,⟨(R u45 Z2309 45),Z6854,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z186,Z3530,Z7603,Z186⟩,⟨Z1020,(R Z4620 u63 63),Z1020,Z1020⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5493 u63 63),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7070 u24 24) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3719,(R Z7698 u108 108),(R u79 Z343 79)⟩,⟨Z1167,Z4839,Z1167,Z1167⟩,⟨Z1848,Z5711,Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z7244,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,Z4010,(R (R Z7826 u64 64) u108 108),Z507⟩,⟨Z1342,(R Z4979 u12 12),Z1342,Z1342⟩,⟨(R u45 Z2090 45),Z6754,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2988 124),(R (R Z7425 u24 24) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R Z7530 u64 64),(R u65 Z70 65)⟩,⟨Z922,Z4383,Z922,Z922⟩,⟨(R u29 Z1475 29),Z5317,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),(R Z6882 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3581,(R (R Z7635 u24 24) u40 40),Z247⟩,⟨Z1036,(R Z4735 u12 12),Z1036,Z1036⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5535,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7110 u24 24) u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z391,Z3760,Z7727,Z391⟩,⟨Z1194,Z4870,Z1194,Z1194⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5806 u63 63),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u126 Z2778 126),(R (R Z7299 u40 40) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4070 u12 12),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1359,(R Z5006 u12 12),Z1359,Z1359⟩,⟨Z2159,(R (R Z6792 u64 64) u80 80),Z2159,Z2159⟩,⟨(R u124 Z3031 124),(R Z7442 u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3405,(R Z7550 u108 108),(R u65 Z117 65)⟩,⟨Z959,Z4470,Z959,Z959⟩,⟨(R u29 Z1505 29),(R Z5402 u63 63),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),(R Z6951 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z276,Z3619,(R (R Z7653 u24 24) u108 108),Z276⟩,⟨Z1102,Z4756,Z1102,Z1102⟩,⟨Z1753,Z5587,Z1753,Z1753⟩,⟨Z2574,(R (R Z7201 u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R Z7749 u108 108),(R u65 Z440 65)⟩,⟨Z1244,(R Z4912 u12 12),Z1244,Z1244⟩,⟨Z1963,(R Z6335 u80 80),Z1963,Z1963⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R Z7336 u24 24) u108 108),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4126,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1392,Z5083,Z1392,Z1392⟩,⟨Z2199,Z6816,Z2199,Z2199⟩,⟨(R u124 Z3091 124),(R (R Z7462 u40 40) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3254,(R Z7493 u40 40),(R u65 Z25 65)⟩,⟨(R u79 Z767 79),Z4172,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5116,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6839,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩⟩,⟨⟨Z172,Z3493,Z7584,Z172⟩,⟨Z997,Z4568,Z997,Z997⟩,⟨(R u93 Z1583 93),Z5454,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),(R (R Z7021 u64 64) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z299,Z3680,(R Z7680 u24 24),Z299⟩,⟨Z1139,Z4817,Z1139,Z1139⟩,⟨Z1820,Z5658,Z1820,Z1820⟩,⟨(R u113 Z2617 113),Z7225,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z495,Z3866,(R (R Z7797 u40 40) u108 108),Z495⟩,⟨Z1316,(R Z4959 u12 12),Z1316,Z1316⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6639 u108 108),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7411 u24 24) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,Z7512,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4296,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1455 124),(R Z5147 u63 63),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2314 109),(R Z6860 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z190,Z3536,(R Z7612 u108 108),Z190⟩,⟨Z1024,(R Z4670 u63 63),Z1024,Z1024⟩,⟨Z1643,Z5509,Z1643,Z1643⟩,⟨(R u113 Z2515 113),(R (R Z7074 u40 40) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z355,Z3729,Z7703,Z355⟩,⟨(R Z1172 u24 24),(R Z4848 u63 63),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,Z5720,Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z7255,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,Z4030,Z7844,Z511⟩,⟨Z1347,(R Z4985 u12 12),Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R Z6763 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R (R Z7429 u24 24) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3355,Z7537,(R u1 Z89 1)⟩,⟨Z927,(R Z4418 u63 63),Z927,Z927⟩,⟨(R u29 Z1483 29),Z5347,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),(R (R Z6934 u24 24) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z258,Z3589,(R Z7640 u24 24),Z258⟩,⟨Z1040,(R Z4739 u12 12),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5544,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7117 u24 24) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3764,(R Z7731 u64 64),(R Z400 u80 80)⟩,⟨Z1198,Z4884,Z1198,Z1198⟩,⟨(R Z1920 u103 103),(R Z5856 u63 63),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,(R Z7308 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z550 79),(R Z4080 u12 12),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1368,(R Z5015 u12 12),Z1368,Z1368⟩,⟨Z2180,Z6797,Z2180,Z2180⟩,⟨(R u124 Z3035 124),(R (R Z7446 u80 80) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,Z7562,(R u65 Z127 65)⟩,⟨Z968,Z4494,Z968,Z968⟩,⟨(R u93 Z1528 93),Z5424,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6971 u24 24),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z283,Z3635,(R (R Z7659 u24 24) u64 64),Z283⟩,⟨(R Z1117 u24 24),Z4761,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1760,Z5599,Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z7205,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R (R Z7753 u64 64) u108 108),(R u65 Z452 65)⟩,⟨(R Z1251 u120 120),(R (R Z4920 u12 12) u63 63),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1967,(R Z6369 u40 40),Z1967,Z1967⟩,⟨Z2893,(R Z7352 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4138,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1400,Z5091,Z1400,Z1400⟩,⟨Z2212,(R Z6820 u24 24),Z2212,Z2212⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41513 ok41513)
