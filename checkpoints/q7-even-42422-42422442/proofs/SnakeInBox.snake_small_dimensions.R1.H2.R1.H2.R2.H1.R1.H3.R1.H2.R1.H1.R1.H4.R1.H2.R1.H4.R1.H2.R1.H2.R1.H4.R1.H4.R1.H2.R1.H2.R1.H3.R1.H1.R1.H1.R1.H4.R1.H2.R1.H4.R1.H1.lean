import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s33021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 1117009266760155220) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532535098593321030) (lf 1098963530357309448) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1990819) (lf 8781541981979301953572) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454791) (lf 3522881) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062944631225090188) (lf 112160655638556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223439) (lf 1130517866685792292) (lf 6510223439) (lf 6510223439)) (node (lf 9224444023324234301610) (lf 9076870070726705397868) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 138550679928886) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 1062963871671484496) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576213)) (node (node (lf 10256632915856606773254) (lf 17046986878) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685058205) (lf 9371909846634584522782) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 8560027917512914272268) (lf 6510321741) (lf 6510321741)) (lf 13872496542763149099064))) (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 109960827043856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564270217) (lf 972862741059141644) (lf 14564270217) (lf 14564270217)) (node (lf 16443547813) (lf 1044936275599491110) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 4362412049) (lf 116558836432926) (lf 4362412049) (lf 4362412049)) (node (lf 123159329734800) (lf 138002668584998) (lf 123159329734800) (lf 123159329734800)) (lf 139104127393965)) (node (node (lf 5435957261) (lf 10939924496) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558569) (lf 136352864600136) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526963769429) (lf 1130537661385048152) (lf 66526963769429) (lf 66526963769429)) (lf 9298276040562678857908)) (node (node (lf 237595) (lf 1008895937332641822) (lf 237595) (lf 237595)) (node (lf 1564831) (lf 1144006672785195048) (lf 1564831) (lf 1564831)) (node (lf 16980353229) (lf 8560027918612425900046) (lf 16980353229) (lf 16980353229)) (lf 16712016057))) (node (node (node (lf 1122437) (lf 3408159) (lf 1122437) (lf 1122437)) (node (lf 7046897705) (lf 7379472327789397770256) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947084) (lf 936833944174329870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 9076861034940148318264) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339638579221) (lf 138549740404776) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711230546) (lf 1130522266074546232) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 909421)) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (node (lf 1007677) (lf 117661971955796) (lf 1007677) (lf 1007677)) (node (lf 136904298930377) (lf 1130538762373087342) (lf 136904298930377) (lf 136904298930377)) (lf 140204444672215)) (node (node (lf 10551960982613777399822) (lf 1135001675037114412) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125358554317000) (lf 1135017065582280776) (lf 125358554317000) (lf 125358554317000)) (node (lf 15101321375) (lf 6789140491931134230550) (lf 15101321375) (lf 15101321375)) (lf 114852565098911132447113276))) (node (node (node (lf 4764917767) (lf 3244331) (lf 4764917767) (lf 4764917767)) (node (lf 1417387) (lf 9150503874056812068880) (lf 1417387) (lf 1417387)) (node (lf 61028331806735) (lf 85222217793558) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835899561) (lf 8781695128555888640080) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112710479093893) (lf 3375473) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859493557) (lf 109963242962996) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 1062958374113345606) (lf 48934106488855) (lf 48934106488855)) (lf 16309182643)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056371) (lf 8264852999531353325596) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 8560181037701221892104) (lf 1810643) (lf 1810643)) (lf 9372063017957162926262)) (node (node (lf 15033663632) (lf 136347495456832) (lf 15033663632) (lf 15033663632)) (node (lf 126458200129735) (lf 85221278269448) (lf 126458200129735) (lf 126458200129735)) (node (lf 15101272273) (lf 9076843001849941131286) (lf 15101272273) (lf 15101272273)) (lf 17114800353)))) (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 125906229469349) (lf 1135024762163740739) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 698136016963354636) (lf 15638012103) (lf 15638012103)) (node (lf 7852597349) (lf 8560226089090658467876) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3227975) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583311) (lf 123155772080156) (lf 16040583311) (lf 16040583311)) (node (lf 6510223437) (lf 1130531060825522212) (lf 6510223437) (lf 6510223437)) (lf 8389501029)) (node (node (lf 10671497359) (lf 3441021) (lf 10671497359) (lf 10671497359)) (node (lf 105015777091735) (lf 639040) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1130537660848177232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104933028021)) (node (node (lf 100615985488019) (lf 900805692213452828) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 7527046293573482151976) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 8560226075896518934540) (lf 8389369941) (lf 8389369941)) (lf 16712130777))) (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 117657408552976) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 1062934733606715404) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986815079) (lf 1108015258624950310) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 1369129474045837328) (lf 138549069316126) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 5839167571) (lf 138004279394342) (lf 5839167571) (lf 5839167571)) (lf 1135037413930401964)) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 114908697059469) (lf 114908697059469)) (node (lf 66524279119913) (lf 116561923440716) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 1130533264412213352) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 69827109511223)) (node (node (lf 1269907) (lf 1144001175226966046) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 7822230229749414133804) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 9076536752677232869390) (lf 6510338135) (lf 6510338135)) (lf 1024123))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 9150395787665754980368) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980237) (lf 1071941932995690510) (lf 13758980237) (lf 13758980237)) (node (lf 1908841) (lf 9076734941847163109446) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864341) (lf 11543248940) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416787) (lf 1130534360702631992) (lf 16443416787) (lf 16443416787)) (lf 893033)) (node (node (lf 14161436819) (lf 11274838056) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 139652204838996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1117015867454570696) (lf 7674485120582419595272) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775308983)) (node (node (lf 12819095695) (lf 1116991674574110772) (lf 12819095695) (lf 12819095695)) (node (lf 125358554316932) (lf 1144031961552699470) (lf 125358554316932) (lf 125358554316932)) (node (lf 1843297) (lf 8560027923010472411158) (lf 1843297) (lf 1843297)) (lf 2089087))) (node (node (node (lf 13355786375) (lf 3522869) (lf 13355786375) (lf 13355786375)) (node (lf 1925291) (lf 7896161305839299887120) (lf 1925291) (lf 1925291)) (node (lf 100949364644900102929465414) (lf 1130512368188047382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117020816129425576) (lf 9076861048134287851600) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7526974222789667537028) (lf 3178869) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (lf 66528306159669)) (node (node (lf 954848892909928580) (lf 14228414548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150015983770) (lf 9297969746852769595420) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 8781587002582412951560) (lf 1827027) (lf 1827027)) (lf 66528440393817)) (node (node (lf 352291) (lf 112155421147203) (lf 352291) (lf 352291)) (node (lf 126458200121478) (lf 891797947497889800) (lf 126458200121478) (lf 126458200121478)) (node (lf 843843) (lf 891802890870767652) (lf 843843) (lf 843843)) (lf 139654890193120)))) (node (node (node (node (lf 155659) (lf 3260681) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 1144052854756982908) (lf 125906229436549) (lf 125906229436549)) (node (lf 114912455614601) (lf 738675560435449868) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 9076734923155465437220) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454313395251101828) (lf 3424585) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130854635782286) (lf 92369580261406) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750363153) (lf 1098968479434702884) (lf 53331750363153) (lf 53331750363153)) (lf 7315497005)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 1107989974287311026) (lf 16643981376) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9076798002144061472918) (lf 1044953869060997208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664461525)) (node (node (lf 118208171532423) (lf 1144000075715338268) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 9371720700947792756776) (lf 4362592287) (lf 4362592287)) (node (lf 8389369885) (lf 9076861010750892507148) (lf 8389369885) (lf 8389369885)) (lf 136905775325369))) (node (node (node (lf 1409359877) (lf 3293463) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 139647641436176) (lf 31338833174537) (lf 31338833174537)) (node (lf 7181295691) (lf 1098963530625744908) (lf 7181295691) (lf 7181295691)) (node (lf 7449927751) (lf 8560226100085774745656) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559941) (lf 3211609) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282405043) (lf 100066832859176) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 138004682096678) (lf 16309199059) (lf 16309199059)) (lf 7449960527)) (node (node (lf 9731940489) (lf 900799095143686160) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297269) (lf 138552156323916) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441764553) (lf 1130538761970434152) (lf 119311441764553) (lf 119311441764553)) (lf 65427854778423)) (node (node (lf 10478164998020038606860) (lf 94568939257900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15369609417) (lf 9298276000423524368428) (lf 15369609417) (lf 15369609417)) (node (lf 6376054863) (lf 9076734911060837531662) (lf 6376054863) (lf 6376054863)) (lf 2072827))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1006706695) (lf 1006706695)) (node (lf 127555698237604) (lf 9371765723749927010320) (lf 127555698237604) (lf 127555698237604)) (node (lf 14027432077) (lf 137998641709076) (lf 14027432077) (lf 14027432077)) (node (lf 8121032777) (lf 9076861042636729712710) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835723) (lf 3342691) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368533) (lf 936857582399258694) (lf 14564368533) (lf 14564368533)) (lf 7986913395)) (node (node (lf 46731190509587) (lf 12080930868) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548443) (lf 139652339056726) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 828737101985267720) (lf 761931) (lf 761931)) (lf 140204310323415)) (node (node (lf 15100797085) (lf 1116992774085738550) (lf 15100797085) (lf 15100797085)) (node (lf 47834057990151) (lf 1130480481410842632) (lf 47834057990151) (lf 47834057990151)) (node (lf 1585320401457348696) (lf 7674737329858134196246) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 115457101795695841518534718))) (node (node (node (lf 891795199122014343) (lf 3359035) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 7315234853) (lf 9372062961325334003728) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 1062934734277804054) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020815994978472) (lf 9076843038133824847960) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7527046286980976582788) (lf 3277175) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 12214337590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1107994370387132486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 68727597867061)) (node (node (lf 1237015) (lf 15033172003) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 9371864809538799108124) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 9076842994153359736840) (lf 1728715) (lf 1728715)) (lf 66528440164409)) (node (node (lf 1466531) (lf 1144026466477916236) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 972862740790706184) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 7305739405685070168100) (lf 1925349) (lf 1925349)) (lf 3162371)))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1106053) (lf 1106053)) (node (lf 10846928731713944436742) (lf 94567664025616) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564335817) (lf 828747552983023628) (lf 14564335817) (lf 14564335817)) (node (lf 16443613413) (lf 8707908128071660404772) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 368681) (lf 10603724830) (lf 368681) (lf 368681)) (node (lf 114912724066449) (lf 138001057775654) (lf 114912724066449) (lf 114912724066449)) (lf 130307900154029)) (node (node (lf 44531361898505) (lf 3473791) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161174) (lf 13422411848) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882133) (lf 1071975468972752984) (lf 66526426882133) (lf 66526426882133)) (lf 9298276040563618513108)) (node (node (lf 963857191810515078) (lf 918821190502998046) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341855) (lf 1008898681950699560) (lf 8523341855) (lf 8523341855)) (node (lf 15101304989) (lf 6789140487533087719438) (lf 15101304989) (lf 15101304989)) (lf 136905641238745))) (node (node (node (lf 2483200005) (lf 3473693) (lf 2483200005) (lf 2483200005)) (node (lf 2751766537) (lf 7379454313390888255504) (lf 2751766537) (lf 2751766537)) (node (lf 1679437) (lf 85221680922638) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 9076734934150581715000) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888517) (lf 3391835) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308953267) (lf 11274928168) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 138005219033126) (lf 16309182611) (lf 16309182611)) (lf 17114718443)) (node (node (lf 936828446616682632) (lf 963849490866397200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136351858475188) (lf 15033172046) (lf 136351858475188) (lf 136351858475188)) (node (lf 136903762043081) (lf 1108015261108060268) (lf 136903762043081) (lf 136903762043081)) (lf 140204444672243)) (node (node (lf 1302559) (lf 954857689941966892) (lf 1302559) (lf 1302559)) (node (lf 15369576581) (lf 116553870327872) (lf 15369576581) (lf 15369576581)) (node (lf 6375989279) (lf 8560027921910960783380) (lf 6375989279) (lf 6375989279)) (lf 2072701))) (node (node (node (lf 1543626759) (lf 3260711) (lf 1543626759) (lf 1543626759)) (node (lf 1044936279962452104) (lf 1134986279256588304) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906480269) (lf 1130522263658627092) (lf 15906480269) (lf 15906480269)) (node (lf 136904835915977) (lf 8781623070961850581072) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517816152213) (lf 138550008840236) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443416725) (lf 1130522267014070342) (lf 16443416725) (lf 16443416725)) (lf 16443662547)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564827) (lf 138555109113976) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 7969822176946659196936) (lf 778315) (lf 778315)) (lf 9372063017957968363734)) (node (node (lf 123155906789520) (lf 112155286855744) (lf 123155906789520) (lf 123155906789520)) (node (lf 98531217821735768159698950) (lf 698140414741495816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321433) (lf 8560226081394077073430) (lf 15101321433) (lf 15101321433)) (lf 17114718399))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884133) (lf 98966515908636) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 90170355662884) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726091) (lf 8781713156148537688168) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794823) (lf 3449251) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857885867424645268) (lf 116560447045686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 972891876976427088) (lf 135804250415303) (lf 135804250415303)) (lf 68727329169461)) (node (node (lf 30238650327047) (lf 16643981379) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094009373) (lf 9371765731446508404766) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 6789140486433576091660) (lf 1663131) (lf 1663131)) (lf 66527500640313)) (node (node (lf 55528894341157) (lf 136347495546947) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 1062934733338279944) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 7674737337554715590692) (lf 1990887) (lf 1990887)) (lf 3227907))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 1135023662652096579) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532535098593320968) (lf 1130537656016338952) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1089999768121016482) (lf 9002902910864219226148) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674252) (lf 10469621788) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 972867689868099620) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941613) (lf 9076897092324469669996) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 3375485) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 139650191573046) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653068487) (lf 1130533262801600592) (lf 135804653068487) (lf 135804653068487)) (lf 139104664576181)) (node (node (lf 10256777031044682629126) (lf 17046683715) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980091061) (lf 6641602578033813061672) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 7674674273965792755724) (lf 8389402717) (lf 8389402717)) (lf 16712130805))) (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 112159850332176) (lf 1384489) (lf 1384489)) (node (lf 15638012041) (lf 1130522263121756172) (lf 15638012041) (lf 15638012041)) (node (lf 1876133) (lf 972891874627551270) (lf 1876133) (lf 1876133))) (node (node (lf 13624254603) (lf 3342675) (lf 13624254603) (lf 13624254603)) (node (lf 532521) (lf 117658348077086) (lf 532521) (lf 532521)) (node (lf 123159329702032) (lf 118757658394662) (lf 123159329702032) (lf 123159329702032)) (lf 1135037413930598604)) (node (node (lf 5435957257) (lf 9664225296) (lf 5435957257) (lf 5435957257)) (node (lf 66524816023607) (lf 138551887888456) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426865737) (lf 1108004263844298840) (lf 66526426865737) (lf 66526426865737)) (lf 2023543)) (node (node (lf 253979) (lf 1134996726899245086) (lf 253979) (lf 253979)) (node (lf 2089151) (lf 9150548923247225389096) (lf 2089151) (lf 2089151)) (node (lf 14832738461) (lf 8707601871202370748430) (lf 14832738461) (lf 14832738461)) (lf 16711884985))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (node (lf 7046766601) (lf 6715425569931664982032) (lf 7046766601) (lf 7046766601)) (node (lf 14027432139) (lf 1044920335231418382) (lf 14027432139) (lf 14027432139)) (node (lf 16040911047) (lf 7969930297422576746566) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64324987412501) (lf 139649252048936) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200349672429731860) (lf 1130531062167699512) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 7449944145)) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 123159530176596) (lf 516147) (lf 516147)) (node (lf 1008925627905638600) (lf 5239505895649074839560) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 140204444672183)) (node (node (lf 10671546511) (lf 1144008874291871788) (lf 10671546511) (lf 10671546511)) (node (lf 116561924391044) (lf 1117004865827618892) (lf 116561924391044) (lf 116561924391044)) (node (lf 17114587351) (lf 7305649325995941199894) (lf 17114587351) (lf 17114587351)) (lf 16980549869))) (node (node (node (lf 4765048839) (lf 3244337) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 954842291477528592) (lf 11611234443) (lf 11611234443)) (node (lf 43435743043599) (lf 137998775926806) (lf 43435743043599) (lf 43435743043599)) (node (lf 128108474212521) (lf 9003056057440805912656) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 1130533262130511942) (lf 65426915254295) (lf 65426915254295)) (lf 9224480056519836713138)) (node (node (lf 117110136348821) (lf 13690830915) (lf 117110136348821) (lf 117110136348821)) (node (lf 1400987) (lf 7379472334386467536924) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 7969930263337716285448) (lf 1810635) (lf 1810635)) (lf 9372058511608756486326)) (node (node (lf 1335331) (lf 138546787147840) (lf 1335331) (lf 1335331)) (node (lf 117661167575174) (lf 137997836402696) (lf 117661167575174) (lf 117661167575174)) (node (lf 1843417) (lf 9076861016248450646038) (lf 1843417) (lf 1843417)) (lf 16980582625)))) (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 1144031964036055126) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 698139315498287116) (lf 13490512009) (lf 13490512009)) (node (lf 7047258149) (lf 8707800041680603316260) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261177481) (lf 3260743) (lf 110512261177481) (lf 110512261177481)) (node (lf 12752076942) (lf 136349911810076) (lf 12752076942) (lf 12752076942)) (node (lf 53331750395921) (lf 1062939682415673380) (lf 53331750395921) (lf 53331750395921)) (lf 7315693645)) (node (node (lf 10671480971) (lf 3473789) (lf 10671480971) (lf 10671480971)) (node (lf 135802102669463) (lf 14227767360) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1107999865461932059) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905641205973)) (node (node (lf 118208171532435) (lf 918820090991370268) (lf 118208171532435) (lf 118208171532435)) (node (lf 1135011022027194524) (lf 7895981175048344272936) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6241820701) (lf 8707800028486463782924) (lf 6241820701) (lf 6241820701)) (lf 16712130745))) (node (node (node (lf 729663413244969092) (lf 3162391) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3825541159) (lf 123154966773776) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769480) (lf 1130533258238197772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 7969885253729721565240) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559947) (lf 3359063) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 129752774836262) (lf 7718215763) (lf 7718215763)) (lf 9298226494919463764140)) (node (node (lf 9731956873) (lf 89619861864464) (lf 9731956873) (lf 9731956873)) (node (lf 66524816023593) (lf 117661435084876) (lf 66524816023593) (lf 66524816023593)) (node (lf 12691900403601495457864) (lf 1071984265065775208) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440279095)) (node (node (lf 1269899) (lf 774711505823563816) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 9297969755648862617644) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 7674674275065304383502) (lf 6510338127) (lf 6510338127)) (lf 1040507))) (node (node (node (lf 1220741) (lf 3195173) (lf 1220741) (lf 1220741)) (node (lf 128104447385737) (lf 9297969740255699828752) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871693) (lf 1130534357884059662) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032807) (lf 8560262136579375169606) (lf 8121032807) (lf 8121032807))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916693) (lf 1130537659237564472) (lf 14295916693) (lf 14295916693)) (lf 893009)) (node (node (lf 7748434236364146507923) (lf 11543085091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 123159664394326) (lf 1564861) (lf 1564861)) (node (lf 1117015867454554312) (lf 7969633025762309292040) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204310421719)) (node (node (lf 105014031999119) (lf 1144013272338382900) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1135043453861691470) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 7305739397988488773654) (lf 53332555800657) (lf 53332555800657)) (lf 14093884496544902529118))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 9150539902853831098384) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 936833944711200790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1049465172316979368) (lf 9003083079038570184784) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046280383705464964) (lf 3195253) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 136351522422836) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 1098987171132375110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329415253)) (node (node (lf 954862087519248530) (lf 14227767363) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575925) (lf 819740898383806492) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 9076734907762302648328) (lf 1827019) (lf 1827019)) (lf 66528440393785)) (node (node (lf 417827) (lf 954875276826345539) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 1130512367248523272) (lf 1646665) (lf 1646665)) (node (lf 942147) (lf 936838887815561252) (lf 942147) (lf 942147)) (lf 17047716064)))) (node (node (node (node (lf 548875) (lf 3293449) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 85771570872336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906183) (lf 1130493675819008012) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443580645) (lf 8560262117887677497380) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3457353) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 15973466254) (lf 94568603549726) (lf 15973466254) (lf 15973466254)) (node (lf 5436416017) (lf 1107975678689460260) (lf 5436416017) (lf 5436416017)) (lf 68726792233005)) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 16912449600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 1130531064315183192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664461493)) (node (node (lf 118209782210711) (lf 86865915412510) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 6715425583125804515368) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 6051198666989325418510) (lf 15101305045) (lf 15101305045)) (lf 16712114409))) (node (node (node (lf 2483101701) (lf 3326231) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999399) (lf 7379409277394614468624) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 1130537656284774412) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 8707800052675719594040) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3277145) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 11274813480) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 134150821412902) (lf 14295916691) (lf 14295916691)) (lf 7449927759)) (node (node (lf 114908697043081) (lf 79170072240144) (lf 114908697043081) (lf 114908697043081)) (node (lf 136901614297257) (lf 139651667968076) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043093) (lf 1130534364192292972) (lf 136903762043093) (lf 136903762043093)) (lf 113039213253971786519593014)) (node (node (lf 10537312397) (lf 900814494413422636) (lf 10537312397) (lf 10537312397)) (node (lf 13758963845) (lf 1008905279020466228) (lf 13758963845) (lf 13758963845)) (node (lf 8523604055) (lf 9076861011850404134926) (lf 8523604055) (lf 8523604055)) (lf 2089211))) (node (node (node (lf 1543577607) (lf 3162407) (lf 1543577607) (lf 1543577607)) (node (lf 127554691563656) (lf 900799095143661584) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323533) (lf 1130504671472320532) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032745) (lf 9076897071433748742214) (lf 8121032745) (lf 8121032745))) (node (node (lf 86321394720901) (lf 3178857) (lf 86321394720901) (lf 86321394720901)) (node (lf 93091568025198314593222676) (lf 117659287601196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771093) (lf 1130517868967493702) (lf 134704738771093) (lf 134704738771093)) (lf 7986896979)) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 136354475212896) (lf 2056381) (lf 2056381)) (node (lf 1007709) (lf 936823494652772360) (lf 1007709) (lf 1007709)) (lf 140204310323383)) (node (node (lf 15100797073) (lf 1135007172595253302) (lf 15100797073) (lf 15100797073)) (node (lf 98530627489893313900199942) (lf 698136016694919176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457348688) (lf 8560181045397803286550) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114783983))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 86871887822876) (lf 7315234829) (lf 7315234829)) (node (lf 1712209) (lf 1071941933532561430) (lf 1712209) (lf 1712209)) (node (lf 7449976939) (lf 8781713147352444665944) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3309943) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 109963377180726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1107994368239648838) (lf 119311441748119) (lf 119311441748119)) (lf 66528306044981)) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074925) (lf 7527028273677414498334) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 9076861008551869251592) (lf 2056403) (lf 2056403)) (lf 66528306077785)) (node (node (lf 1351717) (lf 116553870327875) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1130522262853320712) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 7674674287159932289060) (lf 1990885) (lf 1990885)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1138821) (lf 1138821)) (node (lf 10847144912192706764834) (lf 98965710602256) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15638077641) (lf 891797947766325260) (lf 15638077641) (lf 15638077641)) (node (lf 1941733) (lf 9003056033251550101540) (lf 1941733) (lf 1941733))) (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 4362444817) (lf 109961766567966) (lf 4362444817) (lf 4362444817)) (node (lf 123709085556881) (lf 108862053597222) (lf 123709085556881) (lf 123709085556881)) (lf 139104127590605)) (node (node (lf 5435957263) (lf 3506559) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 116561655005256) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1071975466825269336) (lf 53332287348809) (lf 53332287348809)) (lf 9298276040563618513076)) (node (node (lf 963870386419851410) (lf 89620801503262) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564855) (lf 900812289685913640) (lf 1564855) (lf 1564855)) (node (lf 14832804045) (lf 7305649321597894688782) (lf 14832804045) (lf 14832804045)) (lf 136905641238713))) (node (node (node (lf 9463472261) (lf 3490077) (lf 9463472261) (lf 9463472261)) (node (lf 7046766629) (lf 7895963147455695224848) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162573) (lf 137998239055886) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 8560262128882793775160) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932933) (lf 3490139) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308920467) (lf 117659019165736) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771796639890) (lf 1130512370469748792) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17114718439)) (node (node (lf 1204243) (lf 1134996725959720976) (lf 1204243) (lf 1204243)) (node (lf 136351858475176) (lf 16643981390) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709622493385) (lf 1130538762238869612) (lf 123709622493385) (lf 123709622493385)) (lf 136905775538391)) (node (node (lf 10551816850382935736334) (lf 954857684640227372) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15369674957) (lf 139646433083456) (lf 15369674957) (lf 15369674957)) (node (lf 8523603999) (lf 9002947938064399990804) (lf 8523603999) (lf 8523603999)) (lf 14020088513050675347548))) (node (node (node (lf 2617368583) (lf 3309863) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 1130531059751780372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915945) (lf 9002983999846767853648) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702322573461) (lf 139649520484396) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 1044943975603830854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443662515)) (node (node (lf 117108525670547) (lf 524323) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056383) (lf 139654620758136) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 8560117987306438590472) (lf 680011) (lf 680011)) (lf 9372063017957968363702)) (node (node (lf 15033680028) (lf 5235040320) (lf 15033680028) (lf 15033680028)) (node (lf 127008023060679) (lf 1130485978969063432) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321425) (lf 9076734915458884042774) (lf 15101321425) (lf 15101321425)) (lf 9408965512754617893054))) (node (node (node (lf 9740205152082650513412) (lf 3408193) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 100066027552796) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 891802896575283236) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 9076861061328427384936) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961376916589078724614) (lf 3506553) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1130522267685158992) (lf 119311441649815) (lf 119311441649815)) (lf 112434528969722038816768052)) (node (node (lf 47830836371463) (lf 16912769148) (lf 47830836371463) (lf 47830836371463)) (node (lf 8389107757) (lf 86866653610014) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 7305649320498383061004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466164312)) (node (node (lf 88253503491431971867082756) (lf 138546787237955) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852041) (lf 1130533257969762312) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 7969885242734605287460) (lf 1892515) (lf 1892515)) (lf 3260675))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 1117010366271782998) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 1107970729612066824) (lf 14027399367) (lf 14027399367)) (node (lf 1876069) (lf 9076689887159191650340) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111943) (lf 3162439) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 116558702215196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465169) (lf 1130522264732368932) (lf 5436465169) (lf 5436465169)) (lf 8389501035)) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 13422362688) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 1071971070926241872) (lf 135804653068439) (lf 135804653068439)) (lf 134706483601589)) (node (node (lf 10256777044238822162438) (lf 711654507528044572) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12684992669) (lf 6715389554328785485864) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 8707754992490189996044) (lf 6510321693) (lf 6510321693)) (lf 136905775554793))) (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 9664315408) (lf 2751782949) (lf 2751782949)) (node (lf 128107668971721) (lf 1044920335097200652) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 1044949469739221030) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 335889) (lf 123155906297886) (lf 335889) (lf 335889)) (node (lf 1008921229187940496) (lf 138003205521446) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1135037413930598572)) (node (node (lf 79724190736521) (lf 711647910458277904) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953542185) (lf 139651399532616) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769417) (lf 1130538760896692312) (lf 66526963769417) (lf 66526963769417)) (lf 66528440377399)) (node (node (lf 1286299) (lf 1134993975838007326) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 9150593959243499175976) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 8781388847497343172622) (lf 16980353181) (lf 16980353181)) (lf 136904835801273))) (node (node (node (lf 11074117765) (lf 3473695) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 7379508356586416799760) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323595) (lf 1130531059349127182) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781959) (lf 8560226107782356140102) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1062950677531951160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 909417)) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 136353669906516) (lf 516123) (lf 516123)) (node (lf 1117015867454570708) (lf 7674476113383164837896) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775440087)) (node (node (lf 12819095703) (lf 954862087988478004) (lf 12819095703) (lf 12819095703)) (node (lf 125358017413252) (lf 9150539935839179931724) (lf 125358017413252) (lf 125358017413252)) (node (lf 14967038111) (lf 7674584207470803320854) (lf 14967038111) (lf 14967038111)) (lf 16980484317))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 963849490866487312) (lf 15772000427) (lf 15772000427)) (node (lf 61028197556239) (lf 1130504671606538262) (lf 61028197556239) (lf 61028197556239)) (node (lf 136904835670185) (lf 9076843033735778336848) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 12080234548) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 1071965573368102982) (lf 65426781003847) (lf 65426781003847)) (lf 2007157)) (node (node (lf 117110136283269) (lf 1335374) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056363) (lf 9297933718055750565916) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 8560226073697495678984) (lf 2056413) (lf 2056413)) (lf 2039929)) (node (node (lf 303139) (lf 918844280247222339) (lf 303139) (lf 303139)) (node (lf 126457260597382) (lf 828747552714588168) (lf 126457260597382) (lf 126457260597382)) (node (lf 1843409) (lf 9076897045045469675542) (lf 1843409) (lf 1843409)) (lf 139654890193120)))) (node (node (node (node (lf 155655) (lf 3178761) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013063) (lf 1130484879725854732) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693605) (lf 8781587017975575740452) (lf 7315693605) (lf 7315693605))) (node (node (lf 756683911430455428) (lf 3293511) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15973466282) (lf 138548935098396) (lf 15973466282) (lf 15973466282)) (node (lf 5436448785) (lf 1130533259848810532) (lf 5436448785) (lf 5436448785)) (lf 8389501005)) (node (node (lf 10671480967) (lf 3506557) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418967) (lf 14362001472) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 1130538760359821392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905641205941)) (node (node (lf 118209782145171) (lf 85767142006812) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 8264916056523206393896) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 9076734909961325903884) (lf 8389369933) (lf 8389369933)) (lf 136905775456473))) (node (node (node (lf 1089541) (lf 3211543) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 136349106503696) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1071941932861472780) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 9076689898154307928120) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957888523) (lf 3424599) (lf 24740957888523) (lf 24740957888523)) (node (lf 3691421747) (lf 94569274638376) (lf 3691421747) (lf 3691421747)) (node (lf 102158438002440724053245970) (lf 138004547862566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1135037413527748780)) (node (node (lf 114908697059465) (lf 79169334018064) (lf 114908697059465) (lf 114908697059465)) (node (lf 11511308765289750364200) (lf 123158993305676) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900407449987481672) (lf 1130534363923857512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 66528440148023)) (node (node (lf 1286173) (lf 819747502097350696) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 954857684640202796) (lf 680003) (lf 680003)) (node (lf 8523620447) (lf 7969930266636251168782) (lf 8523620447) (lf 8523620447)) (lf 1007731))) (node (node (node (lf 1351813) (lf 3227941) (lf 1351813) (lf 1351813)) (node (lf 128105521160329) (lf 7379517363785671557136) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832771277) (lf 738675560972320788) (lf 14832771277) (lf 14832771277)) (node (lf 66527500738633) (lf 9002983994349209714758) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293049483) (lf 3228003) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 112161729380396) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832836821) (lf 1130538758749208632) (lf 14832836821) (lf 14832836821)) (lf 860241)) (node (node (lf 1220629) (lf 11544059948) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 136353804124246) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 7674521149379438624776) (lf 778333) (lf 778333)) (lf 140204310421687)) (node (node (lf 8191210140077751713934) (lf 100060793167926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 47834058006599) (lf 9372062998708729348180) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517712) (lf 7969822184643240591382) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902398014))) (node (node (node (lf 13355835527) (lf 3178809) (lf 13355835527) (lf 13355835527)) (node (lf 7315234859) (lf 9298113855443775946768) (lf 7315234859) (lf 7315234859)) (node (lf 100949364581849158054887438) (lf 1130522263792844822) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150634525732254580904) (lf 8707908156658962727000) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7527046286980976582794) (lf 3162487) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 1098987168984891462) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727329415221)) (node (node (lf 954862087049461892) (lf 14362632278) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362575917) (lf 9297978754052024352796) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 8560262102494514708488) (lf 2056415) (lf 2056415)) (lf 66528440295513)) (node (node (lf 1351843) (lf 1008918473160097859) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 936833943771676680) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 972867685371396132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17047683296)))) (node (node (node (node (lf 548883) (lf 3326217) (lf 548883) (lf 548883)) (node (lf 8412526037914533249156) (lf 86871082516496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125705) (lf 85221546704908) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908965) (lf 8707836070477622345764) (lf 1908965) (lf 1908965))) (node (node (lf 900812294115631238) (lf 3375437) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130854635782286) (lf 98966650126366) (lf 130854635782286) (lf 130854635782286)) (node (lf 6510223377) (lf 1130538757407031332) (lf 6510223377) (lf 6510223377)) (lf 139104127639757)) (node (node (lf 1140973581) (lf 3408255) (lf 1140973581) (lf 1140973581)) (node (lf 1107986675685277846) (lf 17046683712) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1777753) (lf 1062968269717995608) (lf 1777753) (lf 1777753)) (lf 139104664330421)) (node (node (lf 118209782145159) (lf 900806791725080606) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 7379517376979811090472) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 6051207674188580175886) (lf 15101305037) (lf 15101305037)) (lf 16712114393))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 6346436645261274316816) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 1107970729880502284) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 8781587028970692018232) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143965709) (lf 3342681) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 109962437656616) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 138005084799014) (lf 16309215443) (lf 16309215443)) (lf 8523735119)) (node (node (lf 14026940557) (lf 954842291477438480) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280873) (lf 14227767374) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509769) (lf 1099008061853302892) (lf 123709622509769) (lf 123709622509769)) (lf 113038991888536552793096246)) (node (node (lf 14832345229) (lf 918828892922937388) (lf 14832345229) (lf 14832345229)) (node (lf 15369674953) (lf 109956397858880) (lf 15369674953) (lf 15369674953)) (node (lf 6376054815) (lf 7305649324896429572116) (lf 6376054815) (lf 6376054815)) (lf 2056435))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962452104) (lf 79170072215568) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906611405) (lf 891797948303196180) (lf 15906611405) (lf 15906611405)) (node (lf 7047028777) (lf 8560262142076933308496) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 123156845821996) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482325) (lf 972886381565771846) (lf 16443482325) (lf 16443482325)) (lf 111830139851395719213236274)) (node (node (lf 46732801187861) (lf 12214255651) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 138553498501216) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1044909887320277000) (lf 761883) (lf 761883)) (lf 140204310192311)) (node (node (lf 15100780689) (lf 1144014371850010678) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 698139315229851656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457315920) (lf 9002902903167637831702) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17114783967))) (node (node (node (lf 9740061023700435124228) (lf 3506491) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 92369446043676) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 1130534358420930582) (lf 53331750412365) (lf 53331750412365)) (node (lf 109412288176133265261412394) (lf 9076861052532334362712) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 43432789811215) (lf 3342711) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653084887) (lf 1130538759688732742) (lf 135804653084887) (lf 135804653084887)) (lf 66528305913909)) (node (node (lf 47830836371475) (lf 16643981347) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074909) (lf 819741998834958366) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 7674485122781442850828) (lf 1728667) (lf 1728667)) (lf 66528306077753)) (node (node (lf 29140078370853) (lf 117658683621454) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 1044920334828765192) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 7969822192339821985828) (lf 1876131) (lf 1876131)) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 100065222246416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399305) (lf 936833944040112140) (lf 14027399305) (lf 14027399305)) (node (lf 15906676901) (lf 9076843009546522525732) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 3359055) (lf 2885787659) (lf 2885787659)) (node (lf 532525) (lf 112160789856286) (lf 532525) (lf 532525)) (node (lf 123159329734856) (lf 138001997414438) (lf 123159329734856) (lf 123159329734856)) (lf 139104127590573)) (node (node (lf 1140957193) (lf 3539327) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558581) (lf 117661166649416) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 1130534362850115672) (lf 66526963769431) (lf 66526963769431)) (lf 9298276040563618382004)) (node (node (lf 963870385950048390) (lf 86866653634590) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292319) (lf 8265042157312772997160) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 7674584203072756809742) (lf 16980353237) (lf 16980353237)) (lf 136905641107641))) (node (node (node (lf 10000343173) (lf 3522845) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 6715389541134645952528) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802504266) (lf 891797947900542990) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577798375) (lf 9076770962947600744504) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217674757) (lf 3318163) (lf 42334217674757) (lf 42334217674757)) (node (lf 8929043885775664726162) (lf 123156577386536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 936849887965347896) (lf 1744981) (lf 1744981)) (lf 139654017663206)) (node (node (lf 1543675923) (lf 1144003925214478352) (lf 1543675923) (lf 1543675923)) (node (lf 136351858458792) (lf 16912449614) (lf 136351858458792) (lf 136351858458792)) (node (lf 136904298930389) (lf 1130537662861443182) (lf 136904298930389) (lf 136904298930389)) (lf 136905775538359)) (node (node (lf 10551960965571011592206) (lf 963864889196724268) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14295867525) (lf 1135023662652096576) (lf 14295867525) (lf 14295867525)) (node (lf 15101321431) (lf 9076861015148939018260) (lf 15101321431) (lf 15101321431)) (lf 14020088513050675216444))) (node (node (node (lf 4764852231) (lf 3326247) (lf 4764852231) (lf 4764852231)) (node (lf 7181017131) (lf 900799095546380304) (lf 7181017131) (lf 7181017131)) (node (lf 61028331806791) (lf 1062934734143586324) (lf 61028331806791) (lf 61028331806791)) (node (lf 128108608430249) (lf 9076770976141740277840) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552868493) (lf 3391851) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447589) (lf 100067638165556) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1044943973456347206) (lf 1761367) (lf 1761367)) (lf 16577880275)) (node (node (lf 117110136283283) (lf 1335360) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466539) (lf 139654889193596) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 7674737322161552801800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372063017957968232630)) (node (node (lf 123155906789520) (lf 117653516083264) (lf 123155906789520) (lf 123155906789520)) (node (lf 118210990497927) (lf 738675560167014408) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843423) (lf 8560262110191096102934) (lf 1843423) (lf 1843423)) (lf 17114833145))) (node (node (node (lf 9740205152083120300038) (lf 3440961) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 846771849111306380) (lf 10469507100) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465225) (lf 1130512369127571492) (lf 5436465225) (lf 5436465225)) (node (lf 16040943819) (lf 9003083092232709718120) (lf 16040943819) (lf 16040943819))) (node (node (lf 9961593089371192508422) (lf 3539321) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772698647) (lf 123157516910646) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1044949473161969744) (lf 135804250415255) (lf 135804250415255)) (lf 136905641320661)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 963857187447881758) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 7674584201973245181964) (lf 1810525) (lf 1810525)) (lf 13872496543863466033208)) (node (node (lf 88255274378863047984037892) (lf 139646433083459) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 1071941932593037320) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 8560181053094384680996) (lf 1990891) (lf 1990891)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 99517145063557) (lf 1135024764781297750) (lf 99517145063557) (lf 99517145063557)) (node (lf 14564270279) (lf 1130538755527983112) (lf 14564270279) (lf 14564270279)) (node (lf 7315726437) (lf 7969930278730879074340) (lf 7315726437) (lf 7315726437))) (node (node (lf 92918464454789) (lf 3211591) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040419471) (lf 117658213859356) (lf 16040419471) (lf 16040419471)) (node (lf 5436448841) (lf 1044925283906158628) (lf 5436448841) (lf 5436448841)) (lf 7315742765)) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 13690830912) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 1130534362313244752) (lf 135804116066455) (lf 135804116066455)) (lf 139104933028053)) (node (node (lf 10256777044239291965446) (lf 774708756574732316) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091053) (lf 7379472340983537303592) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 7969930265536739541004) (lf 6241820749) (lf 6241820749)) (lf 16712130793))) (node (node (node (lf 1204363) (lf 3227925) (lf 1204363) (lf 1204363)) (node (lf 31338833174565) (lf 116557896908816) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013001) (lf 1130531059214909452) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 1044953867785797670) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532497) (lf 136350046027806) (lf 532497) (lf 532497)) (node (lf 1728595) (lf 127553751547942) (lf 1728595) (lf 1728595)) (lf 1067481769849749676)) (node (node (lf 9731956877) (lf 774708755769425936) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023605) (lf 13690847308) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691792317210438565960) (lf 1062977065811017832) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 69827109511255)) (node (node (lf 1302683) (lf 1144003926154002462) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 9372062974519473537064) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9298167940976408625308) (lf 9002749776382260445198) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9187586568371679461560))) (node (node (node (lf 1155205) (lf 3490079) (lf 1155205) (lf 1155205)) (node (lf 101716168319113) (lf 7822230214356251344912) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480331) (lf 1062934733740933134) (lf 15906480331) (lf 15906480331)) (node (lf 1108016365787996358) (lf 8781587036667273412678) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 86321394720907) (lf 3490145) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368595) (lf 1130533261190987832) (lf 14564368595) (lf 14564368595)) (lf 909393)) (node (node (lf 14161207443) (lf 11275624488) (lf 14161207443) (lf 14161207443)) (node (lf 1007679) (lf 138552693194836) (lf 1007679) (lf 1007679)) (node (lf 1117012018962530504) (lf 7969624018563054534664) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 136905775440055)) (node (node (lf 14966579351) (lf 963869287243235380) (lf 14966579351) (lf 14966579351)) (node (lf 125358554284164) (lf 1117009263874179150) (lf 125358554284164) (lf 125358554284164)) (node (lf 17114587295) (lf 7969732112650693017622) (lf 17114587295) (lf 17114587295)) (lf 9335178535360133824700))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 1400971) (lf 1116971880478785552) (lf 1400971) (lf 1400971)) (node (lf 61028197523471) (lf 891797948437413910) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117020816129425608) (lf 8781713142954398154832) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 6346382602072256233604) (lf 3506547) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702591025301) (lf 117659824472116) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003799) (lf 1071965571220619334) (lf 65426781003799) (lf 65426781003799)) (lf 66528306159701)) (node (node (lf 810733704834072708) (lf 639043) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 8264952078723155656732) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 8707800026287440527368) (lf 1810587) (lf 1810587)) (lf 66528440393833)) (node (node (lf 319523) (lf 109956397858883) (lf 319523) (lf 319523)) (node (lf 1035945575462789254) (lf 1130504670667014152) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 843877) (lf 828752495148056612) (lf 843877) (lf 843877)) (lf 17047716088)))) (node (node (node (node (lf 548871) (lf 3211529) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 1144050655733727352) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 698140415009931276) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 9002947946860493013028) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 3342663) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15973302414) (lf 139648446742556) (lf 15973302414) (lf 15973302414)) (node (lf 6510223433) (lf 1071946881670430756) (lf 6510223433) (lf 6510223433)) (lf 8389500973)) (node (node (lf 711647915559436422) (lf 3539325) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 855785096552530070) (lf 15033172032) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9076770979996205891734) (lf 1044953871208480856) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905641074869)) (node (node (lf 100615985488007) (lf 1134992876326379548) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 9297933724652820332584) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 8707836057283482812428) (lf 6241755165) (lf 6241755165)) (lf 136905775456441))) (node (node (node (lf 872488965) (lf 3277079) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 138548129792016) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 1130534357749841932) (lf 5302231115) (lf 5302231115)) (node (lf 7986864231) (lf 7969930289725995352120) (lf 7986864231) (lf 7986864231))) (node (node (lf 42333143932939) (lf 3178841) (lf 42333143932939) (lf 42333143932939)) (node (lf 7717969971) (lf 98967321215016) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 130852286480422) (lf 14430150867) (lf 14430150867)) (lf 1957999)) (node (node (lf 14026940559) (lf 900799095143424016) (lf 14026940559) (lf 14026940559)) (node (lf 101717107974313) (lf 136353133035596) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509781) (lf 1130537662458789992) (lf 123709622509781) (lf 123709622509781)) (lf 69826975031351)) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14295867593) (lf 7822320301741961707564) (lf 14295867593) (lf 14295867593)) (node (lf 6510338079) (lf 8560226076996030562318) (lf 6510338079) (lf 6510338079)) (lf 1007723))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 101166412497032) (lf 9150404794865009737744) (lf 101166412497032) (lf 101166412497032)) (node (lf 15906513101) (lf 85222083575828) (lf 15906513101) (lf 15906513101)) (node (lf 57731139051561) (lf 9076843028238220197958) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112710479093899) (lf 3309923) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 11543363628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449557) (lf 936857584546742342) (lf 16443449557) (lf 16443449557)) (lf 1657385143260479568)) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548459) (lf 138552827412566) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 7674584199774221926408) (lf 761939) (lf 761939)) (lf 135805995245751)) (node (node (lf 10671595665) (lf 963870386754863158) (lf 10671595665) (lf 10671595665)) (node (lf 56630687948871) (lf 698134917183275016) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600517712) (lf 9076626829067826954262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102))) (node (node (node (lf 13355901063) (lf 3277113) (lf 13355901063) (lf 13355901063)) (node (lf 3020201997) (lf 9298275985030361579536) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465358) (lf 1130531059885998102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117020816129196200) (lf 8781695132953935151192) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7527046286980775231620) (lf 3252619) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 139650057355316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1130537660177088582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727597867093)) (node (node (lf 954862087519248516) (lf 14362001475) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362575901) (lf 1008892084880932892) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 8781695088973470040072) (lf 1826971) (lf 1826971)) (lf 66528440295481)) (node (node (lf 1400995) (lf 1117004865827602499) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 1130517864806744072) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 1044925280483065892) (lf 1892581) (lf 1892581)) (lf 16913465568)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 92368640737296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147913) (lf 137998104838156) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 9076770951952484466724) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294115631236) (lf 3391821) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362444841) (lf 100066161770526) (lf 4362444841) (lf 4362444841)) (node (lf 123709085556937) (lf 101165472088102) (lf 123709085556937) (lf 123709085556937)) (lf 139104127639725)) (node (node (lf 1140973577) (lf 3441023) (lf 1140973577) (lf 1140973577)) (node (lf 1107989974287310998) (lf 112163608428616) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53332287348821) (lf 1130533263338471512) (lf 53332287348821) (lf 53332287348821)) (lf 134705544077493)) (node (node (lf 819742003734659206) (lf 918823944785068062) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 9150404808059149271080) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 738668406764765198) (lf 16980386013) (lf 16980386013)) (lf 16712114361))) (node (node (node (lf 2483134469) (lf 3391773) (lf 2483134469) (lf 2483134469)) (node (lf 3825541157) (lf 6715371526736136437776) (lf 3825541157) (lf 3825541157)) (node (lf 128656552321162) (lf 738675560569667598) (lf 128656552321162) (lf 128656552321162)) (node (lf 7986798631) (lf 9002947957855609290808) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3359067) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 112161460944936) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 135250333057062) (lf 14430134419) (lf 14430134419)) (lf 69826438324303)) (node (node (lf 14026940553) (lf 963859940119330832) (lf 14026940553) (lf 14026940553)) (node (lf 101717040857256) (lf 14362001486) (lf 101717040857256) (lf 101717040857256)) (node (lf 136904298930391) (lf 1130537662727225452) (lf 136904298930391) (lf 136904298930391)) (lf 113039213249465437307715638)) (node (node (lf 8117414155484147122316) (lf 94568939372588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14295834757) (lf 1144026463994478656) (lf 14295834757) (lf 14295834757)) (node (lf 8523604047) (lf 7674584206371291693076) (lf 8523604047) (lf 8523604047)) (lf 2056427))) (node (node (node (lf 4764803079) (lf 3227943) (lf 4764803079) (lf 4764803079)) (node (lf 127555698237576) (lf 1116971880478670864) (lf 127555698237576) (lf 127555698237576)) (node (lf 14832738445) (lf 1130517865612050452) (lf 14832738445) (lf 14832738445)) (node (lf 108807751456828358694338600) (lf 8707836094666878156880) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112709673787525) (lf 3260777) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 136350985551916) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832803989) (lf 972886379418288198) (lf 14832803989) (lf 14832803989)) (lf 16577896691)) (node (node (lf 10182981059645083369476) (lf 12215148598) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 139653010145376) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 7674674271766769500168) (lf 778323) (lf 778323)) (lf 135805189939383)) (node (node (lf 10604478608) (lf 109955995164736) (lf 10604478608) (lf 10604478608)) (node (lf 98531217821732469624815622) (lf 1130484879457419272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401323098192) (lf 7969930271034297679894) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 17114783935))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 94568469331996) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465229) (lf 1130538756467507222) (lf 5436465229) (lf 5436465229)) (node (lf 16040960235) (lf 9076897081329353392216) (lf 16040960235) (lf 16040960235))) (node (node (lf 43432789794827) (lf 3424633) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857884217955877012) (lf 12214452278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 972891879123910736) (lf 122610110881943) (lf 122610110881943)) (lf 68727329300533)) (node (node (lf 47832446984211) (lf 16644333688) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389107765) (lf 8264961087021922041886) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 7969633027961332547596) (lf 2056395) (lf 2056395)) (lf 66528305946681)) (node (node (lf 29140078338053) (lf 117653516173379) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 1130531058946473992) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 8560118002699601379364) (lf 1925351) (lf 1925351)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 9664200720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 1130517865075179532) (lf 15638143177) (lf 15638143177)) (node (lf 2007269) (lf 9076861023945032040484) (lf 2007269) (lf 2007269))) (node (node (lf 2885804043) (lf 3408207) (lf 2885804043) (lf 2885804043)) (node (lf 368657) (lf 10603839518) (lf 368657) (lf 368657)) (node (lf 1008921229187940496) (lf 114359611818022) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 130307497500845)) (node (node (lf 44531361882121) (lf 1335363) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136309) (lf 123158724870216) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1098997064589541464) (lf 66526426882121) (lf 66526426882121)) (lf 9150688575524852891828)) (node (node (lf 963870386419851398) (lf 963857187447791646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325175) (lf 9150485872852442087464) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 7969732108252646506510) (lf 14832803997) (lf 14832803997)) (lf 16712016089))) (node (node (node (lf 11074084997) (lf 3359007) (lf 11074084997) (lf 11074084997)) (node (lf 3825541129) (lf 774698305040252944) (lf 3825541129) (lf 3825541129)) (node (lf 12249052440094493458444) (lf 1130512367651176462) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15638257863) (lf 8781695115361749106744) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3375457) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 136350717116456) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1130517868027969592) (lf 64327403610133) (lf 64327403610133)) (lf 7449976937)) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 17046683726) (lf 499739) (lf 499739)) (node (lf 136903762026697) (lf 1108016360619688046) (lf 136903762026697) (lf 136903762026697)) (lf 140204444672231)) (node (node (lf 10551960982613777399830) (lf 1116987273641484332) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15369609349) (lf 1117002666804363336) (lf 15369609349) (lf 15369609349)) (node (lf 17114603743) (lf 738672804811276310) (lf 17114603743) (lf 17114603743)) (lf 14020088513050138345532))) (node (node (node (lf 2617434119) (lf 3162411) (lf 2617434119) (lf 2617434119)) (node (lf 10994736873683535806474) (lf 9150485859658302554128) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523106831) (lf 1130538756333289492) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899593) (lf 8707908152260916215888) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447573) (lf 12080119860) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 1130531063107223622) (lf 65426915254343) (lf 65426915254343)) (lf 16577880243)) (node (node (lf 99516339626117) (lf 548928) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 6198817663272125448220) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 7969885227341442498568) (lf 1827037) (lf 1827037)) (lf 9150697582724241866934)) (node (node (lf 15033680016) (lf 123151745310784) (lf 15033680016) (lf 15033680016)) (node (lf 127008023044231) (lf 1130493675550572552) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101272273) (lf 9002983967960930648086) (lf 15101272273) (lf 15101272273)) (lf 17114833121))) (node (node (node (lf 9740205152083120300036) (lf 3506497) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062952877763674276) (lf 109961632350236) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 936838892849070116) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943787) (lf 9076870068527682142312) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961593097067841052678) (lf 3187075) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 65424767508519) (lf 136351656640566) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1130531063778312272) (lf 135804116164807) (lf 135804116164807)) (lf 136905641320629)) (node (node (lf 47832446984199) (lf 17046683683) (lf 47832446984199) (lf 47832446984199)) (node (lf 12685058221) (lf 1144001175227056158) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 7969732107153134878732) (lf 6510321749) (lf 6510321749)) (lf 13872496543862660726840)) (node (node (lf 88255274414891845003001860) (lf 1008922871206674499) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745161) (lf 1130534357481406472) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 8707755005684329529380) (lf 1925283) (lf 1925283)) (lf 3293443))))))
set_option maxRecDepth 524288 in
private def p33021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70c0cd4f738fa61d722b4c75b0d72180a1e9c3a90372222c40883d300f601f407a8feb02223e4c6ce451188163dca287c50f0ad214427fbc4af0a193fd636b861f0c053fce30f84cf1ee93fc60218fef83663e5a7f6c3051f913fae019802f1af9060e1d483d703063fa67e1888a9fcf18d427483d6838f071c7d64fe59f72015c46c807b1fc722f44094fe180ce024a18bc64500d20f9a18ac31506aa0c5a7efc6130f3619b27eec0590136005a7e4c1e71f913f6e0f3821d01f63f6642b8fd791de20827eac4fb07cd3f4e00e8019032d3f4600c81989f9f079c1188fcd843a3f2e536807a9f9318b402f821e9f8f079c09e82fd043e3f160c288591f87237c4174fc1849a10a404b4fbf80da0f9217cc20702ca0bd617c834d05e93ef620d8bab8c2a199a0cfc37106d60db45d5419b833e008c0cd4fbb864a1c86575832b15bd1c7609f81668d5b1c842f9871c8d531ab42f886a89f7318ac32b4fb790a608727dac623042d3ece265857a9f631b5c30f871a9f5f06240a282f706713eae54c8a95063a2a5a7d4c39b061d38de71b8fab1f5239527d6c13f03313eae71b8e309f531ddc7314fa79c6238d435f8e329f4b12e42bd4e579cb2395435f8e569f4721dc46d41fd83ca00dc13a81fc9c6f38dc72d87751c5d38de3bc87731c6d3e8609f816c9f3f058c1794f9d814203aa3f4c13f014200aa3b0c7b30f621fa23aec75d0bf21d82435c8f910d53e6e396872716053e6632087d30eb53e5e05080e89f2b06ac0d280e891d712c43714887910e24044754f938142043a7c8c1ef04c600aa7c0c0571f013e3e17f821e9f1b18e41eac3a907a93e2e1d4806307ad3e2615883689f0f0d441b1827c9edf012c0b44a6d9d462032525c3f11edd291e5368a4b0dde291a536c6f10dea29b27c2c4c71ee93e0e03c884b90962404407486391de218a7bdcea311a53dbe7b78f7b00f13e061d483d51eff01e47bec8851ef723fc4064f7987fa0fbc5f54f7784c20a2a453c4c1121223e44534f7588423dce02083c69ee3180c3da86dd0af53dbe1d481e710a6221410f872d07ad3db620f86669ed718ec3344f6986de0e9a47bc9090efa200e40188f68f77160c3dd4f6791fe22127b2c2ff17293d8e0f281fc9ec3019c0474f5f945228740be8a149ebb18ec3334f578f6a3d5a7adc81b10993d6613083689eaf1b642bd486d865a214c47f886c81e304fc0b440ed81da006c0784f558e221c043014f5386f61a4c3df4f51918e232443f4f4f8f62167438387c682df13bc456884282d705ac00e816e9e9b07b401f862105ca091c10a4097812e006404a4f4b80960f0a3fbc0170fee1fd27a4c67d086d3d0e0378f429e8f174c3e78f459d1e22fa7a1c5070c8a0fa27a0c3a30fb53cfe30a83c09e7b182c0fe4f3b899213542bd4f3983863cde0cc8027021d3cd60ef859903ad3cce15c83689e63166c22d4f2f8e1e1e9a796c63f07cd3cae15883109e53012c0b64f279e4e38bc718876d1c713c9e7938e550ee23992793c7790ede3972459c383070e085a3fec7fd116614aa784c1a51e113c9609f819c8fb71ecc3ed486f91be21ba791c1ed009a00aa790c4af0af5312e2048f1290d3098413e400d801a0004434482592022092624cc4b189215ea78fcf1911a93c76311804d07893c6e32183e890d3055c434852a9e3324044254f1789f610341f14f15881e3c4e31f83e49e2305041b44f0f80920bb40b64e9f83863a7a053c1ab014d3c3646f88b29e1702940874f098af60d4c0db4efd8c860a3241fcefd107d3c1e357829088d711ac422c80510893c1630e86a68f771ea43dd4e9f821e009c0cb48a19d3e2282781c6770d793c0609f81969dff2a640e88a7c913b227477ec913117d3bee0b0815b00553be61308290901716ac2c2846b1016227277bceef0ba53bd67608ae8903723bc40d48b192262272414c8df105121a64588824901320244344ef3917e22ae48988aa9de320dc4604805900a2282405c80b117e174a777c905118122b640188ac916324044584eed84c23b02775c1a70356043a774c6f106ee1ef2773c6411dbe1d6a772c6410d793b8e130828c9dc318f4333467184c21a7c102827e8cdf19bc2f786709dbf17e42fe86bc9dbb17bc2f886bc9db7201c4864ed981523b5e3418eca922319043ad48e19222244c47048e3900a238a75bc3791d6d3b5674789029da71eac2db86b50f953b161ba8ec49da30c64767c35d05293b360f781f106d13b2e13082829d9310d42bd4ec78f620e1c35087c69d4f1ea47534ec58f52164437887bc9d873ab41d3485f90f620de48388368fe71fcc42f825e9d8308041bf827c90cb241c4324ebf8a3212a42624ebd877a00aa75dc14d0dca136a75cc06f07c93ade2c8868f0f7d3ad61588eb384c20dfc1b44eb1834216440d74eaf853a0a9c5204ead920a21ea755c4a70af53aa61938ae09d4f16443de4ea58c3e0f1a751c8ff10a53a8607a8e92910320244404e9f91ca246274ec3a30fcd3a6e09f802a9d3312bc26d4905920e2412749c7ab1d253a5e43c8e95922620fa749c5b903461ad41cc87cf03823a4648d88479192211a747c91312213a3605482829d170dfc13f483b9222244c43c4807900e20ea744c4811d0f16ac2e94e85834216141b781ae8baf068c2d78391037d17562eb854d0ba9) (ReplayFast.packedGroup 6 0x37ac31c8d4f172a013c8138e0700d63674027822d022e000c7e5cfcb2045409e6fc902720fe18e440988bd10b6408e0f390229f9b37146fc8deb0c720ea40278fcd1c0e13841eb888d117a216c6fc863903ce353c811c22d04393f360278df91a9e37ac7e6822d204541a636b8758a047107c55a4fcda04e18e40f382231f993f3e834907c972b37e47e78deb0c7237cc0338dc50752013c8118e0709c22e52841c22b0305408e0328067085237ac6f98dc505fa41b45794fcf9be637e46a790831c0e37ac11883d31c221e1c0278df31a9e420c7038deb1e6e371400c8021204604447e780311fd636dc80c81b309b203a470783af0eee2c8279bc4e11e6d408e6f98d4f2106381c6f582312046093c55f50839be6013c6f590271f9f18e47e750818c2201f283fc11700ed41f6318846707a93cde1d482310c7241d40c1c2fd2059025670481831a9e41e404a4a5f807a023a04ac1831a9e382452f8f37049a044404a4f379bf237cc83e8dc5022237ac79b8fff8846023a79bc63900c6079c088801d007635f408a8d9d0386065c79b82fb1ffe223283ec11120fa02562118094a0fb01841d48111044637ac31c82fd205a217443b888f07ae1384703842920f701040474a5f8306353c7048a5f20f318fc20b83e4a0ef3f6407e506780fe1b4439a904910b940d63a4831494bf060c6a78e0914be1e8421190349fb7419c6be812b1fb6367281acdf91be637ac8378df30f3e381c111903507a7018c1e94fdd8082024a5cac2fd1729297e70481831a9e297c2118fdc9ffb137426f8ffd03393f76126866e8feb18e403181e70752026c7ee88010ffe1fd443b88bd1202223c42d881f07ae08840be80fa9fb708ac7ed5075a0b60f5a839c63900c60ea442e8877111e0f5c26e854789a2151a834c0fd20af3f5c4444a5f9be637e482b8a5f1b8a41a433784291c0e41cc6f54fff9ffe0882839c22b157e1ddc3b88e0f1c22184c31e8668a0e315c42b58508a0df08ac55a50699bd6108c6be8a2104463f6c0958d9c9fb718e403181e70752026c10e8fdb10aa21740dc890110ee1fd444783d709ba3eb40cc8db7027600d400b4a5f9be637e41d4817100c241a46f5863905fa297c2148e0709c22e561eb888d117a216c115902c94bf37cc5ca8a3914be0cac5294b959bd637cc095822b172a41b67d4839b20d70d74145428184c20a02834c0611be60ea41118deb03ce18e417e821f10ba21dc44783d709ba138470384292001419e01d81310119415e21181311441411601d8131011d407e2119044905723fc41541839c12060c80f505385fa087a823c04720a5410e44690470e69410627e830b033540ee185833a85bf0b7c16b836887a7405c82d807e8307060c3d0904307a501fe0f3807e87a7060c3d083d303061e1c7088df3023a35f408b8d9d0222015c82b8deb207622320c1d0410305419626e875ca0c704f40c250618366075a7eac63f08263f5282fc1c3021d4166259857a83070f4c02b81831c2237ac82e8dc520b200b40188feb204e36dc70381b3202e137c0788885097a136447f8e0f115e1da42955059a0b237aa79bc3a907ae137479b505d87520c147f3902d20b73ffc44650598306384402b807b0c6a4072808c8ff2021406e0f3863500ae044408b811d1b3a35f482b901b1119415e1d48fe71b8a070c7c950558c22011c204905388b20f127f7c11d1afa00c46db84591fdd40f622b84490af513d630a903c8307060c1e9cc4b1bf1060e6f584f51c0e015408881171b3a060c8298df28307060c31c81c780aa3f3a0c1c0050306071c6e241838c72015417e84e1030a060c41788df07a5071e0188db71fd606cc01681c701e22c8426c87771c1d414e8288639075201540f3821d10ba21dc44783d709c23a7c6e250518c720ea417d830b205a371442e84e110ee223c1eb44f5823a35f46408c7f0c2a107c02383c5078e115c22484c70af613d42ecc5d90a913fbe0218111022e3fbc6ce504f8e72180a826c057202d412e3e186a4a03f410480f504990ee23d2823c8bd11e523b647f88eca08b18543365043847e37ca820c22d1bd540fe204866a9f1f1e4c707407f8c6e3e3a03ec6770d4d000603e800100fd40f62048666a0770bfc45e885b205940e626e82fb033940de36b87c30e31407e7048c4b203d40d63c38e10a06709a41b4503183ce18dc182821ea05f012c812502d83ce18e410f502b83ce18e410e5029920e23042e75027805a00c46db84d10c2a409620f83c6a043079c17e821f2042214a811c76500ae1dc43bb807d1c22383c40a88130c7a1b5c43b88bd111e216c6f583a903ce18e410f83d705f613743af501d83ce4072810c8ff101a01f280fcdf91bd618e40f3805700fa4076409901b917a216c10e50198366010c0785017875218d426f83d6a02b192412850138da21cd2808c1e71f6d3f2617e8775059221b47e4500f8032187c26783c6a01b013c805cdeb2013079c10e5007901a01ea802c2551569400e2f18544a003178c2a44fff917a216a27bc6070cad001e27b84f30af5000e6f5806f1bf218e40358d9d0006000400380091fb608740dc885d10ee223c1eb84dd09be066c7fec30b1c21071e0188db7027e3fac0168c8118fe04440d981690996135c1d780e9014615ec28281c69ff71a942fe87189ff3)) (q (ReplayFast.packedGroup 6 0x410c6e290411b6e00c481d8e111026403470784cf2005403630487671f71204e02b800307ee18ac12188d311b223fc45e8853102601e4806901aa083410c6e280051be637ac6fc8d4f00ae000c1fb862b048604fc268804b0a8a03c40b682e71c1e18248208e110ece3ee446988ff10a6408a820c1d12081410e6f58df91a9e000c12183f700ae3fbe82e8e0d9c221b147f786411c1900166a78fc50006090c0018abf0eea1dbc7078e110c3e133c81b80049fdf000c36486c51c1638347eec6770fa61af27eac6790af53f160018fa38c92094a7c7cfa310293db626e8eb98eba1f4c704c6c51c1923d600183f7048622140c3c8ff101a01ec0008fef000b1b247054003800a000c1f58e090c7e23d46f5805f030e382475c878f1c2218dc0f383050f36383c36887650f4a381c271873511e2237c42c821f000a18fc00183eb045a13fc6a74f4794da01d275cce0909ea00126cec06f1fa923d675c8dc4916b045c03a482180de141c1f3478d80be3f1a281c59b09b5061e0028e090c7e000c1f5818709ff01a41f241879bd637cc002800307d638246a78055046220840c3801900de371417e84ff1c2218dc3cf8e0709c61e347e38e0f1b6e185426c83c689ff061c012801910423824002863f00060fac6408c7f0c2a0f1c1e2859b116a13fc281873b0af610cc30148b5800a382400183eb204d208641086151c1120860028e090c7e000c1f5824f0cd91e3611880550c6e1dac8334187800a000c1f58f131c1100462d68f46800b38246fc8187009e00443b288211a9e019c6e28deb03ce18e40028df30f4a1e3c3cd8e071c22383c2708305208500164108d4f0f1a0014703478d830e20846a78deb00ce371417e8df90c7200443b2804f1c121e343cc8e111c1e13a4368873511e2237c42c9082904300440c3804f1bf2000c70483f51c0e1e943c68799205e37cc7088e0f1b6e21b46f540118022353c41088b51c1120866fc81870022353c6f5863900ca36740338dc5009e0ea47048df30456060c42e8877111e208431d863d1c1a384423384e907b100160c38deb00ce371400c8df900060fac7048615078a0f1c21c80049043061c0088d4f1bd6019c6e28df305fa37e431c80651b3a013c1d48e090456060c42e8877111e23d47b68e1109d20f642338e0d1042184c76e8e0f0f921b443b587329edb382441086111c161b0470687d31db9208600183eb0cce3822008c187009e00646fc800307d638246408c7f07ea381c30a902f078a0f1c6db859b098e0044312863b0c7a37ac7068e1103ce08b43fa821d1b8a215c03588ef1b3a208408b846701fa026c6be84490bb121b6164876b105d061e6fc800307d638240c3886d0f4a3db2436c1871bf221b47038e091be61d946f580630c7208ac7e28e1109be0bfc03f885d10ee23d439a86d11f1d3f163c38e0890db061c3cf8e08905f08c417f886d00fd061e6fc800307d638240c3882f1edb381c1fa8d4f049a3f7240ec8ff103920be704882f116b093400183eb0cde3822417cd4f1c12000c8178db7002237ac31e8e11045a1fd46e2862500ae079c31d8e0d043a215c47788210c2a0fac41780471afa047445a81b90386367404d80fa916b000c1f58d4f1c1218540088deb0c7638348178db70c7a384411687f51b8a20bc00e85f7190231fc0cc84f31eda006c26683bd086e1762417cc8118fe0f141e3859b098e176422386c11c151fd602b813d0a51176600385d90af514a618284e91f8a40b20c3cdf90fea37cc6f58e0700060fd46a78e090c2a0fac02083c7078a10e40028dc5045612f431c80630752004431d863d1c1a384426f877100fe217443b888f116a0f6429484670b9236740e1812b03bd00460018e090c2a0fac3334005845612f431c806305fa13840c18fc710aa217442c8db7120221dc46f84d9103222d44178e0f030a061c3bb8005002206e429485c903be076c0888131035a030c6be47f58fea37e2817c615205d1fd670486150fe941ce0e181988feb1fd46a78deb1be608ac31c806303ce000c1f58e09210a367410e885711de208483f86670c76383423380fd013641ca842c7f51a9e421400183eb0256023c00d905ea10f04ac04750859c1218546f580631be608ac6e2818310ba21dc44787f51a9e18e41d4800307d638248428e1109d23f1c1ec8db714be04ac6ce84671eba3832842c00307d63b84704507f822a41ce8228d7c8feb000c1f58e0900e6093c30a866d0c7a1fd4708502f89a240ba3fac7f51edb178c2a54871922621c41a447f59be613442678db705ea383c164876b15d5025630a8f6c8007382404a804f000601bc6f58dc503ce1fd427a87650f4a1e3c3cd8e071c22383c182863709c6410e368873511e2237c42c82208feb01b46ce80691a9e01bc02787f4a04f18fc1f04b958cc2180a3facdeb1be608c46e282fd0fe913d631f84f48feb079c08b800114da0862001c095009e38246fc8b950006019c6e28deb0fea18e43b287a50f1e1e6c7038e111c1e138480b86d1203f0c1482147f59bd6013c0338dc50c72079c12683a90fea381c27083d7111a22f442d8221060a384431e901e8feb37ac0328d9d009e019c6e2863903ce09342148fc1022204c46be87f51b6e41cc1108fcd85f60cea3fac13d006a1fd2001ce09012a3f340358d9d1bf2) (ReplayFast.packedGroup 6 0x1ea43de43d987520f623dfc7a90f7d1f3e3d587ce91071e0c704483d910620f2439c8c910e5226e46488c690ef232444d480190ee200240ac87710291ffe45e87fe911b22f44464831917a20c244cc8e51131224e4728892912323e4448486791f2219a33ac9070ce9218648388608ff7241c3fd4897920e225a2aec9130ab922de46f88f084bf23bc12f4819920220623f8c8ff0fe11b5647386d48ceb237433a45ed91a217b2451c8cf0bd921d646685ec8abb22dc2ae487391761572430c8b90ab912b645184ac869321d41a447fb90e60d2212fc86104bd005e3fd80168ff31fe400b47f18fe2005a3ffc7ff002d200640080169c1f1f0c30c8ffa9c1b17f43524e0b8c72018c703c45f07a937e632183e09be7017483e4deb80c640b26e2c3f5209936de0f68fb491d71ed447541fd8c1a07f26bec0631f1932060378f16916707b4459414b8352052a371c7b50dc506de0d281b6842f07b410b421583da0852109c1ed04251a063db8680857b07c415e41cd834e07323e3c7b10f8d31fe1be8ea69043191441048db8b423b1a457c05d00c6365a442c451078908761ae83570621000e0018df9043a018c6f54853895e1422001c853000521763f687070fd5214e20580049067102c1f2479d8c8a0f92001c00500d20f946be80028e6b105403485d98c860f9218bc41509f20c5a294c61b208d13361cd8eb4843b37e4001821d0eca133470383f30ef21db43b98df31c22383c36b8deb0a5208bc82843e790ee217210fc233203108760018df9099a381c1f9821d0c560ea46f5821f0f3a0f9c00183f3000a18ac1d48067027e3ff439a43e780060fcc3158df304660f4c70883e72022234a1f3c00307e618ac7dc818709ee18147078e0b09b240da10fcdeb000637e42668e0707e618ac1d4821f07ce371427083d7111a22f442d8003045e3fb42ec43e7843e000c6fc84cd1c0e0fcc002821d007a18ac1d48067027e3ff41eb888511fe22bc29584bd01e205b419a83311066023210fcdeb000637e42668e0707e618ac1d48df30466087c6e284e120ea406210fcdf31bf21334703800307e637ac11983d31c22001410e862b00ce04fc10f88ff11a6061c1f3421f83ce0ea44298885043e40e41eb4833839e3c02266c21d09a200147ba861b1c161b24001430b886a116a10ec0031bf236dc41984cd043a1d943b687731c22383c36b852900060fcc31583a905f60c2c6e284e120c63fa41eb452991b6000a10ec529000637e426683f31bd620cc31583a9043a1e766e284e10e6b1cd41eb421d8f3a3844185800307e618ac1d4821d117a22347b683d68f3b000c1f9862b202e1cd644688bd043b216c0f3822f043914a66fc84cd106636dc29485d98f163842294c00307e6137c80b888511fe22bc29584bf0f2e383a266c0030f3a19440028e07000637e47f98e0f106637ac6db862b099a41246e2813d0a5238443c890148a531b4427483050e6913360018e071bf21e741f588331bd636dc11184cd1b8a04f42948e0c899b00140018041190231fc3d186c91c16186c7c28f75078a133422385d88f3b20cc7038deb000637e43ce8eb91b8a3edc117906700093fbe320900c9f6f000c1118fee9d731d9470380031f6e383c3b38e11061613f475c4fb7800a3fcc703479d9066381c6f58df9211237147038fb70f3a4054001479d800618ac1d487910f3a384470786d109d2407c7f350899bf237ac7db8005209301042108fe0a02b08bc55f4fb78446079c001862b202a383c3048fb911a623fc7db50159fe600127edc8891fae03fa7e3c5c31e8120ce6fc90891c0e37cc6db80030c5637ac11988331b8a13847e34833800a000c70383f31be637ac0208067106602340888fda906740540014735830a1cd48248832a11336dc6f9800500063fcc70782c905ea19246f5823304a22aba842cae721070f34572507f84661dbc03f8f7b0cad3ce6033812b1e71419e2108ab4a0031e8c80050539182229648388a490db0ea443650439eae41062bd814709753ece26b8fb2a037079c10f501983ce18b4829500d8fa61d62805c11300f1382630c90369a9f012c01548db9f3238220c3c6090ee63ee2002cd4f000a236c00183ff048637ac805818710a5402e001862d0486402a7e4c03100f53f161218ab490db13841eb43e78f06383a002ce07201a1e8c80680051c0e3f146a78003048637cc1f384f909f638446e28301206a2ac21f3d00d000a381c6a790191b6e101c6f9886d1f9201bc1f3486d8c8a38446f5805510da406a7e4cdf30006090c6e28deb1f92406a814c64307cd40660028e07080e134402583c70bde0f82806c0051c0e3f146a7900d07d6406427c8e110006090c55f87671c1e178c267854aa033381c80683eb200140360028e071f8a353c0018243080e2ad26bec6431c11236e02a8dea902718b4811478980da0fa2002ce07000a353c6fc87890eca000c1fb824300623f94304901a8f13381c6a78df9000a204c6e2805700060fdc1218db70f12384426890191afa3fac08e8079102a21dc46d900d20371e547075003823a01e247ad0291149204e02b800307ee0ea447a8fe70f123842002cd4f1bf2015c00183f70c560ea47e282431bd600146f9881309ba0f5c44688bd10b63f348164813800a37cc6f58df90006353c1fb8fc50486))) (q (q (ReplayFast.packedGroup 6 0xc146fb8d9e860b18e402f84e107ae222c45b866f0eca1e3c6d48305202536d66cb906f1b312e6e8068d9b1b2e18e46ca805f044609346cc818310b622341eb84e11f6929362a380031f0a000c09d85471496293404b900d1b8e292c806813b0006151c5268b9b1bce1e843374a4d84460934526845f1b7e2c7427085491ed92936126900d1b8637a4526811b1b6a371e70081311c3536d602c8223049a37c417e821910ae3f5c07e809b026235ea525c5471496365c6d0822f156a292c128813b1b2a151c80a8db51b3536e680d905b07ad36d658e84e12002367a6bcc4d1078d292e2a3813b000640546da8d7908be292c55a4d799b26025c0888b9b1496372458e80591bea382c6bc888f02fa0f9c1104db5a02a151c09d80031b72046c6c98059044629740988db5163a371c6e4c6cd1bdd371e6be817d1af136d66fe8de91af618b404d8eb69b27370c22f8dc88f1b2c642a3c5471b2e151c6da80031b8e1e346c98df78f4a19ba6c9c547000636d46e3900d205e364c7f98da71b36366417a82c921091e3609d85471b2a000c6da8dc7201a40bc6c98ff31b4e366c31c8223049a366417a82c921061e326e3cfe51b4201a481486c31b49370631c8e9e920f40b407e47f980821e4630a83c48a8f151c2a48db48a8f40546da813b00063f9c02c8dc703ce37d47018097022238146fb8dfb02623704525809b045e0ea422f80fd1fae222442b83d9044213a40bb8e1d0ff21e4401a8547120d37ee04b81111bea000c09d8dfb1fcd381604b8dc71d4e3f9c0888df51bf701640988dfa9c0740540018dc702763f9c1118e029bf7370404d8dfa9c070164701809b1c323702701cdf5023637ee23e8eb69beb18b431c8dfc9b8f37a41f78dee9b8336041f78d7a9b6b000c6da8fd91b3e40341f68d9a9b6b000c020813b1b82405447f8dc70c2a093402c8097022204c47fe809b1e5a36d41f6845f1bda385c31c84e901fa415c1ec4db58c2a3cb402c8dfb1bd237d47029023060a088442b88591fae3f0c45b80fd20c638046da863b203219b4701876520253cb631e878f0cd937d631286370cda1e3c7024dc1800604ec6e08dc71bea01647fd811b1e5a04c47fe809b1ea60fb422f8ded20ee060a7a9c09b023601646f482fd0432215c7eb847d01f93cb608d8dc71bea3d4c1f68f2d1bd93d4e6f48f2d85fa41b450e4dc1808201a47968251012529366f88dc31bd20bf408d906d149936fe02e8dc11b7e08ac7a94dc99b7e016c6e18dc9045e3d4a81cc2b3029540de31e878520d140b67eb87f8a04713842718e04a0430f141e1861f09b5407e04d87f69c03118422f8e00a0331364752501580d20f8a806c0691e593ff66bd83ed1afd3fee6fa8de707da08ac6f64fef8b8e07326facdf107da37d26e3cdc707da370a7f4c435014d31f663d8c7d0af53f9e6e483ef1b853b461cd8ed09fb70d7418c413b808204ea7dac5491b3d379e6f4822b1be136e622f8e109af301747ed8e0a949737f41178de88277019c0018db907c604ec0498067044609346f38d991be2046c31c805b08be35e209dc0670126019c1f180030276292c0474f8588be2c62525c1111f0a292a09dc22300ce0f8c001808f0222411423e813a9af3402442b8fd701fa026c04781311af1292e1118a4a915f147458e413b9fca04ec1f788af1bde3ed46c04a4b94963cda7d7c05b0c5a4022525ce110d9a37bc31c8faf149635f26fbcdf707de37c27f2cda107de366a70cc5291c313f666cf83f91b413ebe02d90091fb203fa6dcc0031b7215247d74d7d9afa416c6f545498bc61e7c2a44faf800636e403383e3011e024c088813104463ebc7f28b1908be3ae46cf8d970c760f4c6d486cb1b461e1c30886669fcb0f8c6cd813b08c2380470dc63b1c36184433b86bd0cce12043f08b1e9f5f000c7d783ed115e367c6bf8ded1f6f117c7dac09b0c723ada7d7c00308fa04ee6cd8d7b013637a402d813b01fa04fc7eb819d10ae3e3617d82189b7336e403383e316323e16708845f1e6f1b346d04e1b9e6e35ea6dcc06707c6023c70d847d1b713dd60e98ae89c3723fc7d681d309a2150a6dcc31b00ce0f8c47f8f8507de36e47f982f51eea386a7c2c06707c623fc18d8db51fe60bd47018f7585922b927b6c8af1bda3d4e31c8f3d9d6a35f270cc6cd0d96386279bc2811bfe09cc565481f87360c4209dcd9b1bd236d46bd81e700b600d404d80fd103e3f5c42b821920120bec2f4819d02761fda063c0c700553c5e7058ee98c723ad2763cedf1fdd3ae622f845d1b493ade07e8fd9201123fe47f8dfb07de384a75ac88f07ce4022753c241045637ba74fd077044138463668dfc9c131e7c04a4a4b8372244e17d819a920f36e41f78db4920320a400b48ff87f20fb46fe48f9827e3eba478c637149515a6320856891df0fdc7f248e784624082472c62d20fd20be02a882e91bf018c79b48dd80d63a7a0c3c3f3030d23460288812919f015481148cd80c64172464c3a91fcd060e0318182918f079479e48bd8f523d4a0d7c1a1035d06ee0d181ba8383068c0e047c18f521f020fdc1e503f507fe0f281fe836306840d841bf834606fa0dec1a3037908860f382208433079c10c43d787520f5a10dc1e704351f463d587d08f9b1eac3e647cb8f561f2a45dc7a91d6d22e63d48ee88f7b) (ReplayFast.packedGroup 6 0x10a66c880911b523704020842901253706090804f00d201947288e291f6e36ca6d4cd910242024410f8e4100821084049804f00d201947288e291b66117c117809b1cf637043d28fcc94771fc440b80c48c4f04ac04b44298852189a39ac427085228ea313c6cd1cf5177e6c880912092087c7208223048e093470f8e7b1c52182c3168f5310923a8c7d78db31b460244213812d1e7a3204728421f8122177c21486270e6a087c6f180411ec1087e0b8821f1cd236a46c881210c4e177c18d824b1c3e0a04714831504de0bf451e4da98c4e02442ef8429063600ec714873504963d846f1831505fa3fcc8178e831b7a0bd41648adc8e6b1cd418d8091209238a418a8de311170bf455846279c523a7c0888735043e39a404885df0852189c70e805b1d6e026c70d4735845638a210fc88b1d021cd4714822b0122177c2148627043e1d9433784a3022204cc09680811b2236cc78a809b00b639442338eb691171cd4714822b0122177c2148627043e1d9431d866f0946199c1258133025a181470f8d911b663d4c02d8f368e6b178404845df9cf6222c73d80910d9a39a42ef84270945189e0488da91cf6189c3158e810e6a39426d4ce29012210a46d4421f812238a410f8e7b085237c46d4c6391b5137c66f88f2c9ea700dc1378f629be302447a98e1f0c1e37c27a9c21f1cf638a4115831b0122092c7b98de3062a0bf47c24f2d843e39ec714822b063602447b68de3062a0bf479688551e323d4c70f824b1f0b1e7c5cb4f53843e39ec714822b01223fcc8178e831b7a0b247a94f6d843e39ec714822b0122367472880632012215478c8f6c9ee710a401f824b1fc13db610f8e7b1c5208ac0488ff3205e41247418dbd04960b2470f8f53807207fa79ec06300ce023c016803f0076387c6c8826f1ec63cde80888489e5b017c17e901a843f024410f8e5100d2105420b421f8122108410f83ef1cd204dc70cc5df0945087e0488ff31d0618242108e2900c618b4115865711a63a8c70c821e9be33fcc741488b826e368a208c2b107360c4a048cdf1111639ec20880909b93157c28640919be201a40488dc91c3e3c5e01f80929d730dfc765488b911637c2048cdf100d202440458dc91c3e092c20b8e7a9c333ebc74f4df1812239d47288df11cf60fcc78b8eb9044638a474f8b9b1c313c5e09880909d733ae46e48e1f007e3cb410a837f1e2d3cb66e486231c3d3c5e7658eb89be33ae47288dc91c3e00fc0488e750496185c10a837f1be20fb473481331d9537c60488e9f012238646e48e1f0496185c6f88e5101220444098845f1b22026c4898e811d8f18ec3354eb99b92387c01f8091026e39a43668e7b04963a9e30b82129d3f04ac6d94df18846107451d4dc9812238646f881f3012239d423981311b220a041378dc901162ab26e4cd9104de07cc1408dc89c3b117c6d44dc99cd237245654e1b8262364270cc1371cd1024602080911c3239ec0338ffe9c330104033808f1c2310746d14df1844a38a251dcda31cf5105e3628df0812302446c8803b147639440348e111cf6105c0474e119476394403480911b2200ec208808e9bfb11d45124a6588a239a251dcde3147636cc0488d911cea0f2c2878a651c52138402c803b0c7237f473d8e11111e0f9c8048223012d38465268e059cd218544424dfd8c720fcc1178e1094cb37f46f184e11b66117c08d8a64947702446c8803b00ca02346f18e751c0a38a41f58a3b00be088c70bc4e10c72384675a83d69c0b02446c880651b3300ec0474a4d89c20fb41eb4091949a36cc048806520f502460488a3b88163942048ce751bc629346d980651b3202441e584e10a1e28ec2118e7b045e38a2701c6c51d01024609080911cd136666cc81211bfb10747344d998446378c7148dfd1c82091c1268e1f1cf600dc13788c7109236642088e509bfb0c6c17e8315143929366fe81151bc639d42058e510a1e2932700c623042937f608a8e751bfa378c80a8a4d1ca137f62878dfb80d241ea6fbc35705050246020841d012137d63118212911701a483c47fd8ffa222a10fd07b043e019c6f14df18bb23a026e4c3f907da39ec6d4ce5100d23c4a6d2c03f0119213e032808e905320a442744118822368e3668e689b43015411a8fc89b3f1f4c7634d9b8c72018c22e8f3c9b3318e403190109b2f0e741894d9589721b7c0a54d93857e05aa436c06110d936062e888611181244e02e8fce91130ae4475422184d2180a09dc4d9079103fe115818281fb03f4001813b01fe367c2148f3681ff03f46cb80030276365407f8d9b07d61b3436586c71b42368c6d28de70f421e1c6cc8da904560f4a07fc4171e6d03f609d800301fa108c6e440fd8276108c09d83eb1be2000c705888f07ce22247eb863900ba117c1e5811b173603f407f8221122608bc04d8d931b0205f40988a289227244c07f4df1800604ec20584231c2137be0dc8de98b92076a489c1b9122608826f3c63b0c2219a26e3c39f06d1370e033808c9b7f0ebc0b44db580ce3eb26d3c05f043d365609d84230276088c1f58003116e36846f78b9b081637f25cdc05b1e2d29362708a2894971e2c7b948b78d9a000a3c6c51d1451151e0ae814a860b18243ba86568277151c09d8003149640345268d951b2e366c3c68eb90c762e6c6da8fdf1b4e)) (q (ReplayFast.packedGroup 6 0x36f401881c68eeb060c10f80c3007235cc809813f1d061dd430488ef005e36440508f228307060c73d8da3018638a40368e510c7200e46b98055043e01ac6f181831cf60fdc467885b2011233e10f80391ae63f8c446807b10da00bc73a8d911117188c20c888490b338a46f1821f1c820c5444541838e6a030c714806d1ca201ac6f18019043e185c10a82bf119e39040c182fd10b221bc19687651ed5233e30b87351ed6030c035806d043e1e9482341ff82223862061ca531c5200e46b98db300a2012c0618d91119e07fc73a902f09a239ec6c98e1f0066234470d807907d60ff45328f4a9c3700e408b8d7291a3203475188d09b2738a4529804b119e07fc73a84d1018636446d986231ff635e41e384511ca20fac5cd8e68919f294c71480391ae608a411882351c3e390479e8e7a83ff030c6c88a531b6600e46b988cf1cf63a0473481191d6e07fa467c0391ae636cc1ff811703ff07fc7ff440f81ca05aa0ffce29007235cc6d9880d1d4607fc4688e7a83ff2044786880d1ece030c6c88a53009638a46d987350c7618547408e691d6e382c7288409078e12f41f084dd0a561d947ae40c394a6012c7148db3007235cc2078e7b046a18b470d90191d0618240618e7507fe1dcc7ec8f8f0cad030e2078e7b14a6012c70d90191d061824714862d007235cc11a8db30226026c26883c70786188c21c8e1f0186215446740c3807235cc01788191e32030c0ff81ad1b25386e1f58e29007235cc6d9840f1cf618b411a8e079fb2386c406440f9b6600e46b98113005e294c7148051205e39d42078e510c720fd4757841b1cd202447034eaf94a640bc73a80391ae6103c72883f51c5218e430a87350c7636cc028866b0446135e80e8fd8881f1854529902f0e6a18ec0258409078e132c207856b1e260f84037850c881f294c30a804b08120f1c26b85df0e6a18ec6d980391ae6044c04d802f0152014422d866b044601d4407880d10323a8c7b9840f1c81294e71480391ae636cc0288dbd0062408c720823114a6044403a90571bc63abc31c862d1ca2414473d4eaf9b6600e46b980511c5236f401890231c8208c4757505d808a084a82bc80d1d460bf410c4eaf9d5e39a408c901d00e9413616281fa94a7294c7578e68881f38a401c8d73046236cc028840e9d5f36f401c8d73204639047148231006236cc0288117209a01d473d880d1d46103e80482190c720bf47288de3081e3812529c0391ae636f40188e29204639041188db300a2046403a880d1d461cd482b8e7b0c76402410c863905fa39446f18d9d1cea0fec30a84090cd6294c127831d1d5e08045225057a09a36f2811cdbd2046413473d4fcd8c463f32826ce29007235cc11a80311b66014408b8f471f5d408e71480391ae6413470f8229006236cc02888b51c5200e46b9904d1c3e08a40188db300a2203475181172012408c31c8e831ca2184c3cd873508123d72826cdb31c5200e46b98117045a092430b803100a201d4407880d1d4640242f486391ca219b473a904d027a378c828c06f1895413641280391ae600c471481e71b6601443fb809b1b22011410a82bf05ca055c25f8e82a04708e430782cb204541260248f3ca08f39d4728850f1bc6138455d502d8db60af2703c0391ae601441f584091c0e3942811c1ff1c2338444285013809218841768214a01b011c1e14417882e1b34805c4051cd135e62038d789fff00e40008d729ffb182c7a94ffb8c4601341e44f4981463d227f3c3eb1fcb18543354fdf8bfa17c438f4fd9805e01448054fd7827e0b8c0b64fcf823a00027e6c04d078d20a641481fe9f9300e40918d729f6f10144424e0385c6059a39ac7351c0639ea39ac0391ae61cd4091811d1cd23644740c6150836221239ac21f1d0200e46b987351ca2015c7db824d1f86203475186331c513f0e01c8d731b2200bc03a4fb79d021cd47288631007235cc02b821f0c2a38a46cd90091cd2216c20d8fe3110a01e40178d909f6b012c80c4885808e22127c2c12f20bd3ade01c8d7307f640bc73a4e1d8c2a177a319c63320111cd67408e1d0e6a3ada70ece1d1b653dce7b6861500963cf41e28e1f087209bc0624f6d807235cc01680330062387c6de8f3d8492185c74fc2e30429387601c8d73022e087c7408e9f1b22387401680330062387c6de8617205e39d479e880d00020fac1fd88851cd13cf601c8d731d4638a431988ce9be30b1c6f84f2d8c261e4c3334eb78d8e39a274fc0391ae600bc70ec0391ae6045c028821f1d0201d4714880d0c66386e75188ce9c233f8c03a4e0580de3c4a39ac63f0e6937c630781fe8d0310cc34048299052055a126c0470499370680e80788e6b103c7df466d8c7e1e94209866c8bbf10241e2442981220f52126c0391ae60fac1f88e04843f00e46b9822d1c5102467be80768073024439a80390446093409880968073024412680391ca201a420a904480730934048821f1c8200e473d81311f8100e6126803b0122087c7208429004201947148db31f5e215478c86cd1cd2109c0998097048e387c22883c301d613441358dbd0072231a214c24d007638440478133024a38a47348db307de2e6a126c4290446087c7208e290bbe378c02f824d1cf618b41238e1f1b2200dc1378f37118d10a604884291cd2109c6d4c137012d) (q (ReplayFast.packedGroup 6 0x4294345808b124e11e405a8c1c8d170fac0d289870d1611dc60e8bed0006333c05d90a0a16342ac21190afa15e089411c8be0a15f31e41168bdca15b106c20e8253135642ae855823b045e31e2855cc87044a329a854c1ab035200ac2fa85790ace0f1422d836306b20a2c853c12f1dd521561a88363050606a40d58c29195600ac0f685f50bf6322c13782251356429467089b7214e428c42a8f191ffa3d4c693860f0cce1e4c69a50a783da30a41a88363050615e42b390a7136a116c20d841d04a5429e0d2898703da02d4493808b04a6106c23b8d00a14b0f94205840904a5428e31c80632011428602b8a64a13f09c460848d991b23f8c84ec1ab034e000404c8111021e30223fec4df0ffa405a43ec0bf03610f9e23a8581017e06c41f3909490d7160c76187be860f0e3c18383a710d621f284dc7b70cfa15ea84cc1ef0515425e0c58191005542562c08440a1271c0c38986028f3316b43cc8f450ba142462fc85ef0e3d423e2c280b28f330e5c3cc508d890616ac845c5850166422677885d2a10b03840db50838ae215ac286507f838241f641f85d081670de405981b0a0f30e943f6500b8f52402a7a4cf490af50a4e1a7834b1ef90a3e1498357051d402e80587bea0ef087414650758b0622e2839c3990b761f3a404c8090f010b4e1b981f506520b4a73dc14d1cf541be2c687be8dbb1b7425d42ed8dbe0bb2783c0f31e0d41a61a7834b069a0a34833c7d30621418e310861d0f8d1e662d68798917b163445e4441885e110282fc4a90a3213ba47ec5bf0fb5202640488fc9e7b16cc79e50518dca31fa823c3930f993dce2db8f7291f70ddc37c87bc81ab173444d88fa81930354064503f84c20e8c14850258b720e647b940c9819200aa811c2b105e540662b5845aa023186c1e3500b90e62432803c5bb10b13ffe2b8845a9fcf1efc7e4c30908793f0e217843c91c323843674f8f8c3e0f127c1ce8f0f9d3df6083828a915320f44544f738d6a1f3a7b6c9050f793cf639387cc9e1f09f475bc61d04293abe1be85910d061efa74dc20105e13a0e257850a9cf71b941794e75885e11ba734c14d05e93946486889b0b99390606e82829c5314742ea4e1f87321f3470dce910381380632283e09bc722842344dbd922a36e648288b89b671f3c450846e9b470d7413f4d938b121bbc3de4d918b6e21626b9c6ef18fd22d676a87bc90ef1cbc3e64859872e1e6639487cc8e6b0f9c21f441782120a421f3c89910710c2643b890c849b10dc2bd421f82e21c8c18941ff80de0f8a0a3c05507ea18e403d8f7d07ad030e30a903e8133014445a40398e6a030c1f381831ca20c2401c8d9110b100e604c8d910e6a030c1f381831ca2105c0a3863b043e00e46b9824d07ea0fc473a8e691f7a1e943cc8e411d0637c44288fe303fe3f0a04cc73501860f9c0c18e51028e18ec01c8d7301320fd41f88e751cd2071e3cf8fbc8133051c04c8e1f0492390401c8d730e6a030c1f381831ca238a431c81c71b231cd406183e7030639440a380391ae600b40198031005e3db470f8dbd1b2239040f6902f014209347148e7511be378c69dc06b1d350f9e69d8147083639a41f5821f00720f9c6b94d3b828e102472883098612203242cc41710b129967a9811d1f05105e39a8147018600e46b980571ca2103e2048182828f00e46b98e7b028e013c02b84171ca1051e73d81471ca2030c036841687cf3f2400042ed82820af20a3c0391ae639ec1fb862b028e0f5c44783e714c9051e06180391ae634ec0178d910142051c70f8623006236f40168e7b07ee18ac0f6821f1b2600ac09f8de309c239d426883c71ff610647348123081e0b8c1768fff1c823a0c7f188d90609103e20782169b2700e46b98d3b006236f40168e7b07ee18ac0a38e1f043e030c011806b1c52378c40984e11d4639d446984d11e1e05b474182e3060a390269dce7b007235cc1fb8859101a3a8c532c8131c51233e035907290b3087c01c807b1ae519fe019811d1f063ff20a3c03903e6094c04cc147007235cc39a80c31c52015410f80991c3e00cc42c8079101a3a8c33f81831026102473d48598e6a030c33f81831f92402a3bac1111b81072e30981ca8cff39440a380391ae6026470f80331c52015410f9007061338a431c80391ae6015410f9010839718ec3c98668828f030c39a80391ae60fac0c18e5107ee051c73d418380da17620a3c7350c763f9a04cc735007235cc0c1809907d6176472883f71cf618ec30b866a8133060c04c8e510e6a176420484171cf502660c180c31a7634e43ba8e7b0c2e29940a380991bc619fc16a82dd009a084c7c8836903960c240cb467f8eea39ec30b88ce8133051c01c8d7310b236f40188e290752060c02a81e7043e04f403d880f0fee0264791414794ca00e46b988591b7a00c43ba8e7b0c2e1cd431d80c31c5218e40f68055043e34ec69c801d042a0b5417282dd028e378c0a584b300f620347b3886d204a39d20a3c1470dc6180c33f828906d1299601c8d7310b236f40188e290c72071c72048598eea39ec0c18e2900923cf442c813f0c7200e46b98055043e030c0e190731e02137417d8db88eeb1dd45328dbd00920b8c7004a659c5218e401c8d7300aa087c0188fca94a7188c467c04d04291dd67148639007235cc72088590eea) (ReplayFast.packedGroup 6 0x2136019802f182118361b181a906a206ac791827c89f3015c7bf8dc4838f18ec306400b812a0d8c0d48351035642e40058f2304fa01f2005c095217219dc00583eb06c606a41a8835f0aea06ac30d8f2304fa071c5e78bdd17da09bc01b823b1ffa0fbc1fc8121109a2fa45f8881b0c86060c8148bd3027213e478a89270872180c1e086ab0e021b8a0e3c1ab0352002c79190b907d6090c1fe83f7183a3fac0018ccf1ffa060c4288c411fc6026203ac80f00e9002e0d481ab1e46002a029c6c519c9002e029809506c60d4413e86c5001630b403ec61b00f9002e36280531106090c0058649005e04740e38c930c56015c33f8079190620347b38fcf09ba10648009004838f090c2bc856f0ace15d445b81c711b2323c33f8051025e312245bcba91905014e02986cd1839014e0d481ab1e46220c4898243001632cc64988b71ffa2ea44288fe300a532ce01782430c56015c7c0867f0006117c61b877518f1324e12185790ade159c2ba8c7d0cfe30c602a8c9a9753090c33f80551945014e017807900aa014c66a8c609227048c08e8c1c91b33bac1b183590521119e04d811508ce244a46ac6411fb9220e04a836303520d440d58f2304fa1b145fe86770c361a9c227860b8d9a2fb2005c09506c606a41a881ab00162f3c30d8f2304fa2f7411d8ffd0d8a3c645fe88d50cee182c3b9904b1801182e0d581a91e462f7411d860b1f721b345f48ba917d9002e4418243012a0d8c0d4835103563c8c13e800b182200cc46c8c308e3b012c38e4c31835606a47918c110c161b147dc86cd185a306c5d48c1c8017186c1218c931862002a649c1ab03523c8c30d86c50d9a323c001807d889e01f2618c60b1ffa3c7c69c400b823a00bc121826f1ffa19fc362884d10a2002c02b805510363f8c06284390d4e34fc33b8ce49107090c04a836303520d440d587730eda3c8c13e8c93110630c4648867f00aa32ca649c243186a324c33f8055196d220e44187c30c3606a40d586a50d5217fc75e4fbd995e190465b4d3f9f7a190c3228d3e9f9f015c1eb4fbd996e3f747e78c2c980b3f746024f85826e427a708c137011d382630d871e9a7318a43b6865699ab06a40d384fb03312e26105827c90ab186c20c871f889e0f12345c5e303b518363cf866681830bfc5c940958d160d441b18283018202520e3c40d0bb10256614802d009a0104025885519162fe462e8239023a071c04a807500aa32aa0e5c05300e902566148239101e3c647b181fb1ffa413430782bf1a4e331469a879b012a34540e584f519c1025626790910129072e1fa8aca838f01045fc811d009a322c11c804b18ba00b41dc83b7038e203c4068f191ece3d8c0fd8ffd209a183c15f8d27198a34d4204841f19c21e6c68a8dc50e3e1b5c69c41c787d60002060c68b0082030434590b9038e38440e5804b1c1210e42b385751e7e2e2426d41cb838e1a2c0e58cd504e600b485b860d109a206c78a90a717a53c5604d81150189384634581c70396335420d8e098d922fd266ac27306a20d8c14181e58af2159c0f240c186a20d8c141868b038e072c13985790ace010406081e588b642cc5f640c186a20d8c141868b2172071c02081cb04e600b485b81f303ca012c30684190bb22fa41d48cd5214e2f4c04d8115018133560d5805d00c22f4c7c28bd88c1b07cc85781fc81832f541a8835f109221343f8881b018205440a78ad1158a133c17b45e1834a069c09b81d98bc207620e5c041179d071e85c868b005a072c0e38c1b0c8618346128607048626d4704885107ca3f8c1f5909c8c1b072c0e38c1b1e2a42b20e3c1cb21721a2c66a8c090d92309431d8e110c1a0fc41fa8c1d038e3082306c02d022e015c03c880f1e3226d4608860d1c1138461168c1499ab00b48538c1d07e23352704c8551ec6304266ac057182a08b4207c6390ee9072e85c868b0396103c66a8057023a00b4364804d190e08e470881fc99ab2ea43648cda9753190c20283e4971f0fac1fe818319b5103e0e586cb0d9233f20e5c11d21721a2c01681cb0c1a08e47a988511fc62ea466a82390c1a3d4c4288fe3109a206c08e8273005a103c1f5807500160144062843b171d103e11c860d1ea621447f1884d103604741398a651fb2002c062843b1882103c6674ba9839642e43458f151f7a08e43068f5310a23f8c31d811d005a2ea466ac05700e92ea61a8827306c60a0c7048ceb03e60d442b3835f0aea335402582f718aa136c16584bf17513ef611c860d1ea621447f1884d10360474139802d1f7a031400580749fcb3f9466783fb19a93f961f883f519ed3ef611c860d005a10ec5c483eb083610245328057199d2e3e6208183199d2e2631d8f2c839742e40d481ab03963c8c039824f0c762e243d08fbc97131b2c00141cb823a09cc03990b906a20d8c14189b5215e28d40e5863b06a2159c3e38b8f0d961a340018b8909323f9285cc36306b20a3285bc04d00822f7285ac5af20fd42ce21d8acca13f17940ee49b5835206ac791485590aa427c614485584de09cc645468b90aa06a40d5868b04e209cc4da8c10a15b1b2c60e50a986c642961ac828a8eeb1dd477550a194da01e24dac1ed005526ae1c883a68d1721541a88363050615e40d481a50ace06ac791802b0bf626dc4c390a9215a116c4da90b11356))))) (q (q (q (ReplayFast.packedGroup 6 0x185c75387f9205e403c10a80dd1f820bca08fc1271f2902be2ef8cab147a2fe4116823d147a2fe408f8987188e11cc054867f1a4e0254017805500f220347b38ea3101e079c2bc85670152116c0d281a700da01ac6708c71038e0ea431c8deb07ae09240be817716e62d7c05787f68cff28f45fc811f005e015403c880d1ece3a8c4078825047a261c62384730af2159c054845b03520d440d581a70c9218b480d8f231e3a3fec036806b097a33842158c71038e0f5c61c84cf0a7e05f40bb8c5d1a6a1f1c5548aa70de2055a11eca3d17f2322c40e8d2707fa08f465580550cfd20766558c8b0bbe28f45fc82291039177e51e8bf90152177a40eca3d17f2015430a802f023e11cc2bc85670152116c03c880d1d46299440e83c494cb10248158ce0947b261c62380a91479177e23985790ace116c1f883fd19c2349c30a85df103b006404a40fb81f620323f8c3f107fa0fec6708d271b3a345207dc1e7103a3a8c804821901f617a40b987f0948716ec0e04a3d80ca025251bc3f1171d244e6828633193d051e6728c73195e051c68c48638b220df43df478f9d2e0e9a154c5910f7d07f60d281a703ad07961168243194d0776116823f192d071e6558c7119c23314680863907e2239a07fc00b130e2f4c5f0806b17b229940ee81c704922f9417e8bcf01fe2fe4139835106c60a0c1af8359061e237c51e812f03c9071e0058019130e2f4c532835106c603fc14181c7009e2fe45e7806d17d22f8431c8bdd1e6e07f20f2cbcf17f209cc0f241dd80160064532835106c603fc14181c717f22f3c1398aac838f088c75390ae81ff0d8c1ac828d14ca002c5f080ff044608ac3c78be481ff299431d86110016261c5e9806b17b22f840368be911be03fc3c78249038e0fac4668c0481ff19dc31d861100d62f645f0835906be2f9418782fd020e28dc127891304d608040358bd900da2fa45f08be501fe215c43182fd06be0d6418781a5034e041c15486bd14860c9c52787e103b9244e01286770c0600641af85750d4a244c10b478f804a18ec3c74a658016261c5e98bf5034a069c3668bed020e427a480c90102ad26e62278282936f182c5fa498781e642a2489d0931fba1b8a46fc8d911be045408b8bce91bf2364088800b0032261c5e78c09122601b40358c1b182a303c11689b31832076461083f511bd07660d281a703b126ce0d281a7109a051c0ec8c20828f13840a3484d83520694018884d1c06302a4c3c8d9022206940d38121023a427c5f648d98016206603290a88f370d8c145471f8c36010420e871e8cd71b14616463584de000a306cc7921563ebc643440f835206ac020802a8017103c005842986c60d6403b440f9dd642a203bc12b0515002e1b18359051a183403b8bed035206ac00582391e46000a005c00b0c1a236403b8bed199e015c31a836306b20a2c2078c9e8017183446c807717da002c40c809507d602447f241fb845a18e47c0407780ee07ec31a8477085118d60d481ab1e462132214c1fb11b219ac60d83f10c1a244c04a84290c4a18c431a8c2d1fba30d2214c057085119ae0fd802f0c1a244c03b84390016236440c809506c606a41a881ab1e4609f484086c7090e323c672823900ae3e042f38a6483f701dc21c800b0c1a236440c809506c606a41a881ab1e4609f4840879a80ef06a40d5807703f63c8c5ee41fb86a20d8c0f9827d00ee2f3c13780950016183446c88190c2206a40d281fb17aa19ac31d9081009636fc0e3466b97d206a40d58bfd08ba26dc6a741fb8f360d441b181f304fa2f3c13780950016183446c88190c2206a40d586770c76420435281c7075e107c1d98bf1005626e425f87c31801071e333866b0f42093a048c611038d01de04a800b0c1a236440c861100ee0fac1f88fe50d8e071c67240778c1a244c46c81a9035601dc60d8091047207ea048c1a9035602440fdcf231821024602b803300f220347b38c151c1618e43ba8c0880ef01dc048835106c607cc13e8acd06a20d8c0f9827d0c1a244c04a800b11b2206430881a9034a06ac0fd802b0bfe249c4c389b302720ebc4dc86a516c605a46184b63847200bc64d80550f8629943078cea83f70d441b181f304fa08e4017860d122623640d2804b07660ef45208b63175e04e46188c5502aa000442581fa986308e4017805714ca01e42f3880f1e3207ec3ba8155189d0246017860d122623642bc856f0ace15d44da8c7d00ae02446184077805e23640d481ab04de01dc4068f671e4630c62bc856f0ace15d463e8057215e31e470586390eea30da03bc8d900ee015c6184077805e18344898076903306a40d58c25103209bc6214819984a2fd467e8cdb122606a40d5881918873c8c64348199896015c1f8802f047201e4532880f0bce206478a8c430eea329a625c05707e200bc0d481ab1e46321c11c8a650bce11dc7c0479b8d8e2ff23c7c61106be15d433b8de70c061e6c3c786e2989301e45368632946b01547a3863291b3312c1e5860d00160d8c0d48351035630945fa8cfd194e00bc08e822d00aa1b1c6958f2304fa321c129826f146a04e45c78a650bce1dd2306c60d06c60d6446c4c39835206940248e0288cf30546578c9b08ce30e25d4cf511d1123668538290916f18c47c048839eb60312428c7a10cd1183604a860d00f9) (ReplayFast.packedGroup 6 0x1b1c7ee8c2c81d301ec002807300a603bc01980af01d2000c22c8f95024e17845cd8c7881d301ec03981a503560b2a029d0b900a601ec00286110cee03a422c86a281d3014c1b18359051601ec0398127034a06ac07486a101cd014e005807b000a014c854806b0c7619dc02b80af11be01e44068f671d461af48158c6111921f4c65b405380a602bc002836306b20a4402b88df00f220347b38ea3001601ac1af846707ae051c22e8633193e318421284e11945051e005806b0796107c0a344678c6218e4657405380ae02bc46f8079101a3a8c005800500f6079426b846700d6244c0298f671d46015c0d38caf18e618e46f583d702fa2a6a26bc07b000a01cc0774467879640ac233435f83f63e043188cae83cb009430886770c76180c33386bd06be15d439c8f2d0dc503be20d8e0880e70064023800a80a7117445b405194360554509400580f6014c00283eb0a5100b609a81ca800b014c00280af00f606940d5804708b203bc7ca826b04f6321c65380330222015403c880f101a3c647518f630bce4022002c05300e601ec0d281ab00a21b340f2802d00661164077856f04f600120f2c6cd00a2014c0f284d68adf186c7db41e580f602bc00c804f00da177c0f28c9e89af135c64f80550add135e1b1835909ae0a2a2b7c62d0add0796620811703c915be057836306b21dd4145405180a601ec028802d006600c42b786cd00e602bc03d81a5035611642bc80ef04f60014626861b0792215426c8c83192218347bd818680a301ec0d281ab008e0144088845901d101463668047015e01ec0d281ab00a2015c03c880f1e321164077860f04d6231c2bc460f815e015c03c880d1d46203c78c807b034a06ac077826b04f6231c3064051815e01ec0d281ab199e114c0e5812901de30f4135827b00a231ec03c884b118d15e622c81a50356178407480ef025209ec001456f8af206942b785670aea06ac1658c7c8bc306940d582cb186d135e0948eea8597116413d80ee83cb234403c40538bc20b2c05785e100f6135c02981e50c1e00bc335460f8016013c46f80af0cfd0796005804f11be30946538d2b005e3122029c00b0032014c0f2860f19b507961fb81e48bc3135c005801900f619b434580530bc2079466d468b8016135c02788df015e1e6c3f88c1b0d16326a3f8c0af11be002c02784d7215201ac336879b003218ac3f88c0f182a239c60c810713651fc6057802f00f220347518f670fe2204c63047f19192204c357807b1f7a3f7465b479b8fe2336a336d0a909ae02bc336879b19b61b34667479b8016013c46f879b0fe33094653802f0c7237023cdc00b009e237c3668c1d193e1a2e017867fa142204a336ca3719fa0fdc66741e587fa079466740539f0e002c00c805307ee183e2f083f119f9014e66d83fd199e01f402945e187ee0fd442a8d0e8bbf101470444d786b2002c036879a8597329c3628cae847b101408c41e587d6046207dcc4118d6307464f81e5005e03ea0f2c0791fb221320eecef70f7d04662278f1c815f01ec08c81e5023202bc11180ff17ea079c11d8bdc823302bc11182cb03ce03fc0ee81190c7a088c11e41198232135c1ac856f0c761f6c2ef82cb044618440f3800b0032085405780ff03ba0b9482485751d4e159c26d87e711b63fea2efc2cb0446079c05780ff0f42077226bc223047a088c16581e7015e077407f41e7808a079a165c0af215d08f630888508453113c2154219979a1ad45e341e78c3a09ec10941cb88a63e520e3c125001502be0578177803200ec00540af815e088c40c90b1012503b6032828a815f088c30e821304f6236204ac7710ff901ee0578d0100f630a409a817680f702bc6808095083a2fe420d8d27048602bc6808095083a2fe4017840519c2015c20d8d270c560fac03d901d195502560578d01012a00640768cab130e311c036806500d633845fc8c7107ee0fd46938d151d021854817900f18520f1c62e8d35038e00bc25e813d191608a430782cb1051071e8178e8106c60d440e382831be9071e1b1835106be092414182f31b6d03b60e58bf9012a02bc68081c7188e04bc0368177185200bc07641c79956072c5fc81c7012a013c0578d0103ce31c40378ce10c7208640bb84d7185108660578d01026a381c61441e79956072c5fc81c7012a013c0578d010432044409a8c29005e079a10cc1cb17f2071c04a804f015e34040bb8c29005e044c0f3cfd901f7026c07d41cb838e025402780af1a0201a403385e1195633846388e171a29071e0578d010446071c6d48bf8838f090c6938095003202bc6808e8104460d8c1a8828304723a9c64540ed99562fe4670822d009e18e47e54099845a0bf404c8a6d0431025604a80af1a0204d40764177808e11447ca40ed815e3404228836306a206940d580e901da011413f40af815e42a208cc1a5034e1a2a057c119015e30a41b1835104fe049c0d281ab008e039a08cc1a903563c8c1b18359051601945fc8cab02ee338431c804f0232048c116901d000105de03690a8823332ac0578c29008a0fac4da804f02ee2fe41f883fd07f61fc46708d271a2a31c4036902f201e311c62e81190062071c11182490396415c66241c78c2e0d441af866d05e608520bbc9b507d602bc614804506a20d7c0348ce107de0fb46938d150496)) (q (ReplayFast.packedGroup 6 0x340625a873b0dfe3002678ca3d0f161fba626c3990b7631348394c978732325a675c2b1061d2d7e0338b5e988f0df42c88c46949b00ec04647d58ebe1f545264ce597ce09045fb4ce19ed619a466ac63d0fb5333e3bb87bc90d7167c4354cc586d215dc0534cbd8c7a1d6a65bc5b50732135c0be8c4c85b30b641b44cb384160bd22b5c56b039932be1588743062132ae033819c994f00ec13e4c9784c20a2c77180f30d5e325c5214ca380ce370c64fc01d0339326e01e82f4992f3a448394be187462f82649c4bf0f7932461d08eb2991f037c13e4c8b8e92064c1894a378b3e28da21dc58d08761efa63cc2b1187a31e25eac14d17a9321e57e83211579320e1b887bc98fb1d543ed4c7b82e206fa63cc2b1099a0e6c3db8828903b0dfc40e82ee98e71aec7a04be18d761ae45f04c718e1a082417a4c6b840e0bba633c7c305e5318605481b098bb0dbc09d4c5591be2472627c579189b3a440df421f8af2087c0df4c4b83e22f9261cc393187131268398f071485311e3df8edb038d310e2af901898831edc1328368987b0dfc106870d05e130e6481890f186f119c46f4bdd81ca2f7261ac0a91e6130c60d482b31d6530162c8837d185206ba349c10d18090c2645e83090d2530b60af908498533b6c63f4c25836a03947a44c238e320bca610c15902be00aa60ec90520a12d4e5a9832315f9306e1ae828c98330e047cf49139d2e0702349c58d0d26244a60ac37f06ba0b6413e4c1182c60782607c25b06d1302e1ae834f06c60882604c35d069e0bc2602c10b0055300615a86e297fb0bc4179804904252fe61bf81630b3e06dc13d82f497d31d047e34be5856600aa5f0c37f1d663b3415a860297bb168c0db4bd983ce0bda5eac6e505ed261e3a9898697a704341474bcf808a0bda5e6c381034a0ac41d187b30ea61d34110cecd04420da25bbc391071e2dda5e3c33b175f08041294b8f856a0da25b9c04707912d8e013819c96bf01940944a6d81ea29962dc81c0949b14c474142d585aa0da251ec5c7074a1f6a51bc163036d28d61bf85a301ca06dc1718280936f1aec30149b385aa0a124c3c74d0c05244e05b890188f2110247dc2650d01239e1c78ec291bf22041d348d98b6a0702468c391038123261c280e50505231e35c8680916f0e140728eca915f0e741b4487d82fa21de2da81be90d70dfc0b180e5036d2146346906e909b082412c40b38b2202ca425c8bb0b223b6c05948298e7a0c42412c2090c0520761ae828490330b64142473d8e7a1d1c30148138562365a407c26104fd00463d580108ff308b451a47f386e221aa1f3c37907cd13e61fa84f880e7182403947f188ea42523d7c5bb1c3d1eb61bf8e9a8f370ffc6d047758a4a22ba02dc05b201112b61d684ac8dab1eb436a46758f5e19d239fc1e90fe5097e0f4825e8c170de430545798b7615e226bc39709ad071e1be81c68e73162447d40c38c7e030a345c04b1af119fe1178fae8cdb0184464411f8c3a047a057c61f015d19ae0268df48caf108c3fc4631809a36da314d0251e8a3a22307c3a30d763b8a306c5810912174a305c58f10f9179e78e852904f917860b081b68af30e643e6456f86fa164441b8905035e39ec63f44d78b6621da233c5bb1d2a3a3c0df83010f9904ee2c7813a88ab16b42e8442986fe069406c84cd0aca06da212c5a90b0a174220acc23184215ea0b7c16f037d104e1ab834b04fd103604d803512010d7e2e8834d9e8a1f32165c39b051507961ae834d040209fa0ecc37f066a08046d18e9a83970dc46c941c78b2206c20bbc04b1f6640420a3c5c903bd04ee05a81b0826b1cfc8274129874a3fba08fc04504f6085a07fc44708aa15ea07dc1271fe103be2dc846b037903a602a8812815f012c09d409980ce3c92048c67700f7190c35e40738c521d9c32b405380320f92027c7730cad00b622786a2800b0014039809101fe01ec016905517d100b60398005005a2fb40278bd300a62fc405783ed17362f82048c073000a26dc016c00500e601ec07f80470059013e002807301fe01ec0488019009e04a40e5404f800a01cc048806d17d2014c5f8806b17b22f8431c804f015e2fb47748a4c8123001403980ff034e3e4c0028073024e03fa039c42900e501e603281c680e705dc03d807300f2002a039c07302ee02bc03d8085142e237c03cc4591f2901ce03c88d880a7014c0398069082a0262029c073000a014c2068413136d01ce002809101fe01cc09a81d880e70244002860b00e600145fa809181220d8c1ac80ed01334114005409188420fac00280af00f603fc5f4841917da011c22c8be11f2a2e6c0938bd280e7107c048807a80a7001403d852901fd001603d800500e6014c04c80e907d6024604890b881d303bc7f2409986c60d6404c81470015026602983eb00f314a403d405380f6001403980ef00a601cc03d8459023e42a2029c0af00e6014c00588df00f2013c6678c1d00de01b40178c9f18d603ec6208099197901e6005836306b201e4074814780da0a2a074c00b00a6001403d81e501d101e6005804f11be014c00280af00f6102460d802f00f2203475180e90c7642a40358c9b18ce3f748188cf081d31b1c672405380e60014057807b00ae014c017803101de03a446f8c0b183a40bc6108001101a3d9c80b8c350c7a) (q (ReplayFast.packedGroup 6 0x350e09181211a8535de010801901cd20fe41f85d29a972d6c2928b249a8f351c6a5811d1aed2dce22c8b72a20344045104d47822a045c6a3511187061f1a1a6c34d0ba53e0e7c188bea21f174477984eca21b16b48234d53804e007407548eb856a23aa0a1c14302d108e611282391aa5440e0f69102a21716943e351098726004251bc381146d43be8778a208a8f12cc2a34705856a1c12457c1a7115d3396672823f0486330a883c047078d44161b781b0a20707bc13f4e979d2e3e72880c51b145143261c08c21189643226c5c27104de362a71dcf1d07823d2c30f82f49ab3356411f82411ad935666ac82431c7543fe309861705e143f630a83c6a1f7160c2bf8bbca1f3012c17a50f79076411a6adcb0b0a2e2c326aacb470a2e2d3a6a8c38321261f1a1afc5ad06bd345668a8d55045e09046a84d559a2a35541158d5aa1eb1e5c17b50f38702312c17982f103da3082878c1ed049d43be2928a2ca1db035c01550eb85620e7c18745478566151a38bc71705e11c1638288ea8f1b1e3451650e986961f6a873c8370c1543967218e5507ee358a871c39f0fb52dce30d8b72a1c30e7c3a6905696cb0dbc1b6837116c920fe41f81bea0fb16bc83e81be92270e4448950dd930e1f6a16ed0dd0a3a14845a042d585ba0b526e3c7b30562371a86fc5a90ba143765a685171689436e1ae834f05ed43662e481e0a1af01ac67550d5870206945f2cecd17ca0da2869c5f90bde1c62868c1cb06e23b0a867c5af072243362e9883f0381432e06c81dea19306dc01585610295431e5858521162141fe2d7839120fd1dd63ba8b4d0a362c8236bc2f30dae308e7048c22a18b226c2ea5091945a0c8c50e4f958b5213aa5b1c02116c531267478e9504c20e6c62446fd8dfa3e52647c1a7191e0732154c37d106e24140e382a901524242861ced50f7d1886310871a843b0ccc10e82ca991f42f41b44c71866a31c2101c203191d42f618690bca183006c00c810ea17f07c4014802503320c6285ec1450dbf1b7c15e4b618342068c5b04bdd870a2f722f0c59f070a037c2f047d1872e1f4285dc865059911e64228478a17317147fb421f8736087a85bc04904f942b615b90aca1670dc43df50b18e7612d42844f718c8a3dc23e0c3770f8142be02281b6a15b0ccc7d450ab81be06da627c39b073216ec7d48c4f062142a61c38368a14f0ccc18850958b36425422d50a18c3a1a8a84fc72d0a321df284ec0a5086d406e3a0901aa12b0ebc25150918d060a0236dc6db0e3541be102869f050134661be8d18a0cf1b8425b82bca0bb1ca46db505785720c4282ac39b192d414615682cea09f0e6c7714c5587263152826c4b90dc50c1e1568306a09740a43e74e1f9c3e093a824c6970d790c1e18e8306a08b1ed415d83688bff17ec2ff86bca0670dac80c47d18b661f427ecc70711b53ac67588c7f029a3f62818c37710a140ae7e08edb0e7140a61be8915123a237e16488dea03b07b41284479885e11e423740e38406038c1404c0f981e21c280dc5331fed40661c9900f864e0e9a803c8791d1e3cf2800c48508d131f61cf8c7c9ffb1ba437985ec9fe318fc3014da1873a36827f7c2cb051e3fae1ae90669fcb199412b4fdd81e605c48364fd98dca36ca164c37d05913f3e0a781531001085630b82149f971bf4475421f9d2a3a3c10f835d18913f1e30b82808e171c2c37e89b69f830dd42c58155035d3ef643d8fb7871e0e9a76cc37d0b2220dc4828ed898930e646244d199a323b6c428487d872a21f27d9c5ef0e353b660e38ed90f7d36f62c88dbd200d3ebe1cb8f729f3f20dc0d742c9906e241475882c918fd3e5638586028087011402182ee9b6f36dc43c4f7b87263dca4dbc6b9136d327e7bd8c9f01d52f360d287b107060e841588ee91d9a1c4c8498bcd0d7628f27c9c01902d13e1e1c18df50f8d3e066d68d870226358a77bc0f11ded3dfe179804905e1382e0d98e0a9ef7008400c80ea88cf0e5c23388349ec716ec1cc81be9eb70e0c38a859d0f8d290e1cc8a4296a72d4c5874c87990e2c3a7a4c3db08553d1e13380cf1fd139a63728e689e8b0e4c2db83a71076216279bc6af01e60a3a796c5fd0bee1d7a791c18f1f513c8630c86a49e3f057c10882f498ab31543e74f1983de0a32783cfa900d60a3a70dd073073216ec70d4ef785de382410947cb8d5e1f2a3e8c72f0fa13bae158870d10513ba63db90329d7b17dc3524ea7831e06240154e9b872a29b2181c3970b7615e418181be971f1ed45c74e978086011417a4e918b363c82740cb5f011d30b62d18381185939ee25784db0a6214a2710c4b70af531ae1c0815f18d5306638a8c189c3f19940474c8b873a322a70bc70f1831380e387859f1c05382e704905d05dd087e2dd83991d2a3a3c10f4e0985de18841794e07873a0c42457c2b1115d20960b18c1905ea0ad44124e0382c636ca6fac2f10c3a2ff26dbce8f0af136ce2998e98811b01940464da98b8a0732189c7430625368e7568c7e9b4317140c981cc9b3b19143ad4d97900e246a614cc290165335631d8cd49b27217c1d34d79895205be2da816e9a9f0a9c5874d3f87461fb269ac5b71b6534ae1e48ffb008e09f2693c37f0416323a653c37f0416329a627c72302e2313a68cc37d0275345611f8243045a3882682c37d1d61) (ReplayFast.packedGroup 6 0x1aac31682e3047a04646778cd907d6013a171c2e3080a1b2467142e38c460d941a985650ae63f3444284db05060b8a406c05b0c5634e442a880d0ff121563668cd30c86086a406c33507a91fe631887f5809a0d941a98b9a8fd3181c3048d371a1208f467746ab85ca1e5c31044278c461edc3d882e5040234dc61984590d5503a61728620814303a402dc62b049201741118bf71952028402d84271fe634e4321864119be34c43fa885b0fd11fd602a8fe3111a400c6e28c271116344a3f4c0550fd234c431b90088fd31ed43d98f8d1221109e315824919fe109c345c6c71a590b8e1718630884f18ac124805b1952215c3458d390492337c31c805d17ee33fc0918055044607b43208d31119a31bc0268dc100d600bc0188c270fd2316a02dc3eb0c56092402e8bf71952088c1b283530c4634e47e68f1d0c4a10e43fa842719be0fd41f88d1319fe13444428119184e3034694828304e6016c3188c45065e04bc46e44279f9a18ac12485650ae6017c31882e505c6109c26d47f59a720284315824919520d941ad8c6f0fea3bf466f47f587d63f34026824900ba2fdc11183650f6a0d4c3d983f507e2344c67f888b10aa1344613828318b6303408e86310fea0cbc3fc8d31122234b2050c62b049232a402e8bf706ca0d4c19a80a118de2034026863100be337c1fa83f11a2633fc5cdc88b10aa0a0a406c3350492088c318805f19be23343c58d30814318ac1998335049201745fb82230c621e2c654805f19be013402a836506a634c40508c27050600bc08e84f91a26215467f83f120062e6c4068c451ece3e2c26e8ff88143017c66f8d390c4a013402a81ed0142222c6898eb51b89028667f812307e22e6c622806b014200ac09f8c5b006213e43d18d1280bf34e43218d2d18ca309c13d805e98cb34e43218d2d06ca0d4c0548283047a1b1c67f4c638f6e1ed47f848ef8c0e23ba606c02f0062303238cc6230f6a1ec426787950e3130fe3d887650ece117c66584cf21a521b688b8fcc8edb328464e823d19591a2e3218d388cdb1d9447746339a260fdc5f9462b80ba095c2efcd390c763fca295c7b10f66178c3f244fb99820fcc65d44d989b21e9a22ec6230d15109e27d81fe87ab1ec43d987e6862f1db43bc8ccc84371b14683412d910a0a0a03fc6410519017602e807387d6018601f836506b60a2c032908680bb092c02e80610bbe337a030c05d0496088c03f8ea3214632a202fc6c11a51017603f8ea3048e088c1ad836100ba0c3c030862d00e6017c3da856d0f6615cc632821b18ee30fc634850b00c61d8c319864118e901ce316807318ca04b463b821b85fe086a096c317214631a2039c62d00bf017c804406186c20d6c123805d061e01fc7b3803f0f6a1ecc63185df0c56327443680610cda32941eb83d5197213743b186411be632c461d845d00ca32840968427011d017602e86251a710176111807f1d460174804805d00fe3d9c0398c9d07ae13741b2835b1e7101ce1238c99044601cc46b8f0d187e32e43b78d390bde102c28884bd03fe137427d852b194930fe3228d3880bb01741b2835b051a19043db867f8f661af202ec24700fe3a8c2ef91450cfe327402e8c3a8cff19fc0318c3ea28b0d841ad8311025623728a1ccbb00c632626becca100c6334a42bc36506b60a2a22fc76f0eda330203fc8d3048e092c01f822306b60d840398cc31952177c66f806322861c8c1e988cd05fe01fc1888d1318de35f442d888d1f1613740cd81c3188a117c67f842710ad450e1258223048e234c0398d311fe6190469c4ff386ca0d6c1464f399e720a2a69cc7b70f6a07b431186028bbf1edc1b287b506b607b43118efd0c0501ce01f87b70f6a07b403986230c06190c36486c50d9a34cc2ef8d06998f1b24656407380e64512315c62b0c5a3272039c03f0f6e1ed40f686230c06189432080730d9232b438f83058d9a3282039c073060a1b243668cc707a6338c38f8cd2998f00e438f8d0c860b333469c86070d9a331a039c305198233347f9807319950c163648305228e1b348a1514788423fcc1e28d37089e1b3468451458d8a1b24699871f0d9a341a663ccc70e3e32fa8a1cd170e3e33ea6f9cf671d4619fc6588df3193912ee2f984ba9aff09c46bf514189121a340ee513f88aa3d447db50dd86f61a3c0ee4be18f662f8278ac39b21b938461918fb690af019c708405b80b63c5440d8856a27b10cc22d513b805e1fe2801c02f045a400a7c5c6391f1544e60348092a26f1ad459e434d8b5a0d3252dc48f092a296a7c9c0231f2544d606e82809d33164c2978e9893670dfc1ae89b29fab186c35187b71fa923de47b8c82a2671c2488851318e4e3972340c6950d0144be34d87110f8d44b61cc8f3ca2570dac807504d8b5214742e84caf86ea06ba463c331195d0d8e13488c685770aec826435186c6001434183510505402e1b8900a91e3018c47841dd8b060772894c3811842312c17b4d9386de364a893c23b044a3892822c1a9208944963a485089f0716b47c185d0a2472c9428d8b50a2430bc47da82eea23f0dec3de511d86f206c288dc38d06d1364e6c981b0a20f18548834b818b5a16bc2d48b80a233187c1e45117899e0bca88acedb11793a362b781c706ba3a327b4c3911ed1046e08b811502363512889c8c10ba5)))) (q (q (ReplayFast.packedGroup 6 0x13a050c7710ef2013e686863d19fd003600687650bca1d82006c00d089e1812006c187001a013c0188a53023219ac1b283530142133c7fd40e98e8a1422050c70f157e09141198be2801b00c433580e9009e00c4529811905ca0afc69c862300e61edc2bb83670ada15940f6800d014201fc7b88bf7195220bc69840a197d6337c20d8230801b00c4335836506a6048c027812d0062294c08c90131a720afc03984bd0142106c62d800d024234c2027c12d0062294c08c82e51a7201cc0c38be7009e330c03f863d083608c466691431f9a12f43fe4187806219ac074c41d0e3e03a2027c03114a60464172807317ce013c65d840519323f3411a870f173d013e01881192026294c1728c5317ce04b40278ccd1b8a223c40a879b1931013e018811914a60b940278d38825b179408c803114a604b43878760825b016c0188a5302320b9466090130f6a0d4c3d883611f9a3fec611841d08361014228844f0eca2fcc6898cd91a2e303412288ee823300c4335805b0232188c09985650ae6136c7fd8451089e18aa08cc0310cd60d941a9811902473fec22889b88233016c69c803114a60afc03984bd0142107420d840502322f9c6618cc1199632ec3b9860900ae017c666804f8c82013a08ccd39023204863208ff282330284202841b083a00c4529805b1e5e046407d8ce5157d04662b685730a1234bc6898cdf1a621ddc26f8b4c814300c41a986230cd60d9408c812c80b700c4529835306c20284090841900b50486091802f024233fa091c0a10062294c1a98361083e40bc4364121805e1c646848609014200bc65f8d390062294c039835306c21b94179845d19a61b1468386411942061c68640fb88be0c5c692406186fa3b0c431402f8d9a00ba02fc6d1202e221c37d402f805e1b2c69c80310c4615b42b2857300be018421184211a52337c68981e7184e048407d8f4d026634bc26d8c5b097e1a2c32088571a62142426f812b14d103ee017806108461084689805f19be34e40398cc3195208ac1e98d9b1a621904696406180c200ba02fc40b01f500be0178d390d9a017c66f863b047902862f18426805f34e4311802f01421b1c5fb863b17fd00be3658d3900e600c409186cd0d8e19346968d33196208b431e81e70c66350401781fb09f223c42408d1d083e14fc7e6464d9a72189403980310c7634a465481e7184e015601780548c8f17243f246339b3630ba316c50b0eb908b61168cb08c570d941a98282846332ec1ad83610c7a33d41188c9c80ab08b408e80551b8118863db863b0cfd185e0928a4c8c0f1b2c694453f8a7e2e7c29e8b9c8a7f14fc29d8ba48c0b1edc3d890a0801b137c006809489ef08bc1208c98884f1e8c3b043058f621ecc2f287ea84630c441188f64830f018c472413380923a7a074c09706ca0d4c099407387d63c741f58fcd060a061c01880490c2e084c03980e907d60d941a9902f084e0464267c4510505109e2138beb19a60fec66c4305830e0fac01883050cdd109e2138bef07da2fca213c3f107ea33ea182c1870062294c1a9856506c215cc38784db0f4a0bca0c3c30500e603a45fb8cdf07ea0fc4319818719fd0c16074807305fe0c145f583f3030e2fca182c0e900e60bfc1fb83ff030e336217fcf7917de0fdc669413382660a0a121c35b06ca03b211ec6c719d1061e01887f50cd5045e1fc83ed19bd03a61f580e9022e03ee01880fa81d303a402fc07f0062017c33540e987d60ff41ff818701d2090c11e40e980621d943358d3905fe1dbc3b38c3f01d234243fa8d2085ff15b40f685650f6e15dc1b386231ee200c43358d250fea343211ec3cb00621edc2bb83670ada15940f6862314a634e47e68f71057e190c25e823d0d8a341c68e8d41099e34f436886fb11d23a8c7f68c8118e908f63b686bf1961061e1e583eb0f6e15dc1b3856d0aca07b4302864f0c0e19347b8876d00620d6c1b08a531f9a1fa4172870f099e0c446608d2505fe2e5a08bcd390c862ffc1f5807f17ee1b0c5f780310cd6188c1b28353047a04b207dc0691e2d01fe0f6861718c501763648d0280b73f342689116805b1edc3d884f70d9a1b14683802d1a65013e3628cc8809b01247eb4031809e016c69c8031193a190c3164031809e016c182804f0446016c02e8be3084e329469c836506b601340178031182e314422880af196a061c4698f671b8a01fc65c404d809e088c315805b00ba2f8c213804d04921ed42b287b10ae6191c088811d022e305c61d84511f3a03ec7fd8baf04f6136c65686210c0e19b2323c04f0446016c02e8be3084e329469c84f919721904316c6c51961109e3668ca10832046466342e38f6a1ecc6ce404f80ba013c02d8623014103a63da87b101d102863db87b10d9a1b245f7802d17f501f65f783f917e5013e315805b0142216c7f18ea311a6013c1fb82e3111a3e2c26e80550446400c364807d030e30cc213880c80fb016c2bb856d0aca15cc316807d0d56345c08f841480fb1d9469c83cb00b618ac12487b3065e0804213875d0ece191c366803900fa3432355c7f90d9a1aaa406c11f1a6d1aae681811f183d18b602d862b04463ee430486cd1a42109c3fc8d08809f028475188d300b618ac111880d009e215469c42e38f6a1ec4355404f88e61ed43d8804f0d561fa2027c7b50f62) (ReplayFast.packedGroup 6 0x2f7c601861f1f6a00bc44282ef17ae2fec5e88285044d09d600683650aee0d9c1a9856d0aca0d842b983ff190a348430f8fb5005e22141778c591a2e0a1420a8227858a09d45c140c199820ffc5f3409397c60ffc6524033801a0d841a986e505e2192412a84f706b600cc5ef8bf3058e0fcc0608beb10420c3c5ed82fd172500ce006836106a61b9417884f707fe0fdc6428cd90066089c6f88093109220847518da718d9090e27b8ab4822f017401d84f70c92003403b900481f7220403fc31d1f6d01de01d864900ba00341b2835b09ee094437d807f170e0a7c03b8a3880ff01041ad836104860c3c006864904a213dc2b6857301f60b8c03f91390a1501fe1b080410df60d6c18787b70f6a15943d887b30ae61d8c2f78641078e0f1435284db060a15dc2b2807f08b503ee324856d0f621ecc2b980fb0a1a045c3d387e5172e2e9c5d186cd0e5e179468641178ae615b428680410df6192400687b706a61ec41b08fb51e420bbc3b7901509f60c4445484510c0e045c47f43118f662e145c88b8b17061cbc44642e38ada1ecc2b9878305c618b2121c00d0c92094444542378f063ec2113ccc1058e3482049c36106b60c446608ca501263492060cc07001a2f7c5f3835b06c22f8c1888093844e030201dc2370076017404986150f6a1edc1218ec71fe5090e87888cc81270174006824f0cdd00ee11b805d0076090c1ad836101260c443c38ff3032f18547ae409387aa221c03387b70f6a14ac4698093011e196c33081d3032e180a469c0670ada15cc00e801f1fa606740e98509012e1984631452b8f621ecc3f541978052065a121c79f0a5500ee01d8065025641ea01dc35b0ada07342b9803b0aee15941218f091f0a234a121c36506a6003401d827d007a090c047813711a718542bb836506a6003413e87b70aca1ec446942438f6e15dc2b287b1048604dc30a88d38cae1a9422d4243804a1edc2bb87b50aca1ec43d980970486233632d8b948487185432b86a50fca179422d403b807604c4121808e911b003464a82c518bd221e3c38886846f01740068251001a3224661823706a60d844669121111923360068c89058e0b146978fb518b522360068c890df62e0c138826f184e14a4694471f811e00f40db43058d8a1b2438f8d3280bb0c1402e407d80fa0ff41ff8cfa822f181c13881171a2d1dbe2b2857320410176446805c8c0f1dbc681405d919a181c02e86cd0c0f23343038cfe9153003446988a91919234e138826f1855233637d87b70f62231e30d86a48df700341b2835304fa14a437d48a984e6304a446c7b10f661e843f3488b80823f82443c7b50f6632f2441c03d1ec121b62418e8690bf0984165839b06d23ea4002806b0d0626d413f485b8736098415884cd186206ac1a880430056435c145485586ba0d3c17740d3819643b2063c0d3018d20fe5598abf064e2aba417cd5b161d205600e8fd0901b43844db47fd829a3a123fdc79511b51fe644087f586de38423f4c58508aa3d440f344178742105a0f3c36f03cd1e962c285d28f37036413e441d8b5a10723b8ce670d8a397a3b7c00d04e2000a37dc3650df508e611c80028edb003413e473582123682008c39700211c6686190728017049c00545cf8b56173a37dc00d04fd1b461bc827303610f9e34883e68d570dc4428468b8212078233fc3950cdb05f46bc464f8912296a326c5cf0c6b22644624633872218ae7a883a688eb439c460423b88ea174a018c23b0061189640288c50b9d188e6dc88c08c0b1bd475f45df9f8222a4262444188ee11022edc0db146d14fe75689aa8a5b168c06d81b68a230364760449d8726127227cc389036d135638484cf87060bca189c2b1073e0c4a24ec36b200e406222fc4e91bbd11760f287ac884f217c0d7435f87260d7a211c8c1120a1ce2210c39f118d107624585d2883716f428442258476089471343d38b7a142a18bc39f1fdd09161378d8e84834314486423da0a6130a11ac5c30af508ce2d78395107d08c64418f52830f061c682422da22a182a115c1e903d61fea10dc5911f92218a10cc0f5148507ee05a873483cf0e4c1d341879db6218a099c6e5029a3012096c683024702a46234121826e04c408cc6351b0d039e33b867b052102562f785f70d4d01fe0d98131008235dc073808f004e36fa039c63d0f0e199a02fc37b0d1e160c3df405b80823a92027cf8f09b500c611b8e30805f113c30c83c109aa13243e18fd50bb61272016c6451fe900360f6803100e6188c5298d39057e00bc02d800d19f6013c02f8cbf005a12f42ef8cff0f6e15dc1b3856d0aca328403f85111ee22fbc4178d0c80ff32841208cd307a61b1468686411a0d00b6006802f00be32fc02d8cfb1a7201cc0168cff00fe18f404a402d801a00bc02f8cbf00b633ec69c8073005a341c3218641012b334c6be80951a1900b602d802f001a33ec02f8cbf009e34e4312862300e61ec43d986af048200b446b8f0d0a5a02862e487ea80bf013c02d802f001a33ec0188a53057e34e4311807305ca04cc6848c57097e028467f86090436190c3208cd31afa017c68640a180b600bc0068cfb0062294c1728d090c4604cc62b84bf0aca15cc26d8fcd009e34e43d9863b0cb20864683404f80b600bc0068cfb1a7200c452980a1197e0b9468487730ed2)) (q (ReplayFast.packedGroup 6 0x1b8a0f6c29f1559066646d86a101ca2f748098280824b14a427c4117853a2ab2059c583158101e631585d080530e1c3508e40804b1ec4854401f92ba253400f888b1241007e0f781ed0bda24fc0f6836f004a007c1c88231135621ec154897b03de07c40f687b1070e207c881827d0d0602a400282ef06d20e8c4f8401f906607bc0f881ed003e1ec41c3881f220609f44cb86830152163c002911b1b25007e0f681ef0bda20cc00f89a313420aa42c888c11d12266a012c0250546251a012c31b03da07bc2f68833004a00a40f8901d21e2022c01781170cee0b2c42f871d1f520e1c059812500f2066425782810a0a03fc32b4117863607c41bf885f0c5a045a2fac3a306d117b61c2879a846323dc4d54037806e08c2177c58f1b250a862d6908882770dd409d41e3870622ba0bdc36f0b1e06ba0b3c6f70dda17b2099c51b084902ce49f897b12a240ac4b4401f8266007c059411792ee0c8c4ab40b38bfe0bba00fc97b02ce02cc49f85f5003e00a4300817b12f604cc08b893e82cf0a8409987590c5904ce49f813303c625ea099c0b3127e17d400f80290c0204cc38d81671d3217ec4bd4133927e02cc18d836f0c4e25ec4a18977072226ac86888e910f625a437281328c4f24fc18d897b03a6248414d894d06fe1dbc443898083c71f840f182a08c0f1b9445441e3863626043ac876e82f71c6c0b38e990bf504ce41b88cc822f0dfc09940b392f602cc49f811703a60a9c4904117805200940cc836f03c625dc48f896d12860e442da86270c0e26ac86884c5057e21e443d817502f63a5441b81168c4f25dc18d83230c4e255a303c59106de1d8c48786070f791d8e1b788811356250a3acc37f10ad17ee41087e5180902ce3f080b285ff0cbc79540b381660a8417f831b0c5a0dfc44242ef929a0a5c4a3413383e207b4178813305dd0bfe05982a10bf60094014860103e20bfc3b183310c5a0d2c18781990eb20a84316837f1386074c47f4759805200940cc82a10c5a0dfc49f81ed0eb227040f6893f05421d640e9829b12751d661c9836f0b221d6217fc0b3054224fc17f837f12f60a844c0876f87261e3a17fc0b305420bfc49f836f12da24440e9876f13020e9c43c8e8f11192446488839306de0e9c43c8e8f09ae26bc14d89289223270c47fc29b12791e3e1b781f103da16444748bd505c51d664748e6905c50bfe198878e816724fc05989770c0217ec3ac82ff06361e3e3c7831485ff26041c988ff05fe281a47fc981072618042fd875906de07c40f6859111fe23a417186e50de205344e382f706960dfc85f89bd0536074c49b48ff87260bfa2d9c88103cd02ce49f836f03e207b42d98a11141627545078911071e1fd4474887910f61b943788e95106e272c43e8d05134e053417b837f138602cc0e9893c8b670e4c2d981e710f23a3c47f8f3d139e36444fa45b392ee0c6c0f683230656274c4e789ad0e4e16cc2ff491193aa0c8c50748ff940a135c4e848f790f2239674a8e8f11c9239e18e837111ce1ef2478c5890dde146447b453f86e20c9c29f88b891df3bbc82648e99b460e9a443c1a7110d23965218f3720e5235e290812e91a7160c2e848cd9a0a22a60a68e98906707bc1d08832911b135c4ab488b854e2572443c7b3074a3b323f2c7e512d1173e24185ce89f3169427c48539b6e079a2ffd0f103de214c095828b051e0e8c2ff488592ba215e14e894c90a7214c153829d124d214e495829f136119de33b8956909316bc1bd9140904320844e286ef139120ce084828a845f37b41178e1290431bc437c8a00903f1a841c391028fcb25440aa893e8f1f009401481f10332381c0ce471d83e2207a150c71d12421e3c18d895d10920dc41508821135620841c887e4854321244ae878f06e20c6c0f6829b054225344a383331066255a424c7e312f51e3e4ae871d12420a843c7483385523ef23c7c78f128d20864a181d1127d1f9643c8e9514da25923c7c01f004a07b470f901c8edf0e441c989a68b6716cc82382a912291c760e981d50fc61f844a8897b127e25744a18981072240a481289648df71c1c6d946a58afe44fa340c5c3203519de4a8831d12b918b600f802903e207b417882ef0e1e05a2313c5fb0c0207c41878315073e1d62303c97712a21bc44bd45df8f0e19a22b6c4771ce90476247848114b9046e08d8d431a9204746ba4565835206ac015800b213114ae24a8481144913ee2408489164d13de7cb828a89a30a4478c8692898b1e3c0df44518d422322213c2690d01105638a8bf91eb510362d4812e87ef1bd4262435b896e062c2864353804e008c87943118ea21d2c301430581523b0217fcf3d1076079a17ec3890b4a058484242e386de109c0f342c7906e241475842c58e3a136a13cc837120a341475d87bc84ef162c0aa85de84eb09dc13c836884ab17dc19882b10bde20a2121c06d07c5089e33b86430c0504be2bf85d0822f0704060cd05081a071a051c5bd10a5024e0238b730792187c3e3407d8cf2028c21b407787ca17dc21b405d80d220ca01dc4d11e5100be42b807700ba00ec324800d04a200bc31382ff03063fca017c857025e386401740778076192402e800d04a20174121803a806701041e1402f8076192402e800d06ca0d9c1a9836109ee01dc12a811700fa024c060803304ea) (q (ReplayFast.packedGroup 6 0x26ea4c5c3a9075a16a48874989915a230c2e849318712169404984f9009602bc1e4861b0899249602090108c9b24944c9443f8c9a10fa492c1cf1259227e1d683a91f2a3bcc20644c38afe0e242d284bd075a04bc46088a5098613040a686e5036e2dcc22641fb83f6257a377c4330c05181e3fa895888d73354333421b920a20dc682860718fd07ee37789611262086c44f898b0eca11ac257859303f6258c28a85c1034e259c3778925130600bc2bd843508660ef41dd891f062242e244fc96708fa178c4988765075219442f28988843725144b3821b139224944c187df12fa164444f488b8b7a222a4c5c52312d5227e3d481a3075a0eac44f85b9201524c64988978930b1c5446d4931935e1bbc4b08967124b11f4450447f89c615e210dc47f0435229e017857a914316dc1d483ab138d21ce2c889ac890f0f841f185ef00320f1210dc391043511ae4b7851f12f1086e07a846a83f7086c0fd83911142259a10dc21b13460eac4d4421b84361bbc0ea8486843707ec0dc8439043507ee0fd89d110e5121e243848d126122861d483ab08ee16dc4dc8f7290e71bbc1d58995090e21cc4d489a490e707ec4c2899d03aa228449241fb928a07ec0e989228437086c4b18873131e26343ef899090e725f43ef88a7138621ca4c4ce5509ea390a453c7ab130521ce2c781a3075a0eac439855d123622544e590731305086e37788a713820dc437783ab043626244c588510d1a121c7e4421b8dde086c34687a913ca27a444fc1a3075a0ea41d585b908fa218444f86c108d1086e0d183ad0756402c2dc89e713d20eac243821a914f0eac4ca8999130a121c45349d38d6a3152377c6ef03a627c24d4c3710b1a274a450c8a10fbe26a2450c393114127d60c98755217107ee24681fa9347268c4be42778dea09da4f8c92313df0a9c4af49d58562322a450cf731142253a4e9c68d1fcd27460e88940938b0c8c86849ad87260dc4171860711d11bbe3778944929f16dc1d483ab0d6a4002377c6ef0fbe253a0fdc3ab18ba163c0fd446b87520eac2dc846b0381253e4c1895f12ce26b44e49025123a220414e83ab0d6a0ea42dd8919100a11a437787e3138a06e40d686cb000a075c3d8894f137e098401489ee929f40cc3fa8953129e13344ac49cf8d6a121469a49c5938a259a4e5c3ab0d821b1c21e49c99282075449149c58b760ea41d589c4938f26e47bd498d8b760ea41d5898d138b11dc81289b98d6a378a4dac80508d126c61b889aa8ddf26d44be86ef12be1ea40d189b1138e257c1c887e112f226e44e249b192fa260c4d8895e938f21044bb8591128207544de49b98b2225040ea89b9124527161b887a903460eb41d5855d10f2240c4d587771905270e2dc85bb13f927062c8858d131526de3468862936b16e44b348a78d1a086a377c97d136a25e44af81cb136e25aa0e5c3ad0dde162445381ca936f257c4be89b7137b0a9c49149b994da259a4dbc1a3075a0eac0ea89410b22259c2dc900b0d1a269a4dac95f0fc2260c2dd89b18732068c4da8591128207544d849b58f520eb41d588732016246c36087ce9363259c7508922935f1f844c149ad9d42259a0b7c72d072a05f40b749a7875e258a4d1c7df130526862e28e82845f06cc85b816c844b0894117499b8d2607324cbc6e50f01261e7ad871517b126067dd883e824b1c1c22683af0249133e15884ce92f7107409dcef1027525de1d583ad10c125b61cd907692d30df40ee496586460c7c56f495d95d60c7458849578e461f2c146441d8b0210724a8c4e309be372a4a6c3a31dc5251e084828e91c33dec35a848111c11bf6397835e8cf3372c6e784df1b99186630c86790c05007e00f86fc90bf007c42f4833803e20ca40fc01f103d07c600f81f0844f007c1134311803e0c4212ac01f04a9216e00f885a818f007c06340d3803e034a406c01f101900b600f802c9287007c69d493f803e3c5249ec01f225124ee00f8d50926f007c864492b803e3082494c01f1d4d180600f8600924f007c4db470b803e1c2a412c01f10491a4e00f86928bf7007c2fd4921803e261a09ac01f026918b600f862c8e7b007c39e440f803e103a48fc01f212d244600f9092920f007c77d40c9803e03222b4c01f0ad123fe00f8f548c07007c301402b803e00aa442c2750425007e442826b003d23ee2c185250b5611ec72888b8919b1d0451e48b58d1a0182457c58310d922a624a90dc911b22d4896488b895e14bc286488787420092102c205101d1bf637e885f8b3e3bec6d948578b421f1a419c10d021600ac75390ac9053095c01f8250898f016404d8906889b0e248854443889a110c263857a9043007400c819c903f06a406483508fcb0e4c2d6904a8fab294c14040318062000a3cdc39b1eed1e3e19380788edf210474a8905117e045e85986cb0ba502ce2c08ab7016637bc0cc81168ec70e7c7f546018662180213ac00d04e91d660d38c908df7167437d40a38a5e028a1adc5c506b50d4e00e835286270cc418945058b4244ba225c3570a0901f6225807c8e3b1a6447d471b86fa3ac2371c7d50eb519de1aa8ece8caf0694612462d873620a2315c3811c15189e5b18c9e8c030e6c77545ff86aa306a183c36b060d17ee1988c7885ab003416a450586ca302a0f8c5c31e82109c18841ef8572) (ReplayFast.packedGroup 6 0x275c479832b080e101427a8cf91a221b0c3b38d1b0fa6348a007c0090752347c67684071122275a004c95f0dca041449c8585075a24cc2e888c1114a13041d581a11b020d0441b81af0362232c44088c31006225c45f88ab068e228444e85eb002a003c00485e907521fd480781571046209c41588ed1036060427687370ef6041449c8585002600241d582a7053a1b34364843d01891efe47981fb0eaa064c31289f2865723cc0fd894506561efc39189491272250444f87dd1405227e28b889e92830cac3ee8a088657252449c8941020a1ea419547bf83f6041449c858503420eb41d58a3d0fba253c3d4837d12a6157445f89030ba61b2c3df432b927216140d083ad07560cac6c04953928224e24a7c6af020a24e42c2811713f525264a487dd12f925264a4810506fa1ea449c858503420eb41d5896f0b5236042ae851b106a22fc4818961038e174c21d89a6929307ec4a2c105127216143a08a3d0d5e045c4b349418b52269249ac7330c05224649c83a90ca2123c4488400926724e4496c5ab12cd248e3d4897c91e722744c148a1837207ee08281ad03f6076a319c633127122764af88f312710fa61f48f4300da04a2418c7450e76180a15cc2b9124d1dae1b7817d0b6a1312399c4b51801189651e84af0b8e04a44d7850c88c30e1406c81b6820b041449c423d8b8a247c0e64105820a250208bc481047904164f781050c4a248c4af81cf072616b43d5896b128a15fc0d18977122a210446087cf1486174c2308966820b260c08281170c4a1ccc4be432b865625aa399c7dd067d033e06780e10055193630986110899189608b86251312262c4be4625820a045c31246338a3a25ba312c97d12f2149428e896112de14a44af8953135a0dac41889450b5e26ac43f889b0c1a269a2e6c3b7123d15f63498128867f25ac29089788657145c4b7423d9d1222744d14117847a160c3d483ad0756068c2d7855d117e240c08b895e847b20c44a2410592820cac49c810513e2160c3d581cf13322512097c59f095e24ca082c33f12de25f419589390b5a2504082814d12be08f42be812f0872228424789908afb175445f8e8f1ef6259a21fc795089908f62d683ab047a258c2c085cd1182225c21e8683015e113211ec9630b5a1eac2c0848b132a1cca082c94107120cac49c85ad0f5613e40548105047a2764296892d092a175445f88b1129e276a082c94112720cac3e481fb087e041442e857c820b0e242968bdd09f216b41d681050ba223044528459089a1b94260898c887f2504498832b1272250429486fb087e160445089e8887f0cac49c85ad131e26b44bc41058afe041211ec581087e26643264105926a04145ee829b137504be1d6857f047a04ba294c9491eb614a451b432b83f60cac4b9457d89f2169473d844c865718944bc832b0afe25ac195858112c626a42578941065615f4312876b12fa0e243d881a503f60bf428289830b8615ec21a8433062226e44ce81df12be036c51b89ad12ce254c240836b0c6617524cec1fb133a077a4dcc5c3095e0e9448f8a3d039a42e44d7c5130a62060a4cec1cf12890cae195895e92931694257871502c624ce29884da865726a44a089af13060cac4c785ab1266263c2d585af039e2672195c323065625244ac8755073e0bfa4d7c9ad131e16ac2d7899d1282073c499c2a7126526b6193895293530cfc4b7499f871e01e24c9c5ab13b526464f489f3075e279a3b5c7b903f61fba312c941067e07ec4c589830ed6278c4ef89dd0b061ea41d683ab0c4a26444c946258e82160c51e86af0c4a276a3b5c76b133e2822422c8450381267e4fd81fb141a12042ea88bf11622fa435789a28ed70a9c3b5893983f625ca3b5c76b127225143a08a3d0d5e160c0e789330c4b16ac24086249273267c0e78938934b16ac4fb49a387520eac2d5846893330eb41d58991834616bc6c04159896e062c0ac903893171f744c148918baa2244461476b8b5e1daa2c3c3711c2104160fd810513fe161c4f641058afe16044f54101820a0404015476b83460eac1d687a90b06218446088d2867f07ec4b98941067e160c4be876b12f21f744c1898992be23ce45089668ed71dac418c1cf13e11dae0fd8973067e15fc4b5858112c6160c4be8389128a1dac4a981630a5a077a3b5c1fb12e6257c1c8832706d60e9c43f889b1c52130e2408966867f07ec4b983a9075a0cfc39184c28e6725140e78922867f07ec4b983a9075a0cfc261cf95115a230c86f433f83f625cc2d4833f12fa1ccc4c187dd12f21cb44ac87dd12f2257c0fd8973131e130c18d832712d6254c1588c188e6707ec4b985a90f56257c4ca8945039e26f2312c3a907561894234433f867e25640fd89730b520eb41d4898909da0c044c8895e867f268c3d481fb12e616a41d683ab05f6262c4cc87a903f625cc2f58015001e0eb42f483ab0372060441885d11b02257c47988c1067e264439989050ed61ef24c4c1fb131225ca4c5c1fb131625ca4d1c72f12b207ec4b987a90b52257c1c989911f060c6c35781fb12e616a44ca8945073a41da4cac3ad075626524ccc945132b068c6c0498f875a0eac2e8898f117e0d0419f855c9323160c1b8898e9143120445048ef8b0623bc45c498f875a0eac03c8345068e360221fc3ab0b02122c21f498d853a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c3f582df0fd9193e066886c85bf169489986970d3a20c4680881b0e121ec40d284f902be24ac7c880a705be41c431f87a68283160c2c08b30803b17240ef875b003a2f7407283a110ba050432748f396060c74577475b803a2f7407285c903be17142f0815b09a610fa32cc6590cbe180a36dc73b0f0624b2327c261070a0694479443f8742266a0e4c4b50a19007600e80a0823f0e140d2818b032207140e1891f217a3e440668cc4803b22ac2e481df0db616943d885c5034a10fc34b89230db61e7c28a85390c9e17544608897087e1a0c2e484a1070a16943d1875b003a07240b681b70152047c1288031129e1fc45d041c98b9212841c285a50eb6077c06f8939036e046c0e488908eb7172436d85330fd91b6e2e481df0db61fb41c285a5036e033406f891f0b8a1bec4a989330eb601b4233475b8a1e42c43c1874512591b6e2e487ed0eb617240ef83850db60e8444849538b4a1ec42e281a5004e12dc1ad857b0f0610dc34b844c8db742e436d8f4e8eb706cc3ad48758b4a1ec41c281a5004a0a1415e8697096a09323adc5c903be062c0c8875b126624e40e184a1023501de03b857a8eb717240ef81c3038a06440c581930b4a1ec42e28385034a12bc2f0857b1f22009464782bd205a14242fc844d10ea1d6a4a7c2a7176d23ce3b6836890bb09845ee8385045d04be09780a08ff7006c0b6401d8b92007409787ea8aef0eec41844d38322070c48f84059f223fa2097cbdd03be01743f688db0ff61e0c1ad8f2880bb236c3d88bdd0b4617140d284af0bc2134c2bd84350866247c48388ff07be268200ec01d0bc217240ef85c5070a06940978193031606440e281c3123e3e4406680a70aee323c1b482bd0bf21724257885d0a120f9402e8405023521762988f61093f127c08d475b80ba046a097c5c903be171409784668db71a7434b8830825f17240ef81c9003a21742f0859f095e17141c281a504c204340858693120e41140a58361056e23cc2f885f7025e14cc42f87830a1904be0d2859f095e0d842bd89070eb61b6c289812f00ed21762e481df003a167c25785c5034a1ec42bd80a5086e1a5c42e844c803b00744a4c57f0b022ca2436c0df123d00762e481df0742098400e819311ba0a2a36fc18b070a247c0b680cd036e158c053401d915617240ef83a110da22fc74785c5039a253c00e80df04c20e140d2822f1d9609f40db82750ac225243a486de9293144c4a4850c84070984101494f8b92077c0e485ad0d2609844ab84b70b8a0d6c28989498a722512436c41d10da2c9a4a2c1831dc5250644884f891e7171408588f30d2524e606f803d09f124ce0b6802b019a13e2496c81b0899248e01388f3896e0932455c5c90fd9120e24188aa84070e14101407f86d601fa0fcc0cd03f123b65ad8521169122ae2458b2691470c7458048a18906122c5e1489f8912298244ec6f10df22d123e5c7230f960a3a011c023003205b2448c1a504c208bc0a0802490eb111425041159b0e04546d64859834a24ac60a8263004920b635a8d3488f32d341938ae6843303d42dc82190d6a11e20fcc0df005507de0fb81f90fe520ae15b802a904f04a47a3892890470e8c13081a5004a0e1c3d88d2703ca30c45c7869d124e134240dc69d0d2e180a07dc8cb06d603ea405c39b051920261b882c9135516ce46088cb059216ca400c37503611ffe2f98e0c8ffb3b5481247f7913621b2303c5af0c0d1fce2f485ea8c47188c43647c18b06174c77788bc8f7f20dc74647758ca60ca43c046078b562df212fc25f0c0d1d9e2db8c548e6f1ed479946d184023a2a263c9b31d65002600484c682cf00240b340c180120302361c0091ff919160048fce802f002400b463380122002303c00910e917ae00488a28bd300243ff44cf80121fda261c26312511306328877e88eb162437c87c088cf0e840e6445194520a9c586443b8d0622da20fcc2d07020ac419890231e460d4c49586931e8d10662d58b36880f0ebc3ba43e986ee45021d6c2b10add0b4e32982d3065220221d5c69d124d0ea6130904f05961abc079856c868325a419fc6c122110cae24086b522110c0e24090dc85df20dc482800906fa164468281b110a204f401a8a3a83f70e643d581a31d2a3a3c181887083970ac41978c4e830b0dc442c883b1c2106062c8883512061b44431415784c2114208bc4750c1904162c7839905de119c882401380121bc402c8ec5180a243409e8153100e06140e3901f1059002600480130c66002428a88f303f6045c4fa8939002604142c289670b56055c2e988cb1102181c4af4157898624e208bc93900120cac19f40158c8a0fa2009c32b12f10026195800913c207ec47983a5020a24e42c283a9075627e408b8481053a1abc40589bf01e63be2004c009020a24e42c281a1075a0eac00989231b01004e00488f303f6041449c85850b56254c4fd89db06fa072c4f987bf139a3844191838f10f621fc3f98d93120a226c34180a90baa11cc21d89e91e62003e1dd83bd086610d418889b8801324e4496800f0012041449c85850ba2263c460831b064626b441b89590ffa133a007c9391326041449c858503420eb41d58d81001e041449c8585075a0eac0d08d811122275c47983a90026335c20f841919ba33443b386c319e61f4c67340139122) (ReplayFast.packedGroup 6 0xb5e1c9838f16f109ee2ab88d68417168449d41f98e3a0c420dbc92703e1060e2998577217105de1308886819b291c066411f9182232c4408808819b24e453540a583523882003c00721b1017613d80d1005501460288a2680ab1ecc13085f4803b0e4489540078b92077c2e4801d000e07e4052805500ba14a43f7405d8ea21d2c3aa85e10b92047c3f78745067201743e9881b0942113438880cd0dc610242e484a112a63e9a066c11d00e63e9a02ac01d074a172400381f9034a1ecc2e184af0b3e15ec2f080a5070a26e43128027019a10d40b88193146e0cdc1e283eb0a6241c427a840b06721d142e484a100aa254c79340558b92128452b8a49149e227c1838e391b06355c31b8054800f172400381de8077424450f40078dbe001c00e8741007614e432b85c30306144c2b885610b92128c3d98385034a05dc2be40af8b5615b201dc74110ea0ee2003c5c903be00ec00e85c30f6606942e483a50316193c0c880af036e13f42798a3d0fde1694003909b10b205b400d8157086d06de05781910c9e062c00e83a500760e140d285c9036e082c3a587511e52057c7c882d9050a206c3f7420b8c9e062c10541b78316170c3d981a50a02141c51e87ef0b4a15ec84d815707561fec21b40af8c9e00ec2e484f90fdd00ee2e481df003a0e140d283a50316193c0c880af036e00ec0af82de8077062c01d41b7803a02bc3d187950a72064c327818b0b9206dc2b188dd0eb632cc5ee83a50f660e140d28337078102be00e874103160e942e187b3034a02bc26988911e52102475982db05ae1e9a269c01d147a0644327818b0b921764105c20b20e2012c3ad40af803a17240db818b0ac6193c0c988dd0eb60e943d981a5015e21b475940af803a1d0451e85c30b9206dc2b08509032217640c585630c9e064c1c288dd0eb60e943d981a5066e102405743378be60af47ac40af870a069419b84d30f4d029600e85c9014a02bc0fcc6810a661d042e184af0a1201bc0d287b30b3e15ec2f083850fba06dc0ad89071f2207e421a8fd5050506de1c28933036d1afe2d790cc8afb170c0db85611e6a060c28944c79b1a35ac0898db0815f17240ef857d003a02943a085c3070a28f405783b90c9e06442ec85090ac206dc0e185c909461afa1dcc1830a1d02be00e80a50e8215f41ad8a3d074a170c3d98385034a21d43278193112202bc5ee81b70ac6070c3ad8ffb0772102419b87a7098e134e8168f58898f3404113881c866f06942638203066d131e6808227098d02be00e80a50e82170c2be83a510ea22441ad87b3034a134c0578f29009638743d382d71d65134e2e4801d014a15f443a88830c9e1d041ad84d3038600f408d48918c9e0d6c1c2850920e215840db81c30eb6057c79448838c9e1d041ad84a117ba134c6168f2890eb1d041ad85c3070a253c28783dd03f206dc025843e8afb17240ef85c9014a14e400e84a30afa070c43a8e810406025a43ac64f02351afe441811a8afb029429c801d0e8217242be81df030728f40c181288afb029429c801d0afa195e072900c8afb170c3a085130ae2158429c87b3070a06942e481b7094605de0bb8f4a85db35946b486bf1acd02962e481df003a04bc43a805d034a1ecc2e185a5095e15ec29485e10b92128424182ed0a2a27d43a28339014a193c32b807d134238747d340a580ba06943d985c30b4a12bc2bd85290bc20e1427c8d8302b602942be8dab023e044c2848d5708163a02176c01d025e21d402e84830b9212840d287b30b861694257857b0a520bb432b807d18fa1d1419c8e350d8238ca176c05d034a1ecc2e185a5095e15ec29485e1070a13e40528da10e8a0ce46c18e2f1b5614c40898e811aad02961d285c3038602944b18625086e31f41768c4090eb17240ef86df803a0e94097892d12d216942e187b3034a055c4918261112204a46d086df0c9e006c27c804910e92246086889112b925a634b8fdf089922461d28385112124b62e4892d03bd259e5f0828c925b007409783ab82b2170c1d580df0c9e10fa1d5c385034a0e941308b8f0f661d642d284f9125a20641d58a3c92c719f484e492d8e961d4440d893b103231023a2c745125a2bc23a2c92d0e89257e0ca818d00551d1657f832715b904be2e487ee803b0074518812f003a1d142c08a228e8b257c00e89608db71d1436d4961865628924afc01d143d25760fc84f892b30e4c45f8c371195255e18e8a1a84bf0cc44ea409f813e097a4a9cdfd1445253e2b08dc8927329bc37c8a489267193c0ef41c5838a289a496c96512b920661ae8818880b0ac418c43df8d3e1a64301427b880a00aa0e2c521145904be2e481c5025d082e0e181de838b172405081b5838a1fb200ec5c90fda06d400e85c90fd6071638488da82ef05dc22d41b58b921fb42e481df003a056410580cd01be00ac0e281b3036a1fac680870922661a7434b881b04f620c41ef82f510bb1e8c28745c58f2a1e8c179449f8f061e2c17942df9f2209f416cc00d05b1082e00e81c50b92077c3f581590b8a13e40af843e838b17243f685c903be193c0e1801d02b20e1410585c903be071429c864f0386064452f849e838b172400e81df038a070c16f420b836e158c3ad820b10b921b61ae8d2690bb09f41ae90f510a91d6e0c8891f1f22029a16fc1590322)) (q (ReplayFast.packedGroup 6 0xa744708c55159a192418d86db0f4d192e05e826d08221614540857f165214a457181cf153a2c1c59788f72065104605e8411160d09b605e8b07028210420c0c18106e230e40fd826d10c5134e0038a2305362b32208c32b164d0d9e58b8939156d0b7e2fd836705bd06363a4839b034a0e0419882550562340420884d31dd2180c0c686011c123c7c01582f104ce0b621f3c6b518990f5e3288e30861318a459340139d8a240c74a8f630026290a141cacd1446422c54040bd85060a7414180bd053e287a141c0bd000e28641538ac884772c24063ca1f06122c4a05ec4fb017a0e8408481cf1b42031c32587c10b5608ec46088cb106e241444082830fba261c1f3881d06da0f5a40eca770fea2b1a1f3ca7d07ce2b223e0cb090f7f0a74567464b817a14c61d082a182123dda063c581018e3ddc150832b151e0f9c56d42a18b022cfc150889e87af182c4c440c78b022c545788a7d1612031c008823b0d5e230477c88370c162b2207dc96312d610da063c5ab0b5a2eea05ec0bd1532031c0038a1505362a4a063c0bd018e2a6407d87dd153e2aa42d583b986e2450207dc0c7017a2a6409780fb041b0a7454940fb9532172410680c9153e2a5454b85ab01f608ea063c0bd15322aac2c0832b153d02f60a387c109f60ee43df87dd131a0f5c06387dd131a16942c085af0ba6230444b80bd219e03cc14786b90d7624ec341829d12ce2b3a05ec7dd0b0216bc2e988c511c6230444b88bf116213744ad8b1115e22b241ca823302f205cc34880bc818f16941c481a50746170c3d987550afa371c35c8267124610140ca80c70e210f5e27d87bf0fba16042d785d31196220446288e31182225c45f88b109ba23a44ad8b1115921a442988af1072a08cc0bc8173017b1afc079828f0d5e1b3c58486510c9610bc23480f70fe20f5c05e881c8a63160427d85af0ba6232c44087bf0fba23a44c685a5034a170c3d987550afa1abc35c89230a6123a61c8829d15ae44ac5624531931a16042d785d3118a238c4608897117e2c445848ac911d21a4414c86cf0fe22acc324865101522c1427c8531011605b40248252931b16042d785d3119622044608837117e3a544c3898d022e2b242eb8f690fea433c0b8831b158e03cc836498d94ee262e14e8a7c8f7f16042d785d3118224143df829d0ff22b621dcc5810f8213ec2d785d31182225c2e4898b0fba03241dc81da93171f042e487ef17d21ae421e81da9313261c53e8e1114f5161e56c8ad70b0e2b1a4c3cad70c162a2a3e0c5c903be16bc2c087c1162a122430690cf1182232c079883711020a7456d879b04c22c0c03f8aef130e2a3c06c8ec105462b0a4c3d10513070a8c0548ec1158525f614e8b0892f30c6c10f8ac68f8325e447288be85071f0414149798b5e160427d85d292ef0dbc4ac47c18b02174c3e088c121ce2a32351c39b1f1110f61c280d91d9625cc35143b9871216941d181a504c20364765820d07721a0c216843c92e70e1413080d909e525be13085ec92d709a4146416182c2056c4b4c103020e00aa4b3c5811f85259634186c9132e11324aec107051d254e1478103020e24da4a7c171210525067ed82ca92730ccc0458fe4905720ac1c487b10736069406c84cd128120ae1cd81a504c21e6c01285e10206041c415442988520b642f6456781e61e6a208c33108210b7e198885a841b0e1c1d1826105be159c00286831d161f1c146820d0e06249a16fc3a304c20b7c745820d12cd03261cd82610afa1fbc35d83870f36041c40f80550e6e0adc0644933814a00aa120c4950482017a496cad70a422b42474c8b11d2a068c21784690796142428784a702e215741a381be917b22f456748dd8bb21422141ca77136e2b62132c68d0d222b62064c0c910360a0c14082651f22083c30148a19222300244fca830c162b3a448cadb211a2cfa447c96515e1221e450889e8ed70e543b548858706261a27ec61d110908ee2c0823a89071b2c27e411d892a0472174c48312a50b6617482d890330dfc40c440d8a2e1032181c5ab06050b5e1c882d69107001c2284875881637ea30bc0650c2d0bfe1cd82fe84ab0e6c12a42c786fa0b1a436c36f11d113161c884c48acb0d642b244d18742134242dc37f10b521763fa8a7290b3160c1b8807890ab16141b78078903b18cc44747f98d1a42ca2f3c13d00110aa61bf82a90ff2179a3fdc5ab0b5e2dea3fcc20106751efe5838b130f822b223cfc37f0bcd1e563fc88ca8ef7340438686028ee31e8c3cf82508eb706442ec4711925613e2022c2170092011427c46e38f16217236fc78b0f46143234bc75506290ee61dc82348c4b064c3aa86248ccf258c7bb45e7920a179a32bc63f0a1100fe01f803d10aa329a327d127000518e602083c88bcf3abc3df427f9e3a179c13f46378c9a199a308c59f0ccd0f6631c83d8849b1f1434b824c846b1ecc11a45f58b0215fc5e2459f8c223f1a2bec5c318f9158e2488b188aaf0104047806700d23a0a29cc74f0c0507be25a874f03dd144e70285088a0f1dc427ec6c10d9239820d4c1a91e2113ce141861d04f9134e0ca9034894716b455543b98ae6419c1b443ab96123a8454c43018ef60c043c04337808210aa183c2f31efe03c216fc5c30d2e1a745f083111e8107e63e981f885b712bc284806f1fed) (ReplayFast.packedGroup 6 0x9844b7827d02462a22028c23b03021ecc02880fb03761f8459788130822075454085910a7e0aa457140c1827a0302154c37f1db2216c43d831b136106ee409841103aa2a042c88af506e21f845978e110a7e0aa443d40fb830208ec02884e5037603ec0e98a93045a075453944798de20c9c43640fb83aa0e7c2df83710f66074c5398a9f0d1a21440028903099a22c454a902b15421e6c1d48593020603ec2d8857b095e2a8a0ddc1bb0fc20e442c6837110a20a744818ad705463a5429f8aad158a0cbc56790eb0b7231ea0ddc7e107220dc43d9868d10a20014481890f099a3a5444083a706361e6c07981bb038205c42da869708f113960c0823b00a216341b88851121a243c403888109ca074c54b8fb7053a0c847d58a9315220dfc10081d510d2318453944e5853a0a8c487888109ca1f842c344e586e2243c44089b1121a201c0ea82610fa21d94191874514f6139455847d184c20dc448788811362243440387d1036202a43f087451d822afa3e8c7e11515014602881e685530aa457142b7834a0e1402a4051856e1f44028837110a22434403889f142a286430581d11425227e1b88851121a201c62e829b14ee07445494051856e0dc4428890d100e240c458858d0f660a9c50a81a703a213345098a25035e01441d486250b6211423e8c56d053a1f4444ac2a714311f461b88851121e2204346826103a20dc415382a3143a284c50b8fb712ae0c14623456d854e285215bc37110a2243c44087b3053a26c41538a1906360adc50e87e110b628b41938a1a856f243c4408e110fc228b211dc181161e08ec53e8b070b1a26dc48588990d1a2c2423b8fc284770754583823b15920adc0e88a99070a06943d982610d462b7c818890311621e6c82780f30d5e2c242dc856c847708ec58342b7835a3bfc50f8af1056e3a5474d8b08856f1234346858d112a3f0c584418183020adc5ab8b15054e075451842b783020adc5aa81d50fa2074455447d1945e0b5e7508b3c856f06040d682b705ae2c3c77f8a1f1d422c2216bc89f056f060415b81d5161d0ade0c082b703aa2cb215bc1cf07260a741b888511206243c44083a706360b5c0ea8aa5056e2bf216bc7d1043e0754552418183020b5c5ab8b1516662a3c5ae89b7045a34644818adb14623a540e98aab07221e6c0798a65167d0b5e0c082d716262d541538a2f053a2b6482a876d83a62aa216bc76d113e0b5c583489f83ce0dc4153885112063a3c7bd8a248edb1db45878b0714fa26dc116890315923124439c1d315311db63b68b2d053a2b3482a881383a62a723fec2a3156d1db61b8839310a20a74481890f1d1e22047bd83a706361db43e8c1d302121f2e3cd8ad48edb087c54f418582e2222a0c0c181030a2cb458381d303cf0a9c5114185830206145ab8b15054e074c5184185830a1db416b868d07260a9c14e8a13143a28641518c4700c2285c0548eed12ad06160c0818503a62d520c2c181030a074c5444185830a074c57e41858f9626dc4878881030a1a3462380a9045a079c0e98ad51dda321a0c2c1850f97074c587418580fe3dd20c0c18503011f0658a8795854e28c23b6cb130d570a9c51742d7943e346453e4185830a0b5a33dcb5d196e2c0216bca99155629cc554868d072608b4623806115260a8c0548fab1dda2a420c2c18505ae29ec5788b010d1a08b46238ac7054602a47768ab085af0b5c5ae8b13151a041405480bf15b2098476083d185462b0216bc2d7162a2a3c14e868d15b6311c130898285af0adc5848a7d204a3b544db4185830a0e6416b8a7b15ee2bc45808add2052409216bc5bb05ae2c4c5468aed226e0dbc18e8c5485af0adc56f8b090ffa40c215bc58d06e230e43fc41d996aa1aac5874185962a2a3c5ae82d711e622d20c0cb2d16622c1c5998a8115ea2a742c8818106fa0e4c2dd8cb7159a30e40c28b2b2166320c59786830dca0adc5718eb903b202a455b83211b250ade815831d10e62ca2101c1a500aa0adc10143cf879e0f443f942759eb61c5433d82f104ea3c123a4c59d0e2a3e1a261c26700550eb619883ac873b0dfc0d3839d06620ac48118f7f05e2310461e82d90e7a130a383c84712361f4236dc32f19d519de8658a368c970e941454555874a0a822a9c1090f350596158871505ee05940ae8929020204a2101c2030d261e6a294c37f04c21db43ac44e5860a06c2261c4c31025134e158832f18d624a47d4416d835205b21a2c7cb04390ab6040824e84db1eac21786b51da63dcc23484e5068a2182064c5a90b562f2205ec0bd160e134c13683a30b861ecc05e8b0709f603242a685530aaa16142bf814115022ca40e787dd071206942948a9d165e2b8c1c8836b064e44ac262887910fe05c474a889b0382175407985151fee1d543e98af5055a19dc60740c984da13ec05e8b0701922a040d281cf153a16bc86785d301e6232c440829d159a25cc3cd903f15ea2f8403f8ae2819302f458380c908230a7456640c9817a09b420887dd165e2c1c2e480c9164e2bd43ca8e88882302f41368b0716622c9c74483031182232c566883711023b641bf8ae31f8201fc4048b2915ea189454e426d817a09b40038acd14460a6c583426d817a2ccc13685ad160e10442c2857f15022ca41c4852915c60dac32587071e9e14cc59386830d6a))) (q (q (ReplayFast.packedGroup 6 0x1bba359c38b06d10fce6b290e507e63572358c04b078902260448083005504fe09f8f6e8397072c1c3800101ba1aae3508eca8d3b0294069469786660ab2336c4af046919a61c187151eb614144a3866791aa23ac49346538642180a30fc08b093204e2267c5a105fe0cbc26784f72221179e08482cb043a251c2c7c2691dc9082e2d0911104161c4c35d893e8b1b44cc3f644f787461c4c27b44c18a3e13022b6c5c70d2a1a6c267893f124e1f0c44441f183e21a5434d81b706221c0c39941f18b4244441b1820b0e261aec0f84527895e168426d83bb0e0206da27bcf2b09e71f4c2138920899f1a5434d892089931a6c10544bd8abe07320b2c61d02c912c61cd8940808b0e242d290630089005e437801680eb1f0c6fa40578802015c2678074891b09841d183870f36049c083800b09e61cdc493894c88ef1acc35886c2881f0c4439941eb8952146413b41e983d207ac438440b8d6a1c621f5c6f106ee22321dbca7302fa29ea1d5c72f15fd0dee1be837b14ed02fe54180bf159d0d663948afa86ab29ec3978a8686430e6c199873d20ad0aae53d832114e909fe383887c825b04b43684279a1ee1fd2126c37d04f108b6560832116010866860884e840b03d456741e7845a0f8207dc66d15a1014682e9032800300045878051054e28aa028c001161e2cb402881e7040a086459c842f08ee1f745ab839301f5086658781db01b22ce43ee826110562d5c57e8f7b123a0a8c4408abd00fe3bd2102c00103ce081483c82a0840b00043f68b0f03ce01440ed85a508c203640a682b7105625bc1558c1515fa2d4c0f98ae900fe0dac85d887a83cf00040e5cb0f053a2b5207dc6b51a6a03cc01ac3a11eed00060288001006a2c1c56486910396287c05b81e714fa163c07d860a83cf00d40e58a1f160e07443ef8a99162a086458441cb806a2c1c564869103aa29f42c7860b017e20e444c8441161100d63f1803483770c7453d417b863a1daa01ac03503aa024201ac7df082200d4048413d8b1e441201ac1d3041a0a741518ad714ee2b6c5568035103a40cc0e58ac4806b0dbc43c887b1d2a3a3c41b858f0c1605ec0d880350279024614e889480fb0a8c556402583a62a9a002c2a3142d000602887e3004a01f40288001004a02440e88005020b0eac50f4005812207441c98105091a17742f18181000a15b20c0c2a7144900162dd842f0d6a40940028919079626d2002c6b51d263a8462680f302e200147af41058f3641540798a15153e10bc4e74093879611a2048c7df0f810006012800100fb079c583402583a6075402887df00022c1c5998a81153a2c9c2db836f20aa1ad462a8af506461f8c59740058a16143c25a8f99051d0006028827f0b2e177400081d704c2069c1d08025070e1ec404983b7000a01f426880270292093203ec261034e0e8401287b10516199c34981490af5001613084f71d9500062f185e50bba0984028818104fe1f8c1c385970f62074c0008091037634ac1db83550cba0814082868310360014258857b0d5601f2102d04904090d563348f6b0bee0a3c0818107001610dc82c802a80fb01f409c420584c20e1c3e38ecb11fe132409390a5213506ee1c3869d0c261f1a082cecb024e0a3a048c12b0262022c7658de7051d00061308051070e1ec408284770376000404983550b6a024459d86cd0d961b1c73c8e6f1c7e1f0c3bb8e7c81270e1c695809309e50006205811104c20fac02883870446081469584bd06aa02448278b3b0d9a1b2c3638e791cde35bc3e180011cfa20443b48f0d1cfe4194293435584c20d647be881e837709841c387b1066e10ac09581310116020c207879b1d9609f475b85b505161f0c1aa82f3029a2c245418b3f0376163c171410580a21a5c20581050b1a09841c387b10c3e1b142f3461f84c20e1c3d88cfd1aca16d471b8e310f86187c11f883f1eb634aa2f3c65314ea2b0c5598a9106de16ec62a877913020c8c67b86a315610416205826107d601441c387b1040a34ac2f38b1116b62a2c553905515fe32dc0828b4d015212bc765835102721aae081824c8bcf12f41118111070e1aac67e8e551aca00044088f0d0a4e13740488507209e1f0c3ae85e68d571aac28387c30d8a39ac3b98e588d571b2400280918c861ec435e80910cfa3cec3e3469784c20e1c3d88337085604ac098808b0106103c3cd8ecb04fa3adc2da828b0f860d5471b82f316222d6c5458abf15fe05342c7832105c5179e73287691cc508161c3869d040916d619e86a30675163658882a3157d09fe1c3826104fd08b6121822c8b0f285c1538ab289cb0a9c510448d88ee123451242a994fa08ee585815515bd08b6321828e83b320fc4c0872106522c420ddcaf716120c8c59d41818fbe014209ec94b0222074c5498f63148640942f340b5827a02dc05a8a76827b284c05f8a1881f720e444c8901161101460c0805116262d5407d86ab02461db45988391167a16e43cd83a901e6211207dcb130d561db458980fb02470a7456c40fb96261aac0ea8a8d16020e3c1d18261167a16e43f08b590fea21e474a81c101e60a2a028c23b00a22cb40ec8903121e22c444080fb16720a9c5158123154a073c0848a89045a1f2a091c29d0b720ea456a40fb8d1a0dc457e8fb700fe0a9c14e8c8715d228ac56a820106fe) (ReplayFast.packedGroup 6 0x2ab2110c3790b0a06ba108c08500e1082e2088b0683331974331860283132474147416583120dec0b2418f96b245045974189828213ec2e988c1120a05943e8885106062b320b2c141023b2d7459e832b162501361208a8c808f047402685c90ec2155426e81650fde1fb441181cf0312042c0868711008e03aa0c4c1cf10460e041d081a70252040477483690ada099c22684d30d4e189c326820909f202641294165823a01342e487610aaa13743f787ed0d160e0c1d081a7025204043ac8ee906d215b40a5832f02ca23e417b819d19563e4c5e9825321023d6a0b2c32f0ada0824353828f2222292c35d89270ac222820a5c38304ea0c1a08ec5c90fde013408e81090b9204340858761034e0e0c45590d912561c440a5833b099a0ac45e68bcf01d5052e4988715082a3a5a08ec8ab025217243b083a1034e04043f783831dd20da4133811d067640ec0c78929147a1aec488814b12562f3c388414b834e0e8445581010b921fbc1c18ee90252047481d8a3d0d76244419d876106d2099c0f0814b1eb60594333414b915604a408e903b147a1aec1d0855509ba04040d385c90ec21fbc1c1836904ce0cec4948189009a3ba421b87590b8e052c3e286a7097615ea0a5c1a707420e0c77489111276158445082210422255a08ec04d115604a40d383a10aaa137408085c90fde0e0c774876106d2099c21b87590b8e01d44a587490a8a0b7408e89390ec618aa08ec5a520861132080c35d0c9501362e4804d021204040e1854703c230b434941018b921fb42aa84dd009a043440e810b0212082c3f78199099e171c2d083830ec20e840d3854505ba070c0f08c2d104624dc495843f18962f940a58287097228f43af8cd50202444417b8453048e10ac08e8e550d8a3962080c4dd05ba17242a28e0f0c5501362e487ef0fda16842b691110d360134333828e809b17243f785a10fda06642aa84dd099e04a42b691110d06082c2a282dd0202073c32481b31e4a02640268d4717a616d412946498b4244445b984f88203155426e85c90fde16843f68199099e15b4888869b041607844a38a4b124e0aec2d083a10aaa1374267856d222217240f08b73025220842e3844f0201082e2e487ef0fda06642e383830ec2155426e83a1034e082c0948109021604340f0892b185a208c8798c4b17ca1c54707894d050e151416e8cd50c5718ac36086c51cd918ae73986c91cdd082e0e185c90fde1fb41c183a120d615b4179820b0cd23042105c55509ba17243f787ed0332133c1d0906b070615b4179809916c620842a282dd0416073c22690f30d0606cc5e98d4704ae16d635786490b6a10342ea848114c516d646288e30a561b3a2b6c7130e06249c147420b870607840788c6711e106662e487ed0b8e1fbc1c18761034e15b40cc833b0b6a09a4143820b0d3624fa0ccc10d021604240f08c2d03321c44625862a89ef168415884f71f0d15b62e487ed0b8e1fbc1c187610aaa13740d3812912820cec81d85b5099a0ac40c4818f147a099c134802b0d76082c61689110ada19ac4abc13f05ed25062e487ed0fde16841c183a112821c542828985051a3e1a4a0c5c90fda04a43f783830742151416e8941039e14c44788939056201d24a0c1290b8e0e0c1d081e1185a06646e1906b0c56252c4a0428d86ba0ad4493828c929b0e840d38ee912220bca4a5d0ff19c125066ac8d47142d24e6410906b1ded12ce41b908f0ade2b6211ac4af034e166c25982349247249c51e41ed83da285a490c1090742251c48ec28b1dbe3b74321844a9217039c79048e984c20dfc5c445558b9215543f748b598120a2a2aac5c90fda23a445a855511ff2c3447bc29d15a523c62d091110e261c0c493894691d703c417b82f309fa0924123842a91d3172405e81f10fd923862408b3e917b099c7f448b58b92114405e889f83c205661d08159185a1a4c7a3823c8beb137416e854f0b0217d40b78af4865b0cb45494899881a10945424895a09a1834597483f907e2a82446caf1196e2c52437ca9910fa2bc2434c29d15a1017e2e48ac91626437424a84890b06017c50f8b07121a176c44d882f0ba1216e57a8cb7166521162bf85170e4920fe57c8cb716911c9683e817d0dcf2bc436ac29d158d12ae1d78b18865b2a7c1818aa8855f160c2c28a8c82eb160c2bf8b4681771b9c2558725055e1b5200bc36f0b0a0e442d7860d091222fc46088cb219e3a5441b88810546175c43e813d074e01640ba832d013602ec00b48398d8e1b2c38c40c180b203040d7481f8bb6077a370c5f91f650af637082bc903b005478d8a3c903723042064813a2822b3238bc2090e2d09061208a7690231cb452847d1917a2c9a3e5c1c30a8d1cbe393872f149d0e761ce87c789ae2bc23e1c51716911de61d78b248e7b0c8c39e447b88f6444a3bbc29d15ad1dce14e8a768edb0b6c2ec9070883316a420c476b8312151a3b4c5c70f66069c007c00f1d2112ce21983bb06220ef44dc426384c63fa2080c101027232ac0e6415d8e1e12cc0ae85c50a051d762cd871a8e7b1cb44784401879a1002399c5830b0a2da2390c323158d0876397834c828b0a7456d408787360ccc3a190e1043a0c544b690a7124e040c08381450cc200ac04382568e0f112c14646ef8d0630d2368c0f700b20bba361cf310776)) (q (ReplayFast.packedGroup 6 0x11c001804d00ea010c05e84190062073c19880851dba251a042c269069e0d7408483a10d4e44cc2af82290399013603a8043069e0d7408483a1009a00fc0e784d5025101361a7835d1bea11347c384d50979010e0238709026a00fe05e84190063073c0b24003800600c413082011d822dcc7454031808e000c19a803f00ea0ba405e8419008600c410383a101da1724026810b21e60782026c3a100860a2a018c00300ea011c37287090282174c45f8e8f00620cd416582ff10661e144144043807e01d405e84190b921284174804700060cd41ae834f04ce09a40218c0905e6082412586a7010a01345af892b03c102161438506809b09a403a8003008e0cd417480bd0832010c60482090d4e00fc125834f06ba0bcc13383a10b920a3c35e82550c8202643d381cd0a2a150c2af85d5010a44cc460892b0099010e1348075008e1b9438486010282174c45f8e8f006304d403a80bd08a200c4123403f808e01d40018335007e199479f403f9ff6096201ec65b04ad00c605e84510b5205042e988c1120a447c517829b1625000e03a80bd008e1724174800308a200f425280970a8615bc0188d63021a1e841f190e51f8a395201ec075017a011c00183310742172401f84a1008604340468da5007a02bc86d80c70f461e8419b40af808e1e5c0014043994604a41478edd0c7100fe03a80bd008e000c1d081a70b9200c4085810d09421e5c01f804305aa24f40f040438b920ba425082611ff608e40f6403f807e031c3d087a3085500fe1a7835d1ff61262018c04700060cc403a80bd07421724250879700620a2c130826701d6046c0488a1e80630e84410828b039a0d741a7855f03c2057c85782f6800701d471d807505d202f42e4803102160434250841900060234625911921e63e5c29481ed050602d46c1823f1a89000e03a80bd006210642e484a1021a0ba402380430c2e369401f812100061b9438481410d52174c6c588c1159a2b6448282650f75010e03a8043015d031e77e8788815f3fec87c404380ea02f401884190b92128417480470e121bfc0a085d3117e230445889050086031c3c980ae818f349c0f040af8d52105428380f30d5e02bc68a8ab68087098413482870d521964283403180ea011c1d080432232155414880310cbe0f22018c5c909420ba47fd83c90062186c76e8ab715723a2c3ee8aad08a6031a2aacffb1811010e1d0804302b20a2a021c075017a1724023841909420ba41d081a70e1a1c2437f814108a2174c45f8e8f008617ec15882550c02112c774829107021ae40b240438e120e84410828b02520d741a78261048e010c4858d8b1ff6000a1f8c3f11c95127e2b08ffe877f2c4c6828a7c856b04241d08da90322062c11e81b581a622f20cec28f051618ec225415986ba0d3c7bf41358e1a1bfc3c189228243369464d4075808e17240ac812108420cc415885310fd60e0c2d0858d0bce01d2090c13502b2042409080470fba14c41d080e7118d04d6090836302b2042409481cf008e17241df8335026a1e1c3c9865b0cc2127c30182b51a023004410819d02860a4c1794135866a04240948555026a28f449386ff1a020aec3d3819d052606d22aac33518e2213401e80f089ab3dfc77b43bf87420564084812102520a2c1a781cf008e14c41df8821020203c449c879709a719ac17b441f853a2b2a1dfc129074234045f481910316249c1df8378824317240ac87eb0b4216340238709070614c408483a120d6107c49084d306361e8c19a87a10f16048433590110933012c17b4229904203c410982f6824314c40e783a1034e172424c8229066e23ac33582f7029a048441785550a2e1f0c26a8a8482430484470856d113222fc4608e8f106e06cc8868e8506a915b654387e9161904866eb81211c8639742748ad28aab2d4454384d58b0a0b8a269c1590b921fac2d083a10b1a042483580470e120e0c29880751efe113c808449f8f0e196c15d8602889f116430f441f874217240ac87eb0f62069c1c185a10b1a0424835836904ce08f406b80410627113c09c4159808e17240ac841f062607840e18c2d104d107e0f0841f0e121faa123cac709ae2b6a0d9c7c71629056602385c903661ecc0f0824702021d640ac4247985a0e043d983a10216043449582471896127c1438a3c82b3172402381b303c2056422885a90fba130e048805e88a72ab414d8a16836b0cd408081290a86171404c8fe48367011c1d085c908a61374261854321b2168c61687eb0e1244cc0da869b09a63d1c835856f0ada0cd487984d517a606cc35785a50aaa351a2d2ca31144e2874510857f091e00422b6d06b0702025c25d821306360bdc0d9856c8adf145c28d8b1a8adb351c50f8a311432289c50e836d0d4915562a388d50f4d081e1038c9a8a8f092c45a44c388a6011c2e490d90b4630b43f58709226606d434d84c309a7042c08690f3127a0cd410944c38b921fac02385a322661a6c0da8c2d09ba0e847a384c30f460cd43d0821309a6145c434882e89a708942c344b387420a2a026c04d142615bc517404d89660132261c70921e612ec0428fe48977084c45a44538b92227c22844158fa22cf205fc0bf164d0eae7cd83ab16b50de6261828a860f375c2748e4284eb2a045978af50fea2c1a123cc2d21a9090653a8ab70c16) (q (ReplayFast.packedGroup 6 0x103445f8e951d1e21bc064887d16063dcc57b40e7817a2c341518aba802f02f401b810b02360464073801702fa1224119411b821600dc54e8aab15322a5c24483930439042e05e8b8115462cac5868afb16a22a1c4bb860c815f00d40188261005202f445584fb083202bc06c82b7182a13e2057c10b006a098400180370ba622fc46088cb1d2a20dc440886f04ea02bc43e8a7b054604f41828ab0821702f401a803104c2000c5518b2b169a2c3457d83230c1a232c4408f6905462a1c2888aba82032bd44db8b0081fb2d3c76c8a8681e32a743fc8aa881932aac37e8a96802f255400b8a7a816b21bc53e8b131db22102057caa710ba2a5a050c7b3074630c41bf80dd01420d4402a40a181ba029c47480a10055017e551851b153500d6001810b006a049407885a9017a02bc02f8371053a204a057c37b2282082a01ac0fd0b5e042c05780b500be03242e48003103e0e44434857f006a0a743b78ad30bae21140b882b106623ea2064c5c9000602bc40f80fd0b5e042c05a805f10d215fc01a8b4f1aaa046c06440b5815e03f401a818d018e042c07e85c9000602bc40f8125006a34040988135159204040a283a317d20a8c4938aad066a02d209ac30312f904c62c185af0a56437435f82051431049656c829d162504862408b3c8237172421087ea821b355428d83af1645020e1cc80828217000c01a810b015e1f7408680bd1702046c065410d8e1211340d2838307360ac419882f11dd21874086411b817a039c08c860d117e3a3c14e824715a5046605e885b1655043612a833105621c241c1865317f9042e01a87dd015e03f42e48003103e042c0a2829d02032b440808ace82172c54081cb0b161204062bf862881fb000c06540e7911a2c32021c629161100d60018035017a010c0a080f10b52039c4608905015e017c14e8ad90ff22b32078c0bd15462cac5698849169d039e2d488948087000c02185c903b61fb40ef80e7065e03b60768aad05462b22076c29d01d70a6455940e78f620e0c0d286a304ce0ac43b18f070e22049c18b4043800600d42e481df03b6010c69f80e6808702f416e804281cf3d6c51b81630e2a049c07386a70c3a436c14540438086032c2fa80c88197083454c40c98e4a031e1c8839515e100d601880350bb602be2e4800303b5029e1338103086a032c05340a1820e41aa040c5a90c0d00fe095828e806b0284018800311560e8c01f82b10102133c17f86db065e367c40a90691e0e159401a40818b921fbc01f803111560e8c2e480a10ec2000c1c1808109ee076c27981a5185a036c29686a304260b9c1338857127a041c2028db5062500fe01888ab0142000c2e4819b015e00fc3f740b58412094412786130256151a01fc3a3070602040ed81a5185a036c4a98927171e099c14387110c3e079c01f40af800600c445585c90fde1d842d0808103b60cec06d81a507060e8c1468f8706d21c0c133892712ba1c42050c5c9115607c43f740958d1e311a041c395160502062f785f1099101c61538a98808f24b414f81c4806b0e8c15883171b8e0bfc36d826712861b5a018c1470007011c01880030a62069c130870f0742172401a810b021a01c416a81e10bc224f2038c10d021607842f090f2807f020403840378b0a16045404031806e011c01881cf008616a404184fb007e0cd43ee81410ba6230441b8241011b0a8c14c8ac8807f00dc0d383a1008e000c3878031039e04240418129020202340a080430b5213ec2e988c1112e241420a803f04ca3f0a046c7b10706052c1b44083806e00c400181cf008616a408483a102ca3d6c073861b0d4d01367cf88c0806f011c04a878b0006013404a85c9006e33c438283bb124d01362e487eb006f011c04a833506620c6c0018031009a073c21c810902221c3c1d081a70f620e0c7ad87dd0f4602343d0818920d60ef41bc836909fa436c0a680a100e204dc041813101fa00dc2478ab5044a172c4708a7f05c62c1201bc64f156a2aec28d8dad1caa396c08c8d870136182401b40a19956116418940998b5a032204ac047000600c402681090e1e0e842e483bd01320254094810116c6028408483bd015e00ac0ae834f096502be1498bd30e2e249c3e98fca81430a2c3358c08812b02543f5409982120ac43b58f23036a00aa04ac3a10e1e04241de81a70f620e0c7ad87dd0a0a023483584bb06d2099c015808117a600f4781404d877a0ad2018c04d012a02f4174814108a216a42e988c1120a026401884148133025402680bd08a216a426140958006436461680950f961a4a04ac0470b92000c02690d9012a0cd40b183810e1e028408084d2812b30b438783531c2e1a4c08087ea811b0acc0ae40858d2641aa03ac6930515013600180470fba3d6c38790d9146e058c02680951aa63c0c03a833505f2209413484d080eb17fc442404d82c60492021c0bd11fd00c60a085d31182225c14180b504ca1fc2001c0030a62000c08483a100620a2a01fcacd166222ec540403184d20d3c1ae8003021201d402383a10b9200c419a804302b2302417982090d4e013401f81cf01e204a2026c35d034e44cc226855f02960732021c709026a1faa018c26704d201d421b8365069e0d740018109017a011c0d385c90086013419880310b8e073c09482290be61f742d390408063) (ReplayFast.packedGroup 6 0x1f43dc864680fb073c03e80d503ee0abc59e8e8911962204589820b80fe081e580808707a107de03e80d5162601f406a8b59055e4134465888100fe0a74580855315b103563ee803709ba03540f3c40705b9035601b81f714fa2c442c281251616079c57880d50231079e0848129014e079a0fbc037031e109446088cb106e22047e0807f021204a405383a5053a3ddc5638ad103cf0ef4494418f853a29dc0b7c0dd0d420e1c765407d839e22ac03e8b1316ba0abc08bc32b167901f601b807d162a2a3c08b81418a361de43e14117806e109446088cb106e22047e0807f16922c0c7ec8adb052e179c561407d806e137408b851b00fa356c08cc3af160901f608d810900fa16141958af70f361efa08bc11714fa109445f8e8f021206cc3cd85e701d62b2208bc11b07260dac3d5810900fa06842c284250fd23e0c460889b0d5e20dc20b8caf04b60b041a4407d94f60a743cd8a76806f01f42d78037000604645838adf07d22c4c3ee8003006e04645838adf00fa16bc1f48b130372081c30688bf1d2a21bc2468ac9022e29f40228691073e231447188c1114a225c2448581017a2c4414c8ab31612110405484f9029a1814585816105960a3c1ae86af0fa60c643678db51f450466001807d0b5e04640a0815d95c60ee457641418232050403e8391006e16bc1b581f702de00d40c7815d15ea021c3fe415d80fa16bc1b5811903ee00d40ae83e91601057608c807d0b5e0dac0a0839103ee05bc0c78037010e079c2e988cb110226ac19283e91581046603e8391000616bc05e811915c62b9c2c084890c1a0a7435f88bf158a03cc74a879b10fa2b7208cc07d006e16bc05e836b02322cac01a8af5091a082a08cc1e70b0201f401b800306d60e442d786bf0ba603cc45f88cb1d2a22042eb89ab02e20c6c83687dd0e8900de03e85af017a000c01b8b3316a22c54577858107220dac01a8b0309120a7435f856715b500de03e8037160e16040214037800601f42d780bd006e05041148ae3165604641b5849d165e057443c88bf13561744192851b06cd087e0b2867a82bb057410f831b00f100de03e82290232082c4158037061108a603e80030b0208a43148ae4845301f42d780bd06d608a4306829d117e25645698c4915f508ce65b815d00f20a744bc422980fa0dac0f38cb70b020e643d585af0346174c1a688bf1d2a05742eb807909ce0c6c6c0821f085e2bda0fbc0bd045207da03ec003017a01f41198a9d15462a6454a85a907d2183455488cb110201fc54b882b041908ce0e7807c845f2c2c112c163162501f62e481db00060e84084807d15be0a7405fcf77158901f608483a100fa2c1c1038a7d0b520fa408b8b13159241ac0bb407d817a14c447b853100fa082c2e387b30ee606842d4836b0212069c01b83e90c1a045c45f88c111962b6441b888103623f0403f8ad1158e16743ee8ad722560d1c16580bf04ce09a421784371d56157203ec5310ee6042420885a9017a183445f88c11d1e20dc3058adb044a091c1a2807c84530fa45a7422595a62b6c24e8ad684432cfc3f28b3c818312042478bc08137230441b8e85117e3a542eb890507220dbc2d78585043a31fc04d84bf0181026e2c2809a843b0dd446088df119503f607e887a8427002423280f901ee157431984e70da612b20b2c3710b0616bc0b2833f03b9039e2c880e6840f02f45864203870a080a102c2e9000107de05e8b2a83e317cc20741ed8be60c820f3c4fb000107164a4800082ef069c0bb4141828200020a4c149057906d60688262831b08bc0b541898b0a0d02009cdbd002504f60c48a6e80af015c20140d58a4a123c2d480d5027905561ba8154831342345e541798afe16a447a860482ab15fc0aa804c82e705cc1398d7e82e7091470a404d8b5e01342e840798b5a01e20b7c5a90a3a1e3a05dc4810dea14842bf83730b5e230c40188c110ca22fc74a889b072a0c7c11980bb038241443be817902e603dc391872b1e8207dc357825d0d0e10c433a41658b0620e20b1c423081901e61c9807881932ef40648bac8277122c09d40b9858e230202cc6510b0a16bc2e888c1106e08840a7911d015a02e44618803118a238c1ca8233063e1afc02c83010efe19142f486f30dd21cac23b85eb0d0e1b3a0afc48f09022ed20aece951d1e11fc7b14035863a00d2049c0930a1d05661cf831882971e0c3858a3c81b328fc06c8a58827704ec2e9413d863e1cb42604137a11206ba09acddb1cba13847244131a0a61812092cfc1106e2304290827b04ed042e37a810a8237135c41d807e82170c7c84f41018a362c32078c903121a3a5440380f081fb20dc06040f1837e030674a87a9034607040f480c0816b147405a40e786fa20dc4828c93035d026e1c8837d0f5216bc0d185d120fe41f44608059106e08ac0d8809b05dd03661818a5481930c0c5dc40b5872a05f40b7854f20f900d60be84c4802f16bc2514003806a00c400185c9002e076c1cd8261034a10a2057cb4d06b22d4200bc017006a00c41bf8003015e028405e814109f610642e988bf11823a5405a843d056e1ae42ff40b5920a050405e80fd016a03c42eb887d02020eda057c5c90fd6005e01a82bf0062098401480030b9202bc3b287dd002e069406c86770bda3b0427c894905b20e34073883f0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3641234007806a02042c187b9016e00dc2d180db000e007415f87b30746029c06a832d048e16bc1c885c30e822fa443486bb0e72240c4868e95113606fc46888d30ba605c4079851508e6420c2878139014a022427f403581021ee405b8037000e0dac2d480c901b20ebc1968391006a0a742d480b7000e00745638acb010e146c556832510b103661d185a308c209840b0828a819302040b185a9016e00dc2d18007057e1ecc064839f10d203561c280d508c1020605b8037000e0dac00e80d90fba073c00f8aa9169e020401a820681b302dc0e7800701b2001c00e87dd155204840ba90cf01e60e8c7bb40d981b2048a064c36b154200d457c40b7816e024400340b7800e0a9c05b80c9110616a40a383e9010a288a064c147110616a405b816301920afc08540c987d22ca205bc0b7054e001a05bc01d0fba28ba003c007039e02da00fc7410b8606943d984af1d2214cc2848433086a0b6c00f89070c8643a429640b781b202dc0648b12816f001c01b80db070a1fec0988377016d03663ee801c81932c241818ac8816f2c242408ed703b9001e0d2801d0f66051c2e380b70e82233405e80071d221a04299843520e217343ad4007803a1f7405b800701b243ec06481310e7224343fb8b08816f02dc22885a9028e00743ee8075025e0214098815991522b22098c01d0fba2c4a042c3a517ba0adc2f0815b010904be00e87dd08a216a403a8a5901b229541bb84810876077205bc451003a051c3ee85a9057e01d405b810b874a1ecc1c28bdd01ab09840d4818c816f08940644075960e0fa4589401d803a04bc03a8b1104aa1dda05ac837103501d600e805796220a9c516401d825e007402b8075016a00dc0e780d5016e21fc44d876902b22a1c20c87a4816f073c06a803700fe0a7405b862502de2b1a05bcafb091a2b4a05ac05700ea00dc00e812f039e171c0d387b301aa003c5864075a1b204bc03a8091016e220c2d482051c5222fc46588b1110201fc1538a2514460ea450e4075943e02b40978157003a0afc03a888f0652080c5594075825e00745838581143e12544418e291186200c46088970a3a015c584807501522594480407584c217841d284f902b601d202bc01d025e015c01b81cf016a05bc14e8a77024a2b4205acb0b024a29f202bd0d9025e02d405b80568177220c04840b782ae024205ac057143e431c58580b5110602b205ac49502f205345ee80ad853e2b2202bc01d057e172405e820505ba151402b8327094238bc19e83390406024202bc01d017a11440e282411186200c16e8a1f160e2c2c37a810b0eea2bc4559820315921a4405b401d8b92076c05a8057028e02b41068037017600742408130803b04bc1c480370176141400e887f11360c9c2d7836b098a05c42ea851511ee170c7fb874b036d02ee2d7801d10fe226c46b8868815b04bc1c480ad028d02d602b8147025e0954106814700ae02d4097851d0b520c9c01b839110aa063a05ac14700ae04bc01b83890a5a02d405d820d003a21fc44d8e2902b3120401b8131891e12aa05dc5a9029a04c443440b5871202b601b80db0d55015e0978147006e044454c895b04aa2b241b980b5161a02ec53e8585024a2c2c58484811d1223044628837112632bc0d8814d02a6053c05683af0a4e2c1428a86510532015a05dc5c3006e04bc15f87b3034a0e24584848101763a442828433036e0c442fc8701089a0ebc44484450c6e2c1419c874507ad02ee01b812f071214b45848481029a036c2e185af12b617248638b0b0baa15fc37a80bb117e23041698af11162229455987550afa0fdc357855b094e11bc23480f30796187c2a58508816b051c09785c903b62a6405a8af109ba09542d78037071214b40a6813116162c240ac84811c5105661c4852d02b6141417e814d057e01141cf8ac9153222fc4608e9510ca029c2798161005605640b88db5037e0d0c0ce831b06520ab4559419d86e60b3416881f50dca2acc444819d04a5056676882b902b104c62bf813111ad09560b7803684a311840b0879a8497000c5628aed06062b92123cad3169e0c0c59b413d827a2ec2122cad9211a2cf2120c5a9209a221c2e9423f901a413a11cca8d16b204945a34229855e284c5468a8b0c462a0a018c031143502de05e8b09160e356c05b85810fe218d42e74221906e20020fbc81114e102fe2ad846880fb073c03e800315ca01f40018a7903ee2bb408483a1060602fa0fbc07d00062b7c03e800315ca1614744832b11962bbc44087dd15d61fd456e848d02670a74562407d839e00441d2807d0266042458483031eee2b22099c011074a01f4084816302662cd41818f7715a104ce2d4807d0022058c47780370296042409480a703ee2cec1108af7075e0e3c58c821d02650886043820f85462ae20fbc07d06ee160c2d4803709023a240ee88c5043a224c1c786c9075e0ef449481f715e5052e0848129006e029c1d283770b062a0c5428a8b09020c0c744814b03ba29dc465868301ba3be4440828100fe29ec3a189291112083c49341f78a361002008c1cf03ee088403e83770b060afc2d48037162a2c2435a8481060607740088ac90d062bc406e85e70fa9088603e85830f7216a411483a1021208e459f82210d8e062211cc58306060cac7bb8ada84532a3c1958a8283ef) (ReplayFast.packedGroup 6 0x161402685ad0ba2230441b8caf029a3f044658881117e3a3c00b80b500f21e6426b807f16222c2c37d8b0c80f300dc0b786e680b302d400b804d017216b403c839700622a3402c8a7c80f316b40188b6d16d60e4c02cc1bb10b1013600b80a706ea16140038b03167e16ac58a88f3133d002600b80b502220024026811f022201342d7803114f60abc54685d106ee256453e404d8b5e068c2c2837502aa01342e88153029e22fc4608131044100262d78017016a00dc0188007001203242c281550ba223045ae8b49120a046c2cd809b058e2d42004c5af006e0444003816f014e16141ba8155009a17440a68153029e22fc4608b0312fe020c56d8b491d2a20dc85a907d10fa20040048b510df60ebc4708b5b00b22c9200bc0b5002e16b403c85850ba204cc08885ad034216141ba88bf118220dc4008fc1195e054c0a78131000e04ec0088735161a16cc5a7413b953216cc5544133816a044400b85ad00f206842c283750ba222fc460883710023f046578153029e04c401b816f000e032c008873511fd04c67478e950f560e645218f6320e615e40f48212825f1cd40ed4079823e005c01882af00f1047e05a80b9806229f4049c031031e00da00bc0b5014e02ec04980370b3616140038b5d02362d441d78735167e2c9400b88fb0ba202e45ad411b800e109403e8aab023e2c52049c0a7012602d205dc0bb0169045e14e8b148127024c0038b4916a2055439a8aaa82132c4c580831d0fd1036e0188a8c80f301e453e40c18062284a03cc39306d60d7c03c8f830e460c6c357896c8127001c04940b580624362053c0310191024e05a8b48808b0424018c031054e029c06080310b5a036c02280310222220c05385ad000e125404985830ba622fc74781b2812703045894045812600c405385ad0182011406d40eb85ae2aa206dc159162501160018adf008a2f7407280310222220c1cd80c1014e16b42e481311626077c2f0815b06ee125434981dd1e8e1a0c494856b2129011601882a70089030601882a7018103561958ae4818300c40228157015902ce54c8cb715e101160188111040a00c408880bd08a2029c2d68b0716121604022841c814f001c58a8093854e00c2022c8bf11823a3c458826c806300c402280a70126160c0e78aa8812700c405380b301260cac09740b3839e2a7a053c0b3025e024c1c980450b5a00c40018037014e15442c18aed06d60ebc0608b3d105a0a7435a80f315b231543cd88a2814f024c02280a7025d02ce0978093008a05d4053c165022d024e022812f00622c4c2c181cf0087010c54c4045806200dc0b781cf01260834049829d01aa00c401b812901d6036c27c80a7120e024c001816f008a04bc2d68ac501662b3c1b58103863a274a075c093006200dc0b780d50afe21a206ac12f012600c401b816f016f0cac3df4093806200dc0e78389025202dc09785ad15322c341cc810316123d3c299862909023dcc35a86950aa224646268577100a05c404940b7825e00c401b85a3000601f407580d5152a2a64554811b016e2a5c14e8251152503560758031025e00dc2d18003000e035409d821f04a2067c1d781450a3604cc2c18122828b0594591413b81d604bc5898583008503560758031025e00dc2d18003000e05d4098821f073603540cf813b10d103564b7800d01a904c6001822f15bd03ae018807d006e05bc0658031006e036c097816f026204a40018045196e029c27c890701d6051401b816f053a02ce5638697054602ca075cac915e21a5c07541458006010c0a3829d028a04ce0998454828f00dc28d83af083d04c60978031006e05bc098857f10d22c2a098c003026221a409d829d028b0dac562413b881a04ce11988be826301f4081412f8062001c58a812f16ba051400381cf155616bc0018aef162a0dac01b826111921a0c47081dc825f00c405dc007162a00dc0b781448063287c0038a31006228bc2c189608063287c05d80071462287c018811b143a024450f80071462055c51182050b024424357904e8253001c455410382062a62090ca8d1f822d1a085c883112102d605a8fc0821304240038037017a2a3c5998a31013204ea084c0070b0a16045b840d99b2e3f02064c007151d02de55081631529026e0038b5d15de41d45ad4085906e0dd4657822b0c8900d651880078006001a00ec37f0402183c1ef880e800f02dc003824b006a0e8c150803504d6044400380b7010a1ccc00e8aed152a29e4572809b1d11021600380b7010a00dc00f824a810b02dc003824b016e00741d180070f6617244418261070a16a40ae8bdd0352077c042818c816f007401a803702de001c0994035803a001c1538a1a803f0e8c3d985a301b2035200ecadf000f007c00e80b7006a160c064803700fa029c0848129000e40ac0858e891182087441b890505460e3c090859b0e362aec0438afa82432d040c98af882172cdc11a8b34800f032401a8583016e007c003801d0eca2a0c2d58e890846052a01ac0c9016e00743ee80348193001c86c40b7800e17240f0800714fa007c2e3801d006e01f45868741119a1f74589902b16161a0429983af095e064446e40898e6205fc3f940818b0600dc74484ab166900d6003801d055e2cf45d4820a803f37a4003c0b7039e02043dc80b7006e007401a8007003e)) (q (ReplayFast.packedGroup 6 0x11c42ac846c8007030400180870131000e026800300f204a40a58111018202d406d87a901b20e9c43c81e901aa018408f80a680072fa435c80030182024c00f843c81330a8c04c4081832a041c258404d8102013419887e1035e0594701814b01b205bc04e837106360e9c43d8905018a42cc14e8683019228d400040c58b1203120b2c7e102ca02020d7c7e1018102063f0811a809b1f8408d87e10b8601345f486b90ef634044938741035e1e9c04082090ee106be330808083533fdc2578512833f1cec0e4412f825e37742748e70833b394c7268dd50a1e138c22841918c7a177a0c7cdd31c96138c727418d86c6183c30141898bca04b20c2cbc7067105fe0f7874f1eae420c21a895e82f3127c621845b0a1a10cc29c4175875e0002014c261005200020b7c003023505560aa85970235020600187eb00fa02020b2c14b03b5058e3c4828a82c30f3404d4007800e28a209bc1371af609c46c2413784de09cc6ff40b5816a0c7405e412d885604dc04d41258b3616441be8837120a09340d888630ae21bba04dc09b1609047e14e887910f63a5401b409b853a0a9c092809b023e0754510411f81361f7c53f816102c621ec591859102ca29045198261054628e408f8a45025a3b0208fc09b0a7e047a0b2c161153629fc1b789ab083e026c03e8ea9023d058e53f8b2302c2058c0d08a9b02de0e440b2416f883e01f4570416783420596164804282c7241463f86e510c61a0c4978a411466297401b8e9510f20a8c4d8880914720c6c22e8a44806f16e41c8803711a10586153809b03a62882092c1251649056e1de891e824b139400081251536056c0d0836f0f560e4c58c8f7b122a08ac35a829d02223a4c62680f901ee0bbc591816f1595056e0ad809a82bf21dc7ee88d8810b02140b3415d82921aca0adc1d514fd0516231886082130e8c47e40bb83a6052a009c109002502860368f1a80fb0284000407980fa02ec1b7807880fb0dac1ba807c8283000c03a413d8746249c3834137826e050409e81451abd0566145858f051d05562cb800282a714bc05190bd1d05053e1c290aa8297052c1d082a10191052e14e80c0828f19f422d414582820fbc6b64141826e04f41fc83ed1ac104f61fe83fb07e104ee1888e00826f0fcc87283ff07ea3912099c9511c5904c65898adf0df22c2a097c4df09c23782086c6f106e226c4262810d10f5020604082a3018104a6001809c824b074c04d411f8fc22c8208eccd50c21046e0048074823317bc75e410d8a9a3db2049c29d01910206040829d0125042e1048934821316441f541018906141c36386cd1cf103f67e69134803f028400f40038006072a06dc00316c103660018b7681ab000c55240c980062b52062c003168503060018b0e817b000c57440bb80062eca05cc00312e102de0018b4a816b000c57e40b380062d5a053c003151102760018b548137000c58f409980062af2049c003171902060018b9880fb000c5b7407980062d9a03ac003145501860018b3880bf0e642dd821b122a21042bc81bf0e46061202cc50b0f3a1432026c75118e5011e3da87b70c0500060018000808b0d2c6fb40438b220dc43d48f691b2621b4030887910f61a1434688371a0a054c1618871013a031439f8816806f1b440df403581b23dea018ced51ef5005e1c8859106de3da426280fd10f100467df828e8013000c6a740078e5e07da001c00300120044003858501aa2b7a008c009006229e2003c00715dd002601a80432056161400b80370022002428a80450b360ebc02384af049a2304040804d0b5a123c2e9404d800e3a2459f4047800e0264023804d091e0624080404d808e2c7403e805f028a2c12023c0072245011601a804320562cd40038b490b0a0cac5854043806a00442c28007023900d600880db000e00c4547858315060cac53e40178022002400b80350b5a010c0228585008e013402c845100ea166c1d782c7118222bc2b185d280eb0164441902b15a2423459a40598a3601641d782a71609016626e85c9054e20ba026c0450012004400b80350086011c81585ad009a11442c28a270b360ebc1638a2108f62892026c4dd22020ebc5134047945e011c4418244808f13740864045818200c41538a7c808700d400880430b5a0a9c03a4043802200d402180450b5a0fa45114045966225ec51740438b5a00c454683e9150100d60048007008a029c01a810b000e050200bc011001214540268585002e16b4021805900f2220c22880470b3612bc09e83af049a43bc46085d3115e12445df407989ba079a02cc04d002e010c092851d0a4a220c02c8079075e1bc48778c29159501e61228a2e80b300c411c8a2715a222746144043817a010c228404d806208a2021c78d0a3a25ec5974017800e23b46a583af0089004605d80b5006e05bc0088017016a024c008c0b5006e004405d85ad006229f42c283750252010c0268b0d0df60ebc0a6815f026d01362c28031055206bc41a8e8f15e23ebc584404380fa02ca008c011023e02ec05a803702de005e2c280b6802302d408f80bb001200442c28017006e002428d8118802f2c3439a8042802300c42e4812f105d002605a80170012013402c80790b5a16142e888c1106e3f044828037000e042409d88b9059200443f48b0b161a1d74588407980b2) (q (ReplayFast.packedGroup 6 0x2435a8a9f16120a74567802900262cf2061cad315a229dc56b81eb1589024e1d1815e80e3066482282bb07160bac170824e80c3106c004405583aa002201ec3350fcd005600a80610fce0024000803d070a06943d985bf00aa22dc0a480fe80c3002400a803d03aa074400180710126018408285bb06e20a9c51281031435024e50e8ea115ed01ae2f1800880931b3404f403d802a03dc1308385007a037c85b403d8012043c02481a504c20e6c1c2873703aa024c7d080c300021e6c0a0806b007a0ebc52f40c3801201240ea80931f42043c0d2826107360e1439b81d1037e085426580c301f23eb403582950c76050483081ba837f002429e838504c2069426c839b061a3ba41b4862d076a00ba049c049021e0694130839b070a1cdc18a830f0e8e0d840498141000106ee00483850b32069414285dd1fa9050600480e507be1794361410f8012012419981d5070a0744830814080930694130839b070a1cdc0248001209e19c449387e680930024130839b070a07540e8833d0376006c00c80df00920a14000869f021e0a5440687e6837700041c280e50281062600485e3016905061308f0f1d9502d60c4800880d301a403386e2801300240a080b4831b25a415d818c836f05c47fb41b180321e4205ac0b50fd5068e3e48002811316c41e784ed011213aa0c0c06d1e1505ee3f0877682db185477040eb81d605b467e814b17d905b60b1812917e903ae0758bf0805b116c24f9083086600b41e94167871e27120afc61508d5005e2dc801682af09844a2828a810f021c00041359b321c7a097c1611c9504863d985c70af5046e2ca830a81f7115c34e40b985ea20643d6406380c60f62010c5ef017200841f240eb99ee04bc68740d583aa2a0a060c1d514ed02f66fc8e010fb502e62f883bb086d029e1b7836d14ed015e4898f68802b055c000400f80020ebc05c80010b8e1ecc0d38015001e114200ac0b9023a1f2400180b5017a058402b84dd002a055408685e5014d02f60c08b088173074c05a40b780823a0205ac7c900061fba00ac0151bf228f2053ce430a923912038c0711429027645b81d6803b09841bf8b8f0039024e130839b099a05b2030c0eb145d000e08b87e10005007e00f8b0d15e22a6433f8b0a803f0834063829d15a603ec56340038006024c0604003822e046c0ef80010fba027400180b701aa02e4088801f00fa029c05e80c100c2047c7b4839110120c6c05a884102bd046e08b87e10176046a08bcb150f2a02ce08b8aab03a602ca08bc0b3022e2b6c3e0802916ba04443f3826102660484165413384c228c40ea8b15151e2cfc0008a3101ba25fc08f82a313622b0c76088f282431f8c5ae80f304d60b7c577812102660e4451881d5167e2a3c2dc816710822342099c2a7024303043f08b14810f0ccc3cd80871066038c414865b07bd04760b2818f144903f61b887bd1212243c4338881059e0d0c1d340ad812202b450f40f98b7a14dc89240f797ba000204fc135060e138c26f8dd0810b03940eb40839b0e35140a58d8880ff16f4748405f80320f1a021c679008638ac2748e3c808713840994013808641540094045854629d2021c1d50086011453e40438086011682a804480a31e7c48a40438b220df400080dd15be2c2475c86830815004e2dd87c9010606e4000849b03aa0afc028895514f6004c8158aff15f22bdc29e812500be047448a88410336070407c804280a30ddc15f85bb03461ea413580510b22047403f8c39063a239c43c886318aa214c37686f71d2a07a40fd86730c5e027c0e0405183aa29f40ea807f10f23a3c8128a82808b000406e81d500a2011453c82611d820aac4728879136101161b88c3910c61a0c0228c9680a3075453d8add06fe2bdc76c89152049010e0ea80430026014453d4043a0e615e41c9800109360754021808510f601fc8128af6810b18bc0d187a9120a1ce407e8b35150a03dc35b8591010a31fa07ec723000204944458354808700a40ea804316b214f409088351d1e1f8459e8f7b16b9010e00081d5008605ec2a080fd0d0606c4542858908ea1be448188e714f61f8405d8a8f189229ca0d8d02b10c6240c487888100fe2be405d87e1154231245a4417b951640ac5a2404383aa09ac088853d0a5e2a2c5a681d3154e05ec57f83910342059c02188410636057a08ec11d162206c4439411d8bc6000406e80291626075453e86f1180a05348158b0b075e00bc76289091006240c74a876512b60d440e98a990776004c58a85bf023a2c3474c8e9103f21b8483882db07c9047600080dd075e04342df849b03a61d944378155073e06743c0811d06363c9c0c78b088363075453e8029162606e4000849b20562c2c29e81250fc224544208b1520e6290c02f86af01e62c3477c839b10dd067606e85bf09361f4c3a687530e3a24fc1ef83b10d8603f2057c3ab015d06560ca819c835f043472a4195832a117c73b404f8b26013a0cac4e109be379204dc6550135063e23e809a82df148c04d41658926026a0b1c3fb0135055628f809a82a70fd404d414b87fe026a097c3fd013504a61fc809a821b194404d40f1825e063a06dcefd02c503661918f4481930c9c08640c58b7a054a04cc5fd03e1021e2fe81ec80f3055449d40758b2203c2001c7e10182000c1538074809b) (ReplayFast.packedGroup 6 0x74c00b8b3b15ae2c445538975005203741518b59157e047c03e906f136200de18d823f0e89005e004800b0002126c0e980310026003401b8a93159e2b243ef85e315b239540b78016806f002400580010936074c67e80130b7e00342ca80290bc639540b78155006e2c4c5858b0d0cda01f41d18adf0de2398c11b876d0fb500de006815502de004c0148031054600dc54f8b3d072201f423c8ae4806f01f4004800101ba00a42ca803715522a545508aa30b220c9c378866d01fa111c0f99134806f00241b785bf000216e400b8aed168e2d3c560832720de13140fc81b6802f0e442dc836f0b2211e400b8075199d00c600480130f92000c000800d0016126c2ca8031031e00dc02a8a7d14ee2a2c01480dd06a2043454682a303a6178c53a8a731caa01f4837816f02aa29e45428a87019219b40fc894e806f00f400440138012004c05d80b3007200dc01ec1d5131500e600481d5008900de0048013018100c606a80088027002405d80b3007200c454f8b0900261efa018c00900720df405981a101761eac006800b0002126c088818f00621a3c01e83931ef61b2448a891b0456211c2f180371caa04940738aa0807b002454c8013159100c635a837d0b221c644318031153100e605d8039019600a455440398012000424d800b001a02cc01c81ad007a2c2458983e71d2605c4079803f07360564258403f80122c2435a818f15e21f8c588810d0e5239847738e64807b029c09187bf001216ec35a83e71d260a7462a817101e60c6c8368ac701b21f8c56b4039816616ec000802901ba098459e8b130d6a3a4c1b78c5501e60a8c560879b1d822c0418e8aec801b00240ea81d3001a00e4014803d007e02cc022836f00e6325c0098231073608b2022c009005229cc0098a8c807f00240ea81d3007200f40068045001207540e98039007a0034039820f00121f840ea81d3007200a401e800d0b7201f41308e9d03b20a2c0798056807b0024014800114fa2a645898013075e045c585902b00fa2b7a01cc0ed001b002403581d50016000424d808b04a6095c096800d07660ebc1d885dd007a1f843ef8039042e0cbc172803f0c3e02a422c80950202190c3e986b9053a2b645688ad7158e1cf40858ad2807f0024000800b00d6022c12b8253001a126c1d983b10bba00f401c87df025a00fc05087890232040201fc0090116002c1298257000201ac24d83b3076200342ee803d0072085c1728f49013204f201cc0090b2a126c3f0812d01ba0d440c28139073e067403687db0142190c0bf8038807b0024045800b04ae0c6c000849b04a6074c0ea80b3007e00f431880dd010100fe00480b30002002c04583b10766095c12981d3005222cc0658217007e0b94079844f10ad020609c80f3007e2a7c54c8a730d6a0dbc3b3407982120022038c29d162100e6004849b0b2a089c301867d01f6116a008c0110d8e1b3473781631add004604180111c4a398489d8d6480231b1472c814b1ad1002e004800109361654005863b0072037400886bd1e06051a008c0090072004400080dd07620d4400586210b7e1f841d18be1124e338430f87d300e20ecc00485bf12d212e407f407181ba187c1d8802901c60ebc356818c807300240058011000200e4143828900f216fc3f087df0d721f4c0ea812b07620ecc670807112d101e60048039001618ec000849b0b2a1af4781867d024e116a01cc009001618ec357801100d6000405d849b011a199430a861f0812116403c80b30d7a032c76f8269189a41cc1658171123615a42878847015e00e4040886f16190206287829d0d96027c569407980120004008808d0c3e02ec00581d50cca1854054840908920ebc2ee86210fbe1f4c493809500f208440b880a501020bfc04940798012035c2ca807901a5029604a80a5001205ec14e8720812b29f45898095159102965b2820d018e13142a685b91b262a0a046c01108120232049c29d01850236004800b0c761abc008806b0176000424d859503aa0ec47b5819100061f843f186bd01963c0c33e8c4d08b605c4054850f11fe027c04686cb14ea311c560400b80160a3a03cc5651f49002e00880bb000203cc1d8800b003e06447a080b3007e2a64039c2a31521007e2ee8008801700242ee809300221994000800b084e09a43f3880b1e5a3d02005c0090002024c00883b10cba011c1d98969075e041c00580f303aa02ec30184b901fe01cc08b87df1e8224fc391819b1b2a05340b5807d003e032c06388ff11b2210441b83bf053a29dc56c80e715a101ce004809300221974332800100e60ebc035812701e6075405d87c90fce00a403c80cb0c62030c3d78e9302e604dc26f8b3681270024008800100e601ac1d8865d008e19941d9896901e602ec2ca85bd096e029428484330e460c4405987e70f5e00a406540738812004201fc0df1c35004600480110c762eac357803f0f9201ac05d80010936165476e8edf0d7a3c0c225867d08b6035c06e812721fa032c16583990b761f3c48d884700e623fc13f86d510dd01ce00485bd0f0e06a2008c011007e02ec06f403f8012045c00185bf0125004600485dd00d602ec000849b0222004401f818f153e2c2414e8acf005203742cf904f167a01cc0098f41026500fe72c803f1c8d004631f8010807f054c01f8d6881bf)))) (q (q (ReplayFast.packedGroup 6 0xda002c00b019e02e4011801b000e00fc01d80050afa006c01a403b800a001c01187d902ad008e00281a30036001c002802302da065c51e800b21fa012c03881d6804701ac05a800b0076006c0038013124a016c02080e517ba0e1409a8097011e008a020c005000e0104028403b800a006c003806b001a002c01d812d1f9a249414080b7010900ee00f866f02be09241a58357220e09f200dc01f000e001400d80650cde057c1a583570076092413e8459082500ee00f8005000e006c032804d032e28f401e806b0352409c0058a2900d600ec0cd8042803700140d1801f00d60014003804d003601dc05a83a3017901de0058a2900d6405400683bd1ec2027c078818f021a299a00dc01f001601d47fb82db07ca176400d8a3d014101960d18004809b0034003800500d6068c0b687d70fa61c741de83bb02760132028c00b1d02075a026c00b025a213c77c4007875e001a01ac0350009001e00f8005000e1c741d8893f006b00e40264007800a1ecc01c81a3000e1f4c3ec80350762249a01ac2bb18621ab2003c0050762019401a800700a228f405d400780ca001c2238005002601dc05d4035801600140328007088e004c01a807703ad00d600583b1000a249c130806b0fb21f4c01c81a30aea1b6425a8be11452033406d8035119e0652032c0070d320ec40028039034a2f747948be1003e001449f804d819e00140d1800b009901460fc86dc800f007c00583b1000a068c01c80cf000e1c7449f804d944e28bc51681671439001e1d980350d26001a01ac0050fb23dda003c00b0139001608b80350062002c0028a25019e001c00586b506e21d9c18d829d1ef60e4c50c8a1300a240a450d4007801628ba002c005075e00d406a80cf053a3dec48c8805122e22b42db86b50f62069c002804d01e600940058035000a28640da83bd00ca002c0b8891f125228a400380be809b002c0c78393009a031c228842d00fd00d605d80050016033c01a886b017100d600a8090800b002c08b8005015a033c00a800b144e289450980351435001600580cf0122028c0728eed0009028e00580a303ad024604880ce8147002c08b80b3019e2894005803114260dbc5168f7b0d6a16dc14e80d9122a315450c8a1d120a0c9c13080c90146286a059c0250016033c0188a13144e28bc815829d143628640598335144a01460288f7a809b05847bd86b51232201402640d580162892069c01f021a057c0aa80bd025d033e0058a1e80af007c3d98057021a057c05e8161031e336c2218e448193002c5098a271ae628ba063c18f105902fe0c78161017e13c2048c00b012102e614e8a1881471ec40f14065803e119a029c06500ce014a034c57300d100260098008806712bc019408f840202e200ec3a3003901f60228f4880ef069c0904071802e053a034c57502b9011e00f806b0ae603a4023404995f22c2c13c8a84806f0ebc48383e50dc2140a019c037012a056a00cc00b00e2004437180010dbe12dc035819f07ba0f6c1d983b10032028c05640198016033c21f81d68023002c3d0801100d60034096801908a2010404780670f16012200cc00b0f420044035800d025a0104034808e80230034005806b0f42031c03e801908a207fc6fc82431c0200cc22c811d00ee0042019c06b0016047472b82ed0066138c0a58dd8803301ac3d08019018f405403ec00b10ea00343d080c1066a031c3c58797005e01f47e68252818f01ac00c40c5801621d203ec01300e201ac257807d05b6025442f82c48187002c0fe40c18152002c2c340bb8016075a059c00b0152285a045c0130616116c4af81790eae420a010c021011502be3568dba80c737ac82d806281530a9400580a8807b00f48714049809203c2054c2a3143d029e00f80fe814b01c47a483dd008e24ca051c0130c060f7c89e40a197ba075a04dc047076200ba04cc63f175501be037812c80ab0154228404f80da013a00cc019025901de04184c71f0200b427181131a99017e0aa913080b301c402c4053806e073201fc3e307c217bc02f4033806639940a58d6a806704a40b18d70804312bc0a1401b8bee17bc51e893f1e01006600c81b11e2500660198487005e12bc038803f01d615ec01083c50d62006400d40339e7e0f0401983c30bde014c096404f80e2155a00dc03f009e03ac00d8076812b004c0d58ec8812701c45d5816d0cad00b66d7814b1a9100260168008811b046c004408b87a60022027c04f001101fe03f800881030314004407d9116002203ac0a3001101ce77f800880e316f4004406d8a5e002202bc53b0011011629a8008807f164c004403d8b7e002201cc7df001100de2e08008806307440044029892e0022012c7e30011005e2cc800880271654004400d8bca0022005c00d00261f24001801700160434038400b802e004c3e4800300e2002400b80310002004c006800b09360094584818f001233f413580010b2a1f7c2f18b131caa1a3c0b781551cbe061c5858b0d02321ffc0a6866d095e186426d4025853a005e01880130f92000c0068017031e2c2459d8acf00522cf42c880bb153e14fc03e8ae4802f002400987c90006003400b810d01362b5c55f802500261f24001802916b2000406e906f12ea2c4459d80310222047c4d8807d006d005e004803100261f2400180010222) (ReplayFast.packedGroup 5 0xc00a8055004e009400b839f0002015c1d780d2802f005402a8027034a005c0dc819b007e00ac020c003004a00dc01d8af10e5a00346ed403f82fa00ce01d8af08057000c39187b3004a010c2dc81bd108622b4015803f094e13bc0ba8154805710b40158025008600dc077402b804a05d40b04015804e00ac01980a1000206941d881f9002a2f8403c403380060034035803302de00d601d8b0a8067004401083a3014500ae0138001075e001e0088039095e01b40d28093000d009e0128065022d001e0068006804b00ec5844021800600140d74019835a06e405d40118eca000e01d8b1100762c2401d803500620104023800100220ebc0158021000608ec02580a9003219945594019804a00a4035801f00320162010c3b1076600a4009806b02d600840b48d0107b61024013860308660292001c025075e00d40268c051a0a20d4747800300b204c47d7833115e100ae01a803b0082000400883b1076600941d78013008e00c40d380c5004200ac25b83a10d26023c0298da100ba08f402d826700d20cd402c40118002069c017801100fe10cc019818280230044023806b00620094028805996162c4c815806315be2b2412f805901520804559405980062c2c5898af120563ebc56f8915183a0bd2028cf93027e3dbc25b80588097062c25b9038804301ac09f804b0041011e0dc8072808300ec01a81b900e60094023803500762c4c03b80630002003c5648041122a06cc0548087156501060358040808f00d401d81b900e600ec023804d804a2c4a023c03500ee00ec0d38047038e341402680510476164403187a9034216c44ad8ac916160dfc254815100ce245448b8905075a218407388ad10c631fc57884310d121bac044406780061f242fd81b2808f018c3dc803500ee00ec41a883d1d1e243c63f86e500062b241ce8130808300340924035807600d2016c09f0a1e01da015c06b00c2011c4188433007d007e014801f025a01f41d9850101360254015401f80ce01ba005c0eb000a007c05380710866002c0418085005a010403d82ec803f007c453400b8016060204ac01f012902ae0058f60809f002c02740a3803e057a050c00b015900160b28004813b002c10c4097822a0012048c00b2181023e00f843e810b3e04002407780161142038c01f20790196750800480c7212c002405b8016370a028c0ab000901360588004808703d400240418226001201fc01f0af500ee1538004806f121400240359622002c08280028037069400d40238d6a1ca40314005800a000200dc4cd0029001e005801f03460eec3d984af1d22013c04a903d086604b451b813b05b6)) (q (ReplayFast.packedGroup 4 0x23a003c02500221f243f3802d000e002c00a8005000202ec0658a97076603941d886a10115002e0c98032800f005400185b700c2129c03a802d0f560bec1cb87290f9a342c7248915007601cc0d68007038601246d8858b0289001e00a8a98800b000c008800702da065c0058a3d0fce004c03b800502de006a002c0110006004c003819702da002c51e806b022e00143378223013239747218e590046388a009c0110006001c0cb816d001628f40358117000a017a005c01100060054003819702da02640358005001601d403b81551cba390c393872d02c22dfc01e8b748017004400a8003000e02640b6806b000200140168aa102de002c04e80ab0176038404b400b802a000c550816f000e001403590fd220e024404240078006005400c806b005e0004010801302de05545508077017612bc02780070016062200cc003002201ac0028019004205bc0aa80770fce006e00080a1018200ec1d081570d4205dc58581e5010100660d3800f8022000405080c1007600c401c801d001e04c4154816b015d005e00a803b153100260618029008a0ecc00480d100e2247c25b808e80130024046891e802b006401d8a7d004e005400b800300aa009402185b90372006c0cd803f037a210c01a8041115a1c8c82f401b8f66006c05040178022) (q (ReplayFast.packedGroup 2 0x236c35083d500120012003c0c3002e009401b800e800701ac0618017004a00dc005800f0006005c01b81170e4e001c03b400b801600dc012400b80d63974001800b0a32001400083af0069002e00b81a70016003c08b400b802601da003c00b000d004e003801700170d6c0088001000a13d406283b3003e) (ReplayFast.packedGroup 1 0x1001a02840088003000e1f9c46d86a1000a367c81b8100800b004400b80070fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33021 : (runProg 6 (evenMask 217) (s33021,get4 s33021 0) p33021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h83 h87 h88 h96 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z4662,Z920,Z920⟩,⟨(R Z1839 u34 34),Z6018,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2519 113),Z7535,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z173,Z3619,Z173,Z173⟩,⟨(R Z1144 u88 88),(R (R Z4912 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 Z2038 56),Z6372,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2731,Z7844,Z2731,Z2731⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨Z1370,(R (R Z5000 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2230,Z6610,Z2230,Z2230⟩,Z2978⟩,⟨⟨(R Z533 u12 12),(R (R Z4118 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1532 93),Z5302,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z6953,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z962 u23 23),(R (R Z4741 u12 12) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u98 Z1859 98),Z6074,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2557 113),(R Z7582 u83 83),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1218 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z6420 u83 83),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z2780⟩,⟨⟨(R u24 Z369 24),(R (R Z3974 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1418,(R (R Z5018 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2254,Z6644,Z2254,Z2254⟩,Z2998⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4234,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 (R u87 Z1593 87) 93),(R Z5396 u103 103),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u109 Z2363 109),Z7089,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3462,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u24 Z1007 24),Z4803,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1948,Z6138,Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z7725,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z3759,Z268,Z268⟩,⟨Z1310,(R (R Z4950 u12 12) u76 76),Z1310,Z1310⟩,⟨(R Z2157 u34 34),Z6508,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u56 (R u24 Z2844 24) 56)⟩,⟨⟨(R u65 Z440 65),(R (R Z4051 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1472 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2285,Z6696,Z2285,Z2285⟩,Z3031⟩,⟨⟨(R Z748 u16 16),Z4362,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5766 u103 103),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u109 Z2412 109),Z7309,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3521,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4873,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1987,(R Z6242 u83 83),Z1987,Z1987⟩,⟨Z2669,Z7804,Z2669,Z2669⟩⟩,⟨⟨Z291,Z3826,Z291,Z291⟩,⟨Z1346,(R (R Z4981 u12 12) u76 76),Z1346,Z1346⟩,⟨Z2198,Z6582,Z2198,Z2198⟩,(R u113 Z2939 113)⟩,⟨⟨Z503,(R (R Z4083 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1495 93),Z5068,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6850,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3050⟩,⟨⟨(R (R u80 (R Z829 u76 76) 80) u96 96),(R Z4543 u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5978 u83 83),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u80 Z2479 80),Z7386,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3339,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z4687,Z924,Z924⟩,⟨(R u98 Z1847 98),Z6030,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2524 49),Z7540,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3645,Z180,Z180⟩,⟨(R u87 Z1194 87),(R (R Z4916 u12 12) u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u56 Z2044 56),Z6380,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u56 Z2745 56)⟩,⟨⟨(R u87 Z334 87),Z3876,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1392,(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),Z1392,Z1392⟩,⟨Z2236,Z6620,Z2236,Z2236⟩,Z2985⟩,⟨⟨Z550,Z4151,Z550,Z550⟩,⟨(R u93 Z1536 93),Z5318,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2335 45),Z7010,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R (R Z4745 u12 12) u76 76),Z992,Z992⟩,⟨Z1864,Z6082,Z1864,Z1864⟩,⟨(R u49 Z2577 49),(R Z7625 u83 83),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,⟨(R u24 (R Z1222 u23 23) 24),(R (R Z4935 u12 12) u76 76),(R u24 (R Z1222 u23 23) 24),(R u24 (R Z1222 u23 23) 24)⟩,⟨(R u45 Z2084 45),(R Z6428 u83 83),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2784 u120 120)⟩,⟨⟨Z383,Z4002,Z383,Z383⟩,⟨Z1428,(R (R Z5022 u12 12) u76 76),Z1428,Z1428⟩,⟨(R Z2265 u12 12),Z6656,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3006⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4251,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5436,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z7093,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z4835,Z1030,Z1030⟩,⟨(R u98 Z1957 98),Z6154,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2628,Z7774,Z2628,Z2628⟩⟩,⟨⟨Z276,Z3763,Z276,Z276⟩,⟨Z1323,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1323,Z1323⟩,⟨(R u98 Z2170 98),Z6520,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R u65 Z452 65),(R (R Z4059 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2293 u76 76),Z6740,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3035⟩,⟨⟨(R u80 Z758 80),Z4458,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z5827 u103 103),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2435,Z7314,Z2435,Z2435⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4883,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z1998,Z6260,Z1998,Z1998⟩,⟨(R Z2676 u120 120),Z7810,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z295,Z3842,Z295,Z295⟩,⟨Z1350,(R (R Z4986 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,Z2950⟩,⟨⟨(R Z507 u76 76),(R (R Z4094 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1499 93),Z5125,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6859,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3055⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5994,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2497 49),(R Z7492 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u128 (R Z3313 u96 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z929,Z4730,Z929,Z929⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z7544,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z190,Z3654,Z190,Z190⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4921 u12 12) u76 76),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2048,Z6390,Z2048,Z2048⟩,(R u56 Z2750 56)⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨(R Z1408 u83 83),(R (R (R Z5009 u12 12) u76 76) u96 96),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2240,Z6631,Z2240,Z2240⟩,Z2989⟩,⟨⟨Z556,Z4187,Z556,Z556⟩,⟨(R u29 Z1556 29),Z5326,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2339 45),Z7029,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3088⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3428,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R (R Z4750 u12 12) u76 76),Z997,Z997⟩,⟨(R u45 Z1885 45),Z6090,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2587 49),Z7706,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z258,Z3726,Z258,Z258⟩,⟨(R u93 Z1281 93),(R (R Z4940 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R Z6436 u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u56 Z2790 56)⟩,⟨⟨(R u80 Z390 80),Z4011,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1443,(R (R Z5027 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2270,Z6668,Z2270,Z2270⟩,Z3019⟩,⟨⟨(R Z695 u16 16),(R Z4326 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u98 Z1750 98),Z5506,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u45 Z2393 45),Z7150,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1037 u83 83) u88 88),Z4848,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨(R u98 Z1963 98),(R Z6184 u83 83),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2645 56),Z7789,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z283,Z3774,Z283,Z283⟩,⟨Z1330,(R (R Z4959 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u98 Z2177 98),Z6571,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u49 Z2895 49)⟩,⟨⟨Z466,(R (R Z4070 u12 12) u76 76),Z466,Z466⟩,⟨(R u93 Z1487 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),(R Z6807 u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3042⟩,⟨⟨(R u80 Z807 80),Z4502,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1783,Z5956,Z1783,Z1783⟩,⟨(R (R Z2458 u16 16) u64 64),Z7362,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3237⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3589,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u24 Z1108 24),Z4902,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2002,Z6274,Z2002,Z2002⟩,⟨(R Z2680 u120 120),Z7821,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z299,Z3855,Z299,Z299⟩,⟨Z1355,(R (R (R Z4991 u12 12) u76 76) u96 96),Z1355,Z1355⟩,⟨Z2215,Z6594,Z2215,Z2215⟩,Z2959⟩,⟨⟨Z512,(R (R Z4101 u12 12) u76 76),Z512,Z512⟩,⟨(R u29 Z1504 29),Z5164,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6872,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3062⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4618,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨(R u113 Z2507 113),Z7513,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z957 u23 23),(R (R Z4736 u12 12) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u98 Z1855 98),Z6058,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 Z2553 113),Z7552,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3675,Z194,Z194⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R (R Z4926 u12 12) u76 76) u96 96),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2069,(R Z6408 u83 83),Z2069,Z2069⟩,Z2770⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,⟨(R Z1412 u83 83),(R (R (R Z5013 u12 12) u76 76) u103 103),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2245,Z6638,Z2245,Z2245⟩,Z2993⟩,⟨⟨(R Z560 u76 76),Z4219,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1569 29),(R Z5368 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2359 109),Z7084,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1001 24),Z4789,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1924,(R Z6118 u83 83),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z7710,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z264,Z3735,Z264,Z264⟩,⟨(R u93 Z1293 93),(R (R (R Z4944 u12 12) u76 76) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R Z6444 u83 83),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z402 u88 88),Z4027,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z5031 u12 12) u76 76) u103 103),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2276,Z6682,Z2276,Z2276⟩,Z3026⟩,⟨⟨Z724,Z4342,Z724,Z724⟩,⟨(R u98 Z1754 98),(R (R Z5725 u96 96) u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u45 Z2397 45),Z7209,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),(R Z4857 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1969 98),Z6208,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2662,Z7799,Z2662,Z2662⟩⟩,⟨⟨Z287,Z3799,Z287,Z287⟩,⟨Z1341,(R (R Z4964 u12 12) u76 76),Z1341,Z1341⟩,⟨(R u98 Z2182 98),Z6576,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u113 Z2927 113)⟩,⟨⟨Z491,(R (R Z4075 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1491 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z6832,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3046⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R Z4519 u96 96),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1791,Z5966,Z1791,Z1791⟩,⟨(R u80 Z2468 80),Z7371,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z164,Z3614,Z164,Z164⟩,⟨Z1139,(R (R Z4908 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2034,(R Z6350 u83 83),Z2034,Z2034⟩,⟨(R u113 Z2713 113),Z7833,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z318,Z3861,Z318,Z318⟩,⟨Z1359,(R (R Z4995 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2223,Z6603,Z2223,Z2223⟩,Z2965⟩,⟨⟨Z529,(R (R Z4111 u12 12) u76 76),Z529,Z529⟩,⟨(R u29 Z1508 29),Z5257,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6948,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3072⟩,⟨⟨Z901,(R Z4639 u103 103),Z901,Z901⟩,⟨Z1835,Z6010,Z1835,Z1835⟩,⟨(R u113 Z2512 113),Z7531,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,Z4667,Z921,Z921⟩,⟨(R Z1844 u34 34),Z6020,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7536,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z174,Z3620,Z174,Z174⟩,⟨(R Z1145 u88 88),(R (R (R Z4913 u12 12) u76 76) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2039,Z6374,Z2039,Z2039⟩,⟨Z2734,Z7846,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z329 87),Z3873,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1376,(R (R Z5001 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2232,Z6612,Z2232,Z2232⟩,Z2979⟩,⟨⟨(R Z534 u12 12),(R (R Z4119 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1533 93),Z5314,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z6984,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3079 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z4742 u12 12) u76 76),Z989,Z989⟩,⟨(R u98 Z1860 98),Z6076,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z7605 u83 83),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4931 u12 12) u76 76),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6422 u83 83),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u24 Z372 24),(R (R Z3975 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1420,(R (R Z5019 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2256,Z6647,Z2256,Z2256⟩,Z2999⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4246,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5405,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u109 Z2364 109),Z7090,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1008 24),Z4826,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1951 98),Z6146,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2613 113),Z7769,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,Z3760,Z269,Z269⟩,⟨Z1317,(R (R Z4951 u12 12) u76 76),Z1317,Z1317⟩,⟨(R Z2158 u34 34),Z6512,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R u56 Z2846 56)⟩,⟨⟨(R u65 Z441 65),(R (R Z4054 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2290 u76 76),Z6713,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3032⟩,⟨⟨(R u80 Z755 80),Z4366,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5793 u103 103),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u109 Z2420 109),Z7311,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3547,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R Z4876 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1990,(R Z6244 u83 83),Z1990,Z1990⟩,⟨Z2670,Z7805,Z2670,Z2670⟩⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨Z1347,(R (R Z4982 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2199,Z6584,Z2199,Z2199⟩,Z2942⟩,⟨⟨Z504,(R (R Z4087 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1496 93),Z5092,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6856,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3051⟩,⟨⟨Z830,(R Z4547 u96 96),Z830,Z830⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5980 u83 83),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7390,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3341,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,Z4690,Z926,Z926⟩,⟨(R u98 Z1848 98),Z6034,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u49 Z2526 49),Z7541,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z186,Z3647,Z186,Z186⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R Z4918 u12 12) u76 76),(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨Z2045,Z6382,Z2045,Z2045⟩,(R u56 Z2746 56)⟩,⟨⟨(R u87 Z340 87),Z3877,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1396,(R (R (R Z5005 u12 12) u76 76) u96 96),Z1396,Z1396⟩,⟨Z2237,Z6621,Z2237,Z2237⟩,Z2986⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,⟨(R Z1552 u96 96),Z5321,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2336 45),Z7011,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3422,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z994 24),(R (R Z4746 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1869,Z6084,Z1869,Z1869⟩,⟨(R u49 Z2578 49),Z7698,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z249,Z3716,Z249,Z249⟩,⟨Z1254,(R (R Z4936 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u45 Z2089 45),(R Z6430 u83 83),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2785⟩,⟨⟨(R u80 Z384 80),(R Z4006 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1431,(R (R Z5023 u12 12) u76 76),Z1431,Z1431⟩,⟨(R Z2266 u12 12),Z6658,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3008⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4254,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),Z7120,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3489,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1031,Z4836,Z1031,Z1031⟩,⟨Z1960,Z6156,Z1960,Z1960⟩,⟨(R u56 Z2633 56),Z7776,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨Z1327,(R (R Z4956 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u98 Z2171 98),Z6524,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨Z455,(R (R Z4061 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1484 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2294 u76 76),Z6741,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3037⟩,⟨⟨Z767,Z4466,Z767,Z767⟩,⟨Z1765,(R Z5835 u103 103),Z1765,Z1765⟩,⟨Z2446,Z7344,Z2446,Z2446⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z4886,Z1095,Z1095⟩,⟨Z1999,Z6262,Z1999,Z1999⟩,⟨(R Z2677 u120 120),Z7812,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z296,Z3843,Z296,Z296⟩,⟨Z1351,(R (R Z4988 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2210,Z6590,Z2210,Z2210⟩,Z2952⟩,⟨⟨(R Z508 u76 76),(R (R Z4095 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5127 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6861,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3056⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4595,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u49 Z2502 49),(R Z7493 u83 83),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R (R Z4733 u12 12) u76 76),Z932,Z932⟩,⟨Z1852,Z6048,Z1852,Z1852⟩,⟨(R u113 Z2550 113),Z7546,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3656,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R Z4922 u12 12) u76 76),(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨(R u56 Z2049 56),Z6394,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2754⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1409,(R (R (R Z5010 u12 12) u76 76) u96 96),Z1409,Z1409⟩,⟨Z2241,Z6632,Z2241,Z2241⟩,Z2990⟩,⟨⟨Z557,(R Z4211 u96 96),Z557,Z557⟩,⟨(R u29 Z1557 29),Z5340,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z7039,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3430,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z998,Z4774,Z998,Z998⟩,⟨(R u109 Z1905 109),Z6092,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z7707,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z3729,Z261,Z261⟩,⟨(R u93 Z1286 93),(R (R (R Z4941 u12 12) u76 76) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R Z6438 u83 83),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u56 Z2793 56)⟩,⟨⟨Z392,(R Z4019 u103 103),Z392,Z392⟩,⟨Z1448,(R (R Z5028 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2271,Z6676,Z2271,Z2271⟩,Z3021⟩,⟨⟨(R u80 Z708 80),Z4330,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u98 Z1751 98),(R Z5603 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u45 Z2394 45),Z7165,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1038 u83 83) u88 88),(R Z4849 u96 96),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1966,Z6192,Z1966,Z1966⟩,⟨(R u56 Z2646 56),Z7794,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z284,Z3793,Z284,Z284⟩,⟨Z1333,(R (R Z4960 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2178,Z6572,Z2178,Z2178⟩,(R u49 Z2907 49)⟩,⟨⟨Z476,(R (R Z4071 u12 12) u76 76),Z476,Z476⟩,⟨(R u93 Z1488 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2300 45),(R Z6810 u83 83),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3043⟩,⟨⟨(R u80 Z812 80),Z4506,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1787,Z5958,Z1787,Z1787⟩,⟨(R (R Z2459 u16 16) u64 64),Z7364,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨(R u24 Z1111 24),(R (R Z4904 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2030,Z6278,Z2030,Z2030⟩,⟨(R u49 Z2682 49),Z7823,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3856,Z300,Z300⟩,⟨Z1356,(R (R Z4992 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2219,Z6595,Z2219,Z2219⟩,Z2961⟩,⟨⟨Z524,(R (R Z4103 u12 12) u76 76),Z524,Z524⟩,⟨(R u29 Z1505 29),Z5199,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6876,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3066⟩,⟨⟨Z883,(R Z4623 u103 103),Z883,Z883⟩,⟨Z1826,Z6004,Z1826,Z1826⟩,⟨(R u113 Z2508 113),Z7514,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z958 u23 23),(R (R Z4738 u12 12) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u98 Z1856 98),Z6066,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7554,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1215 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2071,(R Z6414 u83 83),Z2071,Z2071⟩,Z2777⟩,⟨⟨(R u24 Z363 24),Z3885,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1413,(R (R Z5014 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2247,Z6639,Z2247,Z2247⟩,Z2994⟩,⟨⟨(R Z561 u76 76),(R Z4222 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 (R u87 Z1590 87) 93),(R Z5374 u103 103),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u109 Z2360 109),Z7086,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3093⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1002 24),Z4793,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1940,(R Z6120 u83 83),Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z7712,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z265,Z3739,Z265,Z265⟩,⟨(R u93 Z1299 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u97 97),Z6500,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u87 Z2831 87)⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R (R Z5033 u12 12) u76 76) u103 103),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2279,Z6684,Z2279,Z2279⟩,Z3028⟩,⟨⟨(R Z745 u16 16),Z4343,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u98 Z1755 98),(R (R Z5731 u96 96) u103 103),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u45 Z2398 45),Z7269,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,Z4859,Z1042,Z1042⟩,⟨Z1974,Z6212,Z1974,Z1974⟩,⟨Z2663,Z7800,Z2663,Z2663⟩⟩,⟨⟨Z288,Z3800,Z288,Z288⟩,⟨Z1343,(R (R Z4965 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2185,Z6578,Z2185,Z2185⟩,(R u113 Z2928 113)⟩,⟨⟨Z492,(R (R (R Z4077 u12 12) u76 76) u96 96),Z492,Z492⟩,⟨(R u93 Z1492 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z6833,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3047⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R Z4523 u96 96) u103 103),(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨Z1799,Z5968,Z1799,Z1799⟩,⟨(R u128 Z2469 128),Z7375,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3263⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3615,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1140,(R (R Z4909 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2035,Z6366,Z2035,Z2035⟩,⟨(R u113 Z2714 113),Z7835,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3863,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1360,(R (R Z4996 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2224,Z6604,Z2224,Z2224⟩,Z2970⟩,⟨⟨Z530,(R (R Z4114 u12 12) u76 76),Z530,Z530⟩,⟨(R u29 Z1509 29),(R (R Z5260 u96 96) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6950,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z904,(R Z4643 u103 103),Z904,Z904⟩,⟨Z1836,Z6012,Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z7532,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3335,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z4682,Z922,Z922⟩,⟨(R u98 Z1845 98),Z6022,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2522,Z7537,Z2522,Z2522⟩⟩,⟨⟨Z177,Z3642,Z177,Z177⟩,⟨Z1146,(R (R Z4914 u12 12) u76 76),Z1146,Z1146⟩,⟨(R u56 Z2040 56),Z6376,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u56 Z2736 56)⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨Z1380,(R (R (R Z5002 u12 12) u76 76) u96 96),Z1380,Z1380⟩,⟨Z2234,Z6614,Z2234,Z2234⟩,Z2982⟩,⟨⟨(R Z536 u12 12),Z4123,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1534 93),Z5315,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),Z7004,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z990 24),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1861,Z6078,Z1861,Z1861⟩,⟨Z2575,(R Z7606 u83 83),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z4932 u12 12) u76 76),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R Z2082 u120 120),(R Z6424 u83 83),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R Z2782 u120 120)⟩,⟨⟨Z380,Z3983,Z380,Z380⟩,⟨Z1424,(R (R Z5020 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2259,Z6648,Z2259,Z2259⟩,Z3003⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4247,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z5409,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2365 109),Z7091,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3098⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z4828,Z1009,Z1009⟩,⟨Z1953,Z6148,Z1953,Z1953⟩,⟨(R u113 Z2615 113),Z7770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,Z3761,Z270,Z270⟩,⟨Z1321,(R (R Z4953 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2159,Z6514,Z2159,Z2159⟩,(R u56 (R u24 Z2847 24) 56)⟩,⟨⟨(R u65 Z446 65),(R (R Z4055 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2291 u76 76),Z6723,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3033⟩,⟨⟨(R u80 Z756 80),Z4442,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5799,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u109 Z2421 109),Z7312,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z4877 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1993,Z6252,Z1993,Z1993⟩,⟨Z2674,Z7806,Z2674,Z2674⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1348,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1348,Z1348⟩,⟨Z2203,Z6586,Z2203,Z2203⟩,Z2946⟩,⟨⟨Z505,(R (R (R Z4090 u12 12) u76 76) u103 103),Z505,Z505⟩,⟨(R u93 Z1497 93),Z5100,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6857,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4555,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5986,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7395,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 (R Z3311 u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z4703,Z927,Z927⟩,⟨Z1849,Z6036,Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z7542,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3649,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R Z4919 u12 12) u76 76),(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨(R u56 Z2046 56),Z6384,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u56 Z2748 56)⟩,⟨⟨(R u87 Z343 87),Z3878,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1402,(R (R (R Z5006 u12 12) u76 76) u96 96),Z1402,Z1402⟩,⟨Z2238,Z6624,Z2238,Z2238⟩,Z2987⟩,⟨⟨Z554,(R Z4159 u103 103),Z554,Z554⟩,⟨Z1553,Z5322,Z1553,Z1553⟩,⟨(R u45 Z2337 45),Z7014,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3086⟩⟩,⟨⟨⟨Z35,Z3424,Z35,Z35⟩,⟨(R u24 Z995 24),(R (R Z4748 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R u49 Z2579 49),Z7703,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z255,Z3719,Z255,Z255⟩,⟨(R u29 Z1255 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2107,(R Z6432 u83 83),Z2107,Z2107⟩,(R Z2786 u120 120)⟩,⟨⟨Z386,(R Z4007 u96 96),Z386,Z386⟩,⟨(R Z1437 u12 12),(R (R Z5024 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2268 u12 12),Z6660,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3009⟩,⟨⟨Z671,Z4266,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5457 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),Z7145,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3491,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1035,Z4839,Z1035,Z1035⟩,⟨(R u98 Z1961 98),Z6178,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2642,Z7779,Z2642,Z2642⟩⟩,⟨⟨Z281,Z3769,Z281,Z281⟩,⟨Z1328,(R (R Z4957 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u98 Z2173 98),Z6528,(R u98 Z2173 98),(R u98 Z2173 98)⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨Z459,(R (R Z4062 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1485 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6771,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3038⟩,⟨⟨Z776,(R Z4483 u103 103),Z776,Z776⟩,⟨Z1770,Z5851,Z1770,Z1770⟩,⟨(R Z2456 u64 64),Z7346,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1099 24),Z4887,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2000,Z6268,Z2000,Z2000⟩,⟨Z2678,Z7818,Z2678,Z2678⟩⟩,⟨⟨Z297,Z3850,Z297,Z297⟩,⟨Z1353,(R (R Z4989 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2211,Z6591,Z2211,Z2211⟩,Z2953⟩,⟨⟨(R Z509 u76 76),(R (R Z4098 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1502 29),Z5136,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6863,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3060⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4603,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,Z5998,Z1823,Z1823⟩,⟨(R u49 Z2505 49),(R Z7494 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z933,(R (R Z4734 u12 12) u76 76),Z933,Z933⟩,⟨Z1853,(R Z6050 u83 83),Z1853,Z1853⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7547,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3671,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 (R Z1200 u83 83) 87),(R (R Z4924 u12 12) u76 76),(R u87 (R Z1200 u83 83) 87),(R u87 (R Z1200 u83 83) 87)⟩,⟨(R u56 Z2050 56),Z6396,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z2768⟩,⟨⟨(R u24 Z356 24),Z3882,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1410 u83 83),(R (R (R Z5011 u12 12) u76 76) u96 96),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,Z2991⟩,⟨⟨Z558,Z4215,Z558,Z558⟩,⟨(R u29 Z1565 29),Z5353,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z7054,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3090 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,Z4784,Z999,Z999⟩,⟨(R u109 Z1906 109),Z6094,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),Z7708,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z262,Z3732,Z262,Z262⟩,⟨(R u93 Z1287 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R Z6440 u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u56 Z2795 56)⟩,⟨⟨(R u80 Z394 80),Z4023,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1454,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1454,Z1454⟩,⟨Z2273,Z6678,Z2273,Z2273⟩,Z3023⟩,⟨⟨(R u80 Z712 80),Z4334,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u98 Z1752 98),(R (R Z5709 u96 96) u103 103),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u45 Z2395 45),Z7206,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1039 u83 83),(R (R Z4851 u96 96) u103 103),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R u98 Z1967 98),Z6198,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u56 Z2647 56),Z7797,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z285,Z3794,Z285,Z285⟩,⟨Z1335,(R (R Z4961 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u98 Z2179 98),Z6574,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z2916⟩,⟨⟨Z478,(R (R Z4073 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1489 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),(R Z6812 u83 83),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3044⟩,⟨⟨(R u80 Z818 80),Z4510,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨(R (R Z2460 u16 16) u64 64),Z7367,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3595,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,(R (R Z4905 u12 12) u76 76),Z1114,Z1114⟩,⟨Z2032,Z6280,Z2032,Z2032⟩,⟨Z2705,Z7825,Z2705,Z2705⟩⟩,⟨⟨Z309,Z3857,Z309,Z309⟩,⟨Z1357,(R (R Z4993 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2221,Z6596,Z2221,Z2221⟩,Z2962⟩,⟨⟨Z525,(R (R Z4109 u12 12) u76 76),Z525,Z525⟩,⟨(R u29 Z1506 29),(R Z5250 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6893,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3067⟩,⟨⟨Z894,(R Z4626 u103 103),Z894,Z894⟩,⟨Z1827,Z6006,Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z7515,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),(R (R Z4739 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u98 Z1857 98),Z6070,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2555 113),Z7555,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4928 u12 12) u76 76),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6416 u83 83),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2778⟩,⟨⟨(R u24 Z365 24),Z3886,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1414,(R (R Z5015 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2248,Z6640,Z2248,Z2248⟩,Z2995⟩,⟨⟨(R Z562 u76 76),(R Z4223 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1591 93),Z5377,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2361 109),Z7087,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3094⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z4801,Z1005,Z1005⟩,⟨(R Z1945 u34 34),Z6134,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2603 113),Z7716,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z266,Z3756,Z266,Z266⟩,⟨Z1304,(R (R Z4947 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2136,Z6502,Z2136,Z2136⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R (R Z5034 u12 12) u76 76) u103 103),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨Z2280,Z6692,Z2280,Z2280⟩,Z3029⟩,⟨⟨(R Z746 u16 16),Z4346,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u98 Z1756 98),(R Z5736 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u109 Z2409 109),Z7285,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1051 29),(R Z4860 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1983,Z6214,Z1983,Z1983⟩,⟨Z2664,Z7801,Z2664,Z2664⟩⟩,⟨⟨Z289,Z3803,Z289,Z289⟩,⟨Z1344,(R (R Z4979 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2189,Z6579,Z2189,Z2189⟩,(R u113 Z2933 113)⟩,⟨⟨Z495,(R (R (R Z4078 u12 12) u76 76) u96 96),Z495,Z495⟩,⟨(R u93 Z1493 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6848,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3048⟩,⟨⟨(R (R u80 Z827 80) u96 96),(R Z4531 u96 96),(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨Z1800,Z5974,Z1800,Z1800⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7377,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3616,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1142 u88 88),(R (R (R Z4910 u12 12) u76 76) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2036 56),Z6368,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u113 Z2719 113),Z7837,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3864,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1368,(R (R Z4997 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2225,Z6606,Z2225,Z2225⟩,Z2975⟩,⟨⟨Z531,(R (R Z4115 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1510 29),(R Z5286 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6951,Z2329,Z2329⟩,(R Z3075 u64 64)⟩,⟨⟨Z906,(R Z4647 u103 103),Z906,Z906⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z7533,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3337,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z923,Z4686,Z923,Z923⟩,⟨(R u98 Z1846 98),Z6024,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2523 49),Z7539,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z179,Z3644,Z179,Z179⟩,⟨(R u87 Z1190 87),(R (R Z4915 u12 12) u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2042 56),Z6378,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u56 Z2738 56)⟩,⟨⟨(R u87 Z332 87),Z3875,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1381,(R (R (R Z5003 u12 12) u76 76) u96 96),Z1381,Z1381⟩,⟨Z2235,Z6616,Z2235,Z2235⟩,Z2984⟩,⟨⟨(R Z537 u12 12),Z4130,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1535 93),Z5317,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),Z7009,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z991,(R (R Z4744 u12 12) u76 76),Z991,Z991⟩,⟨Z1862,Z6080,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z7612 u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z4934 u12 12) u76 76),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2083,(R Z6426 u83 83),Z2083,Z2083⟩,(R Z2783 u120 120)⟩,⟨⟨(R u80 Z381 80),Z3990,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1426,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1426,Z1426⟩,⟨(R Z2264 u12 12),Z6654,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3005⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4250,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5416,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2381,Z7092,Z2381,Z2381⟩,Z3102⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3465,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1029,Z4831,Z1029,Z1029⟩,⟨(R u98 Z1956 98),Z6150,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2626 u83 83),Z7772,(R Z2626 u83 83),(R Z2626 u83 83)⟩⟩,⟨⟨Z275,Z3762,Z275,Z275⟩,⟨Z1322,(R (R Z4954 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u98 Z2164 98),Z6516,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u56 (R u24 Z2850 24) 56)⟩,⟨⟨(R u65 Z447 65),(R (R Z4058 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1476 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2292 u76 76),Z6724,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3034⟩,⟨⟨(R u80 Z757 80),Z4446,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5820 u103 103),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u109 Z2424 109),Z7313,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4880 u103 103),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z1996,Z6258,Z1996,Z1996⟩,⟨(R Z2675 u120 120),Z7808,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z294,Z3840,Z294,Z294⟩,⟨Z1349,(R (R Z4985 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2205,Z6587,Z2205,Z2205⟩,Z2949⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),Z5122,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6858,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3054⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4559 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1815 u97 97),Z5988,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2490 49),(R Z7490 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,Z4726,Z928,Z928⟩,⟨Z1850,Z6038,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z7543,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3651,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R Z4920 u12 12) u76 76),(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨(R u56 Z2047 56),Z6386,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u56 Z2749 56)⟩,⟨⟨(R Z348 u103 103),Z3879,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1407 u83 83),(R (R (R Z5007 u12 12) u76 76) u96 96),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2239,Z6630,Z2239,Z2239⟩,Z2988⟩,⟨⟨Z555,Z4183,Z555,Z555⟩,⟨(R u29 Z1554 29),Z5325,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z7017,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3087⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3427,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z996 24),(R (R Z4749 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1873 45),Z6088,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2586 49),Z7705,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z256,Z3725,Z256,Z256⟩,⟨(R u29 Z1267 29),(R (R Z4939 u12 12) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),(R Z6434 u83 83),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2787⟩,⟨⟨(R u80 Z388 80),Z4009,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1441,(R (R Z5026 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2269,Z6664,Z2269,Z2269⟩,Z3018⟩,⟨⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u98 Z1749 98),Z5466,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u45 Z2386 45),Z7146,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨(R (R Z1036 u83 83) u88 88),Z4846,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u98 Z1962 98),(R Z6182 u83 83),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2644,Z7785,Z2644,Z2644⟩⟩,⟨⟨Z282,Z3773,Z282,Z282⟩,⟨Z1329,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1329,Z1329⟩,⟨(R u98 Z2176 98),Z6570,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z465,(R (R Z4063 u12 12) u76 76),Z465,Z465⟩,⟨(R u93 Z1486 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),Z6798,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩,⟨⟨(R u80 Z805 80),Z4490,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1782,Z5954,Z1782,Z1782⟩,⟨(R Z2457 u16 16),Z7351,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1107 24),Z4901,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2001,Z6272,Z2001,Z2001⟩,⟨(R Z2679 u120 120),Z7819,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z298,Z3854,Z298,Z298⟩,⟨Z1354,(R (R Z4990 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2212,Z6592,Z2212,Z2212⟩,Z2958⟩,⟨⟨(R Z511 u76 76),(R (R Z4099 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5143 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6870,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3061⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4611,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z6000,Z1824,Z1824⟩,⟨(R u113 Z2506 113),(R Z7495 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R (R Z4735 u12 12) u76 76),Z934,Z934⟩,⟨Z1854,(R Z6052 u83 83),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z7550,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3672,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1212 24),(R (R Z4925 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2067,(R Z6406 u83 83),Z2067,Z2067⟩,Z2769⟩,⟨⟨(R u24 Z359 24),Z3883,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1411 u83 83),(R (R Z5012 u12 12) u76 76),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2243,Z6636,Z2243,Z2243⟩,Z2992⟩,⟨⟨(R Z559 u76 76),Z4218,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),Z5360,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),(R Z7082 u83 83),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1000 24),Z4787,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6114,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z7709,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3733,Z263,Z263⟩,⟨(R u93 Z1292 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z6442 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2801⟩,⟨⟨(R u80 Z397 80),Z4026,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R (R Z5030 u12 12) u76 76) u103 103),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨Z2274,Z6680,Z2274,Z2274⟩,Z3025⟩,⟨⟨Z722,(R Z4338 u103 103),Z722,Z722⟩,⟨(R u98 Z1753 98),(R Z5724 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u45 Z2396 45),Z7207,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1040 u83 83) u88 88),(R Z4856 u96 96),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u98 Z1968 98),Z6204,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2652,Z7798,Z2652,Z2652⟩⟩,⟨⟨Z286,Z3797,Z286,Z286⟩,⟨Z1336,(R (R Z4963 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u98 Z2180 98),Z6575,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z483 u12 12),(R (R Z4074 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z6831,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3045⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R Z4515 u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨Z1789,Z5964,Z1789,Z1789⟩,⟨(R (R Z2461 u16 16) u64 64),Z7370,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3613,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,(R (R Z4906 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u56 Z2033 56),Z6288,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u113 Z2708 113),Z7830,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z315,Z3860,Z315,Z315⟩,⟨Z1358,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1358,Z1358⟩,⟨Z2222,Z6602,Z2222,Z2222⟩,Z2964⟩,⟨⟨Z528,(R (R Z4110 u12 12) u76 76),Z528,Z528⟩,⟨(R u29 Z1507 29),Z5253,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6894,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3068⟩,⟨⟨Z900,(R Z4627 u103 103),Z900,Z900⟩,⟨Z1828,Z6008,Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z7516,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R (R (R Z4740 u12 12) u76 76) u96 96),Z960,Z960⟩,⟨(R u98 Z1858 98),Z6072,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7559,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R Z2078 u103 103),(R Z6418 u83 83),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2779⟩,⟨⟨Z366,(R (R Z3899 u12 12) u76 76),Z366,Z366⟩,⟨Z1417,(R (R Z5016 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2250,Z6643,Z2250,Z2250⟩,Z2996⟩,⟨⟨(R Z563 u76 76),Z4231,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1592 93),Z5379,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2362 109),Z7088,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1006 24),(R Z4802 u96 96),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1946 u34 34),Z6136,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2604 113),Z7719,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3758,Z267,Z267⟩,⟨Z1307,(R (R Z4949 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2152,Z6504,Z2152,Z2152⟩,(R u56 Z2841 56)⟩,⟨⟨(R u65 Z434 65),(R (R Z4050 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2282,Z6694,Z2282,Z2282⟩,Z3030⟩,⟨⟨(R Z747 u16 16),Z4359,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u98 Z1757 98),(R Z5765 u103 103),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u109 Z2411 109),(R Z7307 u83 83),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3517,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1065 u23 23),Z4865,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,Z6228,Z1984,Z1984⟩,⟨Z2668,Z7803,Z2668,Z2668⟩⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,⟨Z1345,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1345,Z1345⟩,⟨Z2197,Z6580,Z2197,Z2197⟩,(R u113 Z2934 113)⟩,⟨⟨Z502,(R (R (R Z4079 u12 12) u76 76) u96 96),Z502,Z502⟩,⟨(R u93 Z1494 93),Z5057,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6849,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3049⟩,⟨⟨(R (R u80 (R Z828 u76 76) 80) u96 96),(R Z4535 u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨Z1811,Z5976,Z1811,Z1811⟩,⟨(R u128 Z2478 128),Z7380,(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3618,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1143 u88 88),(R (R Z4911 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2037,Z6370,Z2037,Z2037⟩,⟨(R u113 Z2720 113),Z7838,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3866,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1369,(R (R Z4999 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2229,Z6608,Z2229,Z2229⟩,Z2976⟩,⟨⟨Z532,(R (R Z4117 u12 12) u76 76),Z532,Z532⟩,⟨(R u93 Z1531 93),(R Z5291 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),Z6952,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z907,Z4655,Z907,Z907⟩,⟨Z1838,Z6016,Z1838,Z1838⟩,⟨(R u113 Z2517 113),Z7534,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33021 ok33021)
