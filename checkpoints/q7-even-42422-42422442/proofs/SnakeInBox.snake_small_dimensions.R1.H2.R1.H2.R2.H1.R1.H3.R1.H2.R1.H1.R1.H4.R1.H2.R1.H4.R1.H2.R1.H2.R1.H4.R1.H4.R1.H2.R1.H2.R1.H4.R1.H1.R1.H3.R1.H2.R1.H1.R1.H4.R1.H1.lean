import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s30784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8781623070961850581072) (lf 57349)) (node (lf 57727112241189) (lf 109961766567966) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 15033172032) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 1153012773199069192) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 3309933) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855780147877691534) (lf 9298167911833444024360) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7584096337) (lf 1130493675550572552) (lf 7584096337) (lf 7584096337)) (node (lf 9298240007367613317292) (lf 7969930265536739541004) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004465171) (lf 94563637682220) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107859607) (lf 138550008840236) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 1130517865746268182) (lf 123159866687688) (lf 123159866687688)) (node (lf 13724904574675183108148) (lf 7969930269934786052116) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777399830) (lf 138549404860500) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 112162266251316) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 1130531064315183192) (lf 15101321433) (lf 15101321433)) (node (lf 1157564759124345056) (lf 1153049058962374692) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1153051261475323992) (lf 1089541)) (node (lf 57728185999369) (lf 7379472340983537303592) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 8855446071655795523656) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 8707800026287440527368) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3020136461) (lf 3187075) (lf 3020136461) (lf 3020136461)) (node (lf 7583834157) (lf 95669054717996) (lf 7583834157) (lf 7583834157)) (node (lf 16309182611) (lf 140754333794312) (lf 16309182611) (lf 16309182611)) (node (lf 16040943791) (lf 7969660050658608447502) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691241495) (lf 1135002774548742190) (lf 3691241495) (lf 3691241495)) (node (lf 3825655861) (lf 900815587818078254) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 1044925283906158628) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386390070) (lf 7674674279463350894614) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 319523) (lf 16912449603) (lf 319523) (lf 319523)) (node (lf 680003) (lf 963870381587300406) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1130537662861443182) (lf 942187) (lf 942187)) (node (lf 3514795) (lf 8781623047872106397734) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962452104) (lf 7379508369780556333096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 1008923970718318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 810737553593761820) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 140754333827084) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192107241) (lf 7969741115451901263886) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825393685) (lf 112161125400640) (lf 3825393685) (lf 3825393685)) (node (lf 1007677) (lf 9298077843139431333934) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 1130538757541249062) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 8707908120375079010326) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 1080949679992602652) (lf 125906229469349) (lf 125906229469349)) (node (lf 1892553) (lf 12214501430) (lf 1892553) (lf 1892553)) (node (lf 7315726437) (lf 6051171642093026263048) (lf 7315726437) (lf 7315726437)) (node (lf 3375389) (lf 8781587028970692018232) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7527172394363048755240) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958097) (lf 138552827412566) (lf 1958097) (lf 1958097)) (node (lf 130307900154029) (lf 7674584201973245181964) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 663567) (lf 1080950779504255006) (lf 663567) (lf 663567)) (node (lf 828761849185206420) (lf 112161729380396) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038103) (lf 1130485979774369812) (lf 14967038103) (lf 14967038103)) (node (lf 16443662515) (lf 1153052356020912142) (lf 16443662515) (lf 16443662515))) (node (node (lf 221203) (lf 109956800512067) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 819754092523339828) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1130522266879852612) (lf 1843423) (lf 1843423)) (node (lf 1153060609606910172) (lf 7674728330355460833316) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88859811120685952352403462) (lf 95668115193886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 963882476215304256) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 7674521149379438624776) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 9002947964452679057476) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1080950779504394270) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013001) (lf 1135039055815114816) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 138549740404776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948557) (lf 882780298318929928) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291503) (lf 1153035863212032012) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004465157) (lf 1008900880973979692) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 7379508373079091216430) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 1130534358420930582) (lf 761931) (lf 761931)) (node (lf 138554908754148) (lf 1153035863748902932) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14966579351) (lf 14362632278) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 8265105214304626065460) (lf 8523341871) (lf 8523341871)) (node (lf 15101305041) (lf 1130538760896692312) (lf 15101305041) (lf 15101305041)) (node (lf 141304291786976) (lf 7674674288259443916838) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 9076861061328427384936) (lf 4630585349)) (node (lf 101716168335497) (lf 8264916056523206393896) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 138551887888456) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 8560262102494514708488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049483) (lf 3416479) (lf 95118293049483) (lf 95118293049483)) (node (lf 925737) (lf 7527082324569524437036) (lf 925737) (lf 925737)) (node (lf 64327672078421) (lf 1130494775330652172) (lf 64327672078421) (lf 64327672078421)) (node (lf 17114718383) (lf 1153003977508569102) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546408279781031942) (lf 98966985932852) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543157) (lf 1008901980485582894) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 1130537657895387172) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 9076626829067826954262) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1368227) (lf 1144052852273938499) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 1135007169977516086) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 140754334679156) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 9076861025044543668262) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 9297969753449839362088) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 1144037459110920276) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1152999579327774732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10671480971) (lf 89620667334684) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 1008900880973955116) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1130493675953225742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347177) (lf 9076626824669780443150) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5973155863) (lf 117653516083264) (lf 5973155863) (lf 5973155863)) (node (lf 94905178124558540946620442) (lf 1135002771931168814) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130522266074546232) (lf 15101304989) (lf 15101304989)) (node (lf 2056435) (lf 6789149506826970382372) (lf 2056435) (lf 2056435))) (node (node (lf 125905692565637) (lf 112160655638556) (lf 125905692565637) (lf 125905692565637)) (node (lf 1761415) (lf 8855446061760190873654) (lf 1761415) (lf 1761415)) (node (lf 7852630117) (lf 7969633025762309292040) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 8560262128882793775160) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3260771) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 9298059825442386935848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663119) (lf 139653010145376) (lf 1663119) (lf 1663119)) (node (lf 139104396091597) (lf 7969741114352389636108) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 663561) (lf 1134993975838007326) (lf 663561) (lf 663561)) (node (lf 1098979476296204436) (lf 1135001672419541036) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348821) (lf 882786895388696596) (lf 53332287348821) (lf 53332287348821)) (node (lf 9224480056519836713138) (lf 7969669061156398088212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1135017065582231619) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 9371765743541136310324) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1130537660042870852) (lf 17114587351) (lf 17114587351)) (node (lf 69826975227967) (lf 7969930278730879074340) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 100616656707719) (lf 819741997895434270) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399365) (lf 1135019264605519936) (lf 14027399365) (lf 14027399365)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227943) (lf 8707836088069808390212) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 9076861048134287851600) (lf 1335429)) (node (lf 2751766537) (lf 117658348077086) (lf 2751766537) (lf 2751766537)) (node (lf 7181279307) (lf 1144052852273938496) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040712) (lf 1153022668803866632) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 6715398563727063498796) (lf 7583686701) (lf 7583686701)) (node (lf 123709085556937) (lf 1130522262853320712) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090799) (lf 1153040261258608652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 11544059948) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 8855247898978539700270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 140754333909014) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 9076861015148939018260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15100797085) (lf 15033172035) (lf 15100797085) (lf 15100797085)) (node (lf 17114325175) (lf 9298239976024551850036) (lf 17114325175) (lf 17114325175)) (node (lf 17248821465) (lf 1130537662458789992) (lf 17248821465) (lf 17248821465)) (node (lf 3195139) (lf 1153022670817132582) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 1153055660864077932) (lf 4630683653)) (node (lf 128105521160357) (lf 783718698434543656) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 1135019264605585484) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992018976014504) (lf 8707908112678497615880) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 7717969971) (lf 98967589650476) (lf 7717969971) (lf 7717969971)) (node (lf 64327672045637) (lf 1130511268005314572) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946257) (lf 7674584203072756809742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532423) (lf 12080930868) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974313) (lf 7527172397661583638574) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365782) (lf 8560172038198548529174) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88253503491431971867082756) (lf 756690504942682140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840344261) (lf 109963377180726) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925351) (lf 5534653800828964536328) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 7674728341350577111096) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 9297978760649094119464) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 17046683732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630988) (lf 7969660049559096819724) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222791) (lf 774708756708950046) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 1144008871808335916) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967054551) (lf 1130517865209397262) (lf 14967054551) (lf 14967054551)) (node (lf 1153054011731837160) (lf 8560226076996030562318) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5973155849) (lf 131948912074816) (lf 5973155849) (lf 5973155849)) (node (lf 2056383) (lf 9298122879135705120814) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 1130537659237564472) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 8707610890496253411364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 131951865233436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933703852101) (lf 138550679928886) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 5534689829625983565832) (lf 7852564517) (lf 7852564517)) (node (lf 3440927) (lf 1153040264211398712) (lf 3440927) (lf 3440927)))) (node (node (node (lf 335881) (lf 3211625) (lf 335881) (lf 335881)) (node (lf 3154436111) (lf 112161460944936) (lf 3154436111) (lf 3154436111)) (node (lf 1071978771065159822) (lf 139654889193596) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 139104127590573) (lf 7969822179145682452492) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 918826688060915747) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 9298122878036193493036) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 1130533258775068692) (lf 53332287332425) (lf 53332287332425)) (node (lf 64329148440629) (lf 7231952420594004721684) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10478164980977407000588) (lf 1008918473160097859) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107757) (lf 1080962874132135988) (lf 8389107757) (lf 8389107757)) (node (lf 17114587295) (lf 1130522267685158992) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 9002947946860493013028) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707362447522) (lf 100066161770526) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14564335817) (lf 138546787287104) (lf 14564335817) (lf 14564335817)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 9003056050843736145988) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 8707908156658962727000) (lf 1204363)) (node (lf 57727112224777) (lf 139648580960286) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 112163608428616) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960348811304) (lf 8707745983091911983112) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925743) (lf 783720898799976492) (lf 925743) (lf 925743)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 5534689832924518449166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966046916740) (lf 918829992434565166) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651826838) (lf 7379517380278345973806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 1130511269615927332) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 7674584207470803320854) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1835166) (lf 16107044931) (lf 1835166) (lf 1835166)) (node (lf 4362575929) (lf 9372080995515052818484) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 1130537662727225452) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 8560226090190170095654) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 8855220874082240544808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114947084) (lf 131955086458956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1153051256106614792) (lf 16040960235) (lf 16040960235))) (node (node (lf 918820095354028164) (lf 3506559) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 1130531059214909452) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211025) (lf 9002749776382260445198) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870386419851410) (lf 12215148598) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416614568) (lf 918829987132964910) (lf 12416614568) (lf 12416614568)) (node (lf 6241820749) (lf 1130531060959739942) (lf 6241820749) (lf 6241820749)) (node (lf 1144050110474928310) (lf 9002947939163911618582) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517413531813) (lf 7527055294175667142684) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878649892996) (lf 112162400469046) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1925283) (lf 8707493781512778776584) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 1153029269094957112) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 1008898681950699560) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898083468) (lf 9298167937122211463254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 7969669056758351577100) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 122893) (lf 918823944785068062) (lf 122893) (lf 122893)) (node (lf 101716973625493) (lf 8855337969871575646252) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415255) (lf 1130534357884059662) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153054011597586640) (lf 8781623034677966864398) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1261056277933637640) (lf 138546787147840) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1400987) (lf 131953073193006) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 936856480001851419) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653533) (lf 7969822192339821985828) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88858040197222780681601030) (lf 9371702681051725103134) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 1008916274136809536) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 8707529810309797806088) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 7969930296323065118788) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261111941) (lf 3506539) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 8855401018067335692328) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 1130481580922486792) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167084) (lf 7674728317161321299980) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 94568939257900) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 9371954890327439704108) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509769) (lf 1130494776001740822) (lf 123709622509769) (lf 123709622509769)) (node (lf 64328208916533) (lf 1153022669609173012) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14832345237) (lf 123151745450051) (lf 14832345237) (lf 14832345237)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348696) (lf 1130537660848177232) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002353) (lf 8707836070477622345764) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1384489) (lf 1008893184392560670) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 14362001472) (lf 14564270217) (lf 14564270217)) (node (lf 16040927463) (lf 7674593206973476683784) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 1153051260133146692) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 9002983999846767853648) (lf 286725)) (node (lf 3825541159) (lf 7896125284738862252062) (lf 3825541159) (lf 3825541159)) (node (lf 128107668906181) (lf 1135030259721961536) (lf 128107668906181) (lf 128107668906181)) (node (lf 1958119) (lf 7231952413996934955016) (lf 1958119) (lf 1958119))) (node (node (lf 109962438189190) (lf 3162479) (lf 109962438189190) (lf 109962438189190)) (node (lf 1071961176664260774) (lf 131952670539816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716473473078755400) (lf 747682759421771784) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 8560226075896518934540) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 963864889196724268) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 139649520484396) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034163400) (lf 1130522263792844822) (lf 15034163400) (lf 15034163400)) (node (lf 13724936101521842143284) (lf 8560226080294565445652) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10551960982613777399822) (lf 1008923970718318659) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 9298077846437966217268) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 1130533263338471512) (lf 17248821471) (lf 17248821471)) (node (lf 141304291885296) (lf 9076861023945032040484) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 872488965) (lf 3375433) (lf 1153052360986968152) (lf 872488965)) (node (lf 101716168335525) (lf 7527046293573482151976) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921925) (lf 123158724870216) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388457) (lf 8781587002582412951560) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5167620109) (lf 3219847) (lf 5167620109) (lf 5167620109)) (node (lf 925741) (lf 6715425585324827770924) (lf 925741) (lf 925741)) (node (lf 133055269986450) (lf 1130484879725854732) (lf 133055269986450) (lf 133055269986450)) (node (lf 17114718439) (lf 6051207674188580175886) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838725143) (lf 1144009973803499566) (lf 5838725143) (lf 5838725143)) (node (lf 4362543159) (lf 918829986595995694) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1130531060825522212) (lf 2056415) (lf 2056415)) (node (lf 13798700558169410289718) (lf 7969822184643240591382) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 352291) (lf 17046986878) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1008906378532094006) (lf 1613893) (lf 1613893)) (node (lf 876611) (lf 1130538762373087342) (lf 876611) (lf 876611)) (node (lf 3547567) (lf 1153040263003439142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 810740297540993064) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1080981565829988436) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930667) (lf 6789041407241773760524) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154370575) (lf 810733699330375708) (lf 3154370575) (lf 3154370575)) (node (lf 31339638464533) (lf 918828887084367916) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1130484879860072462) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419363565) (lf 1153012773601722382) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972877333) (lf 112155286855744) (lf 5972877333) (lf 5972877333)) (node (lf 516147) (lf 9371864819434403758126) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 140754334040102) (lf 8389369885) (lf 8389369885)) (node (lf 1007723) (lf 1153049058022850582) (lf 1007723) (lf 1007723))) (node (node (lf 125905424130181) (lf 10469507100) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646727) (lf 1135007169977679926) (lf 1646727) (lf 1646727)) (node (lf 7852597349) (lf 6124958618387998687240) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 9002947957855609290808) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3162467) (lf 1171591) (lf 1171591)) (node (lf 95119165653132) (lf 900812290088566824) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712271) (lf 139652339056726) (lf 1712271) (lf 1712271)) (node (lf 139104396091621) (lf 7969732107153134878732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 106505) (lf 10940039198) (lf 106505) (lf 106505)) (node (lf 1098979476296319140) (lf 1008900880974118956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16577650839) (lf 1130493676355878932) (lf 16577650839) (lf 16577650839)) (node (lf 16577880275) (lf 1153056754067488782) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 1080973869248479299) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1130531062973005892) (lf 17114603743) (lf 17114603743)) (node (lf 1139548161054703836) (lf 7969876235535350530084) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 100617059377319) (lf 8264952079822667284510) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 1008918473160097856) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 7969669054559328321544) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 9076734940747651481668) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 9003056057440805912656) (lf 1106053)) (node (lf 57728185999399) (lf 10603888670) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 1144046255204073536) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892519) (lf 8707691939896383438856) (lf 1892519) (lf 1892519))) (node (node (lf 5033271307) (lf 3342703) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 139649252048936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 1130511267736879112) (lf 15101206729) (lf 15101206729)) (node (lf 13503584177088541573222) (lf 8560262104693537964044) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801187861) (lf 1080958476085461027) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 7527082325669036064814) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 1130537656955863062) (lf 1007709) (lf 1007709)) (node (lf 1135041812513980596) (lf 1153040261795479572) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12819095695) (lf 14362001475) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 8855401024664405458996) (lf 8523341855) (lf 8523341855)) (node (lf 17248821469) (lf 140754334449752) (lf 17248821469) (lf 17248821469)) (node (lf 141304157569248) (lf 7969822193439333613606) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 9076870070726705397868) (lf 2483134469)) (node (lf 128105521160359) (lf 8855211866882985787432) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 139651399532616) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461608) (lf 8707836055084459556872) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112710479093899) (lf 3441021) (lf 112710479093899) (lf 112710479093899)) (node (lf 925761) (lf 7896017206044386557996) (lf 925761) (lf 925761)) (node (lf 64327403610181) (lf 828739301008433164) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017710) (lf 6125057700878335901710) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488019) (lf 963869287243235380) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639465) (lf 1080959575597252654) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 1130538757407031332) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 1153022669743390742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1400995) (lf 6641584557038233780252) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 7896107283534492270646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 140754334695542) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 1153051258119880742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 7379517376979811090472) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 16107044948) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 5534689831825006821388) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745222795) (lf 85767544659996) (lf 11745222795) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 1080958476085624876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384979) (lf 1130494775464869902) (lf 14564384979) (lf 14564384979)) (node (lf 132507057856721) (lf 7674728318260832927758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825377289) (lf 123156241842240) (lf 3825377289) (lf 3825377289)) (node (lf 1564851) (lf 1144009971320127534) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1130531062167699512) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427))) (node (node (lf 125906229436549) (lf 10469670940) (lf 125906229436549) (lf 125906229436549)) (node (lf 1892487) (lf 123157516910646) (lf 1892487) (lf 1892487)) (node (lf 7315693637) (lf 8707502788712033533960) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 8707836081472738623544) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 9371846801737359360040) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040681615) (lf 138554572243056) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 1153012773467504652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1225023080049508360) (lf 774711497837576227) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130517865612050452) (lf 5973401685) (lf 5973401685)) (node (lf 2007157) (lf 1153003977911222292) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 112155823800355) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 900818886352961588) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1130538759554515012) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 8560226089090658467876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100617059360903) (lf 7379517371482252951582) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270277) (lf 123151745450048) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 9002983993249698086980) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1153051260938453072) (lf 1138823)) (node (lf 7046766629) (lf 131951999451166) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 918844280784126024) (lf 5167996939) (lf 5167996939)) (node (lf 13282160193960349040680) (lf 7674728314962298044424) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 385065) (lf 783720897457799212) (lf 385065) (lf 385065)) (node (lf 132505178579145) (lf 1044920334828765192) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 1153049057351761932) (lf 16175194343) (lf 16175194343))) (node (node (lf 810733704834072708) (lf 11543273516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 98967723868206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 747687708499165220) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 138554908639412) (lf 1153055654958497812) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1294492) (lf 1135030259721961539) (lf 1294492) (lf 1294492)) (node (lf 12819226783) (lf 9372026952319524274228) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 1130538761970434152) (lf 17248821457) (lf 17248821457)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 1153055660998295662) (lf 4630814725)) (node (lf 128104447385737) (lf 7379481348182792060968) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 8855401037858544992332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 1130517865075179532) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 7969732108252646506510) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782210711) (lf 12080144436) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717040857256) (lf 900815588623450158) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510321741) (lf 1130517866820010022) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365750) (lf 1153029266813255702) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274378863047984037892) (lf 8855193845887406506012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 9298059833138968330294) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 6789032397843495747592) (lf 1990887) (lf 1990887)) (node (lf 3424531) (lf 7969876246530466807864) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 3020201997) (lf 900812289283194920) (lf 3020201997) (lf 3020201997)) (node (lf 8707800064226900869260) (lf 1144052852273938516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016824881924623630630956) (lf 1153002877862707212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745353871) (lf 783715955963707422) (lf 11745353871) (lf 11745353871)) (node (lf 99517816152213) (lf 7527172396562072010796) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 1130522263255973902) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367919587536) (lf 8781587005880947834894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261038683465875464) (lf 1335360) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1466539) (lf 8855446057362144362542) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130538758749208632) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 9076545771971115532324) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526037914533249156) (lf 138548935098396) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 139650191573046) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 6789068426640514777096) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 9076861034940148318264) (lf 3473695) (lf 3473695)))) (node (node (node (lf 598025) (lf 3260777) (lf 598025) (lf 598025)) (node (lf 7449468967) (lf 1080956277062533160) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 137999849668635) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 8707691942095406694412) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 1080956277062172707) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 8855446056262632734764) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 1130537656821645332) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 7674674278363839266836) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478164998020038606868) (lf 13690830915) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 12080119860) (lf 8389107741) (lf 8389107741)) (node (lf 1843297) (lf 1130531063778312272) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 9076734923155465437220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486285992611741450374) (lf 9371765731446508404766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 139646433132608) (lf 15638077641) (lf 15638077641)) (node (lf 7986864231) (lf 9076536749378697986056) (lf 7986864231) (lf 7986864231)) (node (lf 3359031) (lf 9076843027138708570180) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3227973) (lf 9003056061838852423768) (lf 1335435)) (node (lf 3825541129) (lf 6420241649148895789096) (lf 3825541129) (lf 3825541129)) (node (lf 13758980235) (lf 1080973869248577608) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960214593576) (lf 1153029265873731592) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 4362444841) (lf 7895990184446622285868) (lf 4362444841) (lf 4362444841)) (node (lf 5839167571) (lf 1130537656016338952) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 6051198666989325418510) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966516703364) (lf 1008901980485607470) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076653868811560468630) (lf 7527091332868290822190) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 936838892849070116) (lf 2056413) (lf 2056413)) (node (lf 69826975162455) (lf 7969732112650693017622) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1835164) (lf 1144046255204073539) (lf 1835164) (lf 1835164)) (node (lf 1441187619047702584) (lf 900819985864589366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 1108015261108060268) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 8781587019075087368230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 95668786282536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114897932) (lf 9298239989218691383372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 1153052355618258952) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 7527091331768779194412) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 1130533258238197772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194665) (lf 9076536752677232869390) (lf 7584194665) (lf 7584194665))) (node (node (lf 963870385950048390) (lf 12214362166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 7896125293534955274286) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 1130533259983028262) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 1153035863883120662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95119098552453) (lf 783712102706954268) (lf 95119098552453) (lf 95119098552453)) (node (lf 125357748953220) (lf 9298077847537477845046) (lf 125357748953220) (lf 125357748953220)) (node (lf 1990819) (lf 1152998479547695112) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 7969930289725995352120) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 1080956277062369320) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712331) (lf 131955757547606) (lf 1712331) (lf 1712331)) (node (lf 132507057873069) (lf 1153003977374351372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435940877) (lf 86867056287774) (lf 5435940877) (lf 5435940877)) (node (lf 134702591025317) (lf 109962706092076) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650899) (lf 1130537656418992142) (lf 16577650899) (lf 16577650899)) (node (lf 7986913395) (lf 1153040261392826382) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056277933621256) (lf 139648916504640) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056363) (lf 138550143057966) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130517868833275972) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131228) (lf 8560118002699601379364) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120685952419553314) (lf 774706002963824670) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 13422362688) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1153002877594271752) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 8560226106682844512324) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92368171745412) (lf 3178861) (lf 92368171745412) (lf 92368171745412)) (node (lf 96218744414351) (lf 117659019165736) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965261) (lf 1130484879457419272) (lf 7583965261) (lf 7583965261)) (node (lf 8855504637150434525356) (lf 7969876222341210996748) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161436819) (lf 94562496806956) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 131952938975276) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687688) (lf 1130504671606538262) (lf 123159866687688) (lf 123159866687688)) (node (lf 13724936101522781798484) (lf 7674728321559367811092) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14832345229) (lf 131948912214083) (lf 14832345229) (lf 14832345229)) (node (lf 4362592303) (lf 918833285667848244) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348688) (lf 1130538760359821392) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002337) (lf 8781623046772594769956) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2751782949) (lf 1080950779504230430) (lf 2751782949) (lf 2751782949)) (node (lf 15638012041) (lf 1135024762163740736) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 7969741112153366380552) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 1153052359644790852) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 9076770976141740277840) (lf 155655)) (node (lf 2751782921) (lf 112160789856286) (lf 2751782921) (lf 2751782921)) (node (lf 119310502109321) (lf 1144037459110920256) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 7674674271766769500168) (lf 16040911015) (lf 16040911015))) (node (node (lf 109962438189188) (lf 3211631) (lf 109962438189188) (lf 109962438189188)) (node (lf 1071952929991475342) (lf 9298239969427482083368) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432137) (lf 1130494775062216712) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 8707800028486463782924) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704491029) (lf 963864884029186092) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 9372080991117006307372) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 1130531059885998102) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 8707800032884510294036) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546511) (lf 1080981569252753494) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 1080962874132299828) (lf 8523341879) (lf 8523341879)) (node (lf 123709890961617) (lf 1130534362850115672) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304291885280) (lf 1153051257985663012) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1153055659521900632) (lf 1409359877)) (node (lf 92919941079177) (lf 774711500521963560) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 131954818023496) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 9002947931467330224136) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5167751181) (lf 3375485) (lf 5167751181) (lf 5167751181)) (node (lf 532521) (lf 810742495222071340) (lf 532521) (lf 532521)) (node (lf 64327403610195) (lf 1130485979237498892) (lf 64327403610195) (lf 64327403610195)) (node (lf 140203773452463) (lf 6789077437138304417806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 819754099167117364) (lf 5838921751) (lf 5838921751)) (node (lf 3825655849) (lf 95663149285422) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 1130533259848810532) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 8560117995003019984918) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1080963973643763766) (lf 46734412161093) (lf 46734412161093)) (node (lf 942147) (lf 140753461534830) (lf 942147) (lf 942147)) (node (lf 3358987) (lf 8707908129171172032550) (lf 3358987) (lf 3358987)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 8855247895680004816936) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 14362001492) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478797) (lf 7674485122781442850828) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879698046982) (lf 89620667170844) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 94563637657644) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856315822162) (lf 1130485979371716622) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 141303419363561) (lf 7674674275065304383502) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825393673) (lf 5637693504) (lf 3825393673) (lf 3825393673)) (node (lf 516123) (lf 1080959575597416494) (lf 516123) (lf 516123)) (node (lf 15101305037) (lf 1130511270958104632) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 9076861016248450646038) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 109961632350236) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909065) (lf 8855401025763917086774) (lf 15503909065) (lf 15503909065)) (node (lf 7047258181) (lf 6789041405042750504968) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 9076734934150581715000) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303844) (lf 8855337967672552390696) (lf 129753983303844) (lf 129753983303844)) (node (lf 16040730767) (lf 131956428636256) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823949) (lf 8560027917512914272268) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435924489) (lf 10603749406) (lf 5435924489) (lf 5435924489)) (node (lf 1098979476296319124) (lf 1080958476085788716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061571222) (lf 1130494775867523092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 6789077440436839301140) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 13423108168) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 100067638165556) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 1130533261996294212) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 8560172045895129923620) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196615) (lf 98966650126366) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101460473106039078920) (lf 1080976068271767616) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16443547813) (lf 1153003977105915912) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 1153035866970128452) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 9076843033735778336848) (lf 1138821)) (node (lf 57727112241161) (lf 1134993975838146590) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 16912449600) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 9002839845076273135624) (lf 1908841) (lf 1908841))) (node (node (lf 5033517067) (lf 3482023) (lf 5033517067) (lf 5033517067)) (node (lf 4362461229) (lf 9372080988917983051816) (lf 4362461229) (lf 4362461229)) (node (lf 16174948553) (lf 1130517864806744072) (lf 16174948553) (lf 16174948553)) (node (lf 13503521126143666995246) (lf 8707836057283482812428) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 83418980840616371454885892) (lf 1080958479508570156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802505322663) (lf 810743596075876398) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 1130538756467507222) (lf 761883) (lf 761883)) (node (lf 138554908754100) (lf 8707908119275567382548) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 105014031999119) (lf 1135024762163740739) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 141302345441489) (lf 1130533264412213352) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162371) (lf 8560118003799113007142) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 1153052362329145452) (lf 4630618117)) (node (lf 128104447402121) (lf 94569274638376) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 1080976068271833164) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 9002983960264349253640) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 828739305504964620) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 6789140487533087719438) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 1008905279020490804) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543145) (lf 11677466670) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956932425629850) (lf 140754334023716) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310323383) (lf 7674728322658879438870) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1466531) (lf 756690503600504860) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 8265042165009354391606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 5239505895649074839560) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1153052357631524902) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 7896026211044618059816) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 1135039055815114836) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 6789068428839538032652) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 10940022812) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 11543248940) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415315) (lf 1130504671069667342) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419347153) (lf 1153029266276384782) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5972860937) (lf 123151745310784) (lf 5972860937) (lf 5972860937)) (node (lf 1564843) (lf 8855401021365870575662) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1130533261190987832) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 7969741127546529169444) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 8855401011470265925660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 126458200129670) (lf 9371954895824997842998) (lf 126458200129670) (lf 126458200129670)) (node (lf 7315693605) (lf 8781289765007005958152) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 9002983986652628320312) (lf 3359007) (lf 3359007)))) (node (node (node (lf 73735) (lf 3342691) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 918826688598081576) (lf 1433647) (lf 1433647)) (node (lf 1826959) (lf 139654083887216) (lf 1826959) (lf 1826959)) (node (lf 132507057627309) (lf 7231952416195958210572) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 783718705078321192) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8855401020266358947884) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 1130522263658627092) (lf 6510288983) (lf 6510288983)) (node (lf 68727329415253) (lf 7674584206371291693076) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1286173) (lf 112155823800387) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 98961684168756) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 140754334285892) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 8707800041680603316260) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875364007) (lf 7527091324072197799966) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 131948912214080) (lf 15638012101) (lf 15638012101)) (node (lf 7449944167) (lf 7969732104954111623176) (lf 7449944167) (lf 7449944167)) (node (lf 3326247) (lf 1153040265016705092) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1153052360450097232) (lf 1204359)) (node (lf 31338833158153) (lf 9372026940224896368670) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328511995280900106) (lf 8265060189303468556360) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 108807456308923179341512744) (lf 7969876220142187741192) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3162487) (lf 13624254603) (lf 13624254603)) (node (lf 532527) (lf 7379481350381815316524) (lf 532527) (lf 532527)) (node (lf 132506252353741) (lf 1130531058946473992) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 9076861010750892507148) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85771907383428) (lf 819750793317302307) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 9297969756748374245422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 1130494776941264932) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 6125057705276382412822) (lf 2023543) (lf 2023543))) (node (node (lf 15033680028) (lf 1144037459110920259) (lf 15033680028) (lf 15033680028)) (node (lf 17114325167) (lf 138550545711156) (lf 17114325167) (lf 17114325167)) (node (lf 9445746397716005191888) (lf 140754334580840) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293443) (lf 1153029267886997542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 1153056760509939822) (lf 9463472261)) (node (lf 128105521160329) (lf 7895990182247599030312) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344237589254090412032012) (lf 117661435084876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7181262891) (lf 9003074032256896827400) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 9371756731943835041836) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 972862741059141644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 8560027918612425900046) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 819742003734659206) (lf 1135006070465912884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416630964) (lf 8855337970971087274030) (lf 12416630964) (lf 12416630964)) (node (lf 8389402717) (lf 1130522264866586662) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280234678) (lf 7969930271034297679894) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88255274414891845003001860) (lf 6641602571436743295004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125358017413317) (lf 918834385179476022) (lf 125358017413317) (lf 125358017413317)) (node (lf 1892515) (lf 7674476113383164837896) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 8560172056890246201400) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 7315234853) (lf 92364614402088) (lf 7315234853) (lf 7315234853)) (node (lf 8707854109071898132620) (lf 8855446079352376918102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 6789077436038792790028) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 783713206178758790) (lf 819744752982736926) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 900814489111822380) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577667287) (lf 1130531059349127182) (lf 16577667287) (lf 16577667287)) (node (lf 1153054011731837136) (lf 9076734911060837531662) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1261056275651919880) (lf 548928) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 140749837656120) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050138345532) (lf 1153012775078117412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113556504708) (lf 139648446742556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 9372080996614564446262) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 7674512142180183867400) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 1153051259327840312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3309929) (lf 4899282953) (lf 4899282953)) (node (lf 7449468943) (lf 11274977320) (lf 7449468943) (lf 7449468943)) (node (lf 5436448841) (lf 138002668584987) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 9076626823570268815372) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 11274838056) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 123156845821996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 140754333892628) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300533) (lf 7969822183543728963604) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038606860) (lf 1144026466477916236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 95509714830349899516968988) (lf 1135006070465888308) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 12986944728738600517712) (lf 1130533262801600592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 1153035864822644772) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322021408760414342) (lf 918821190502973470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399305) (lf 1008923970718318656) (lf 14027399305) (lf 14027399305)) (node (lf 7449927719) (lf 1153011673687425032) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 1153049061109858372) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335443) (lf 3260741) (lf 1153049062452035672) (lf 1335443)) (node (lf 7046897705) (lf 6641602578033813061672) (lf 7046897705) (lf 7046897705)) (node (lf 1925323) (lf 13422461000) (lf 1925323) (lf 1925323)) (node (lf 132506789404873) (lf 7969930263337716285448) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1946263563) (lf 3342711) (lf 1946263563) (lf 1946263563)) (node (lf 368681) (lf 8264925065921484406828) (lf 368681) (lf 368681)) (node (lf 16309215443) (lf 1130538755527983112) (lf 16309215443) (lf 16309215443)) (node (lf 17114718443) (lf 6789068429939049660430) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 7896026214343152943150) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1130517866685792292) (lf 1810587) (lf 1810587)) (node (lf 69826975162423) (lf 8560027923010472411158) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1335331) (lf 16912449571) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 918834384642506806) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1130538762238869612) (lf 942183) (lf 942183)) (node (lf 3416479) (lf 1153035864956862502) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 8560118005452542083208) (lf 9371729708147047514152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 138552156323916) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 1153055654153191432) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707914) (lf 1335363) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308920467) (lf 7896026213243641315372) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 1130534357749841932) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 1153011674090078222) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870386419851398) (lf 1135007172595253302) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499763) (lf 8855355985369596788782) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 1130534359494672422) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 9002983967960930648086) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 95667980976156) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358017388676) (lf 1008906378532257846) (lf 125358017388676) (lf 125358017388676)) (node (lf 1089999768121016482) (lf 5460875831733246869512) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3490073) (lf 8560226100085774745656) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122439) (lf 3490145) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 11274813480) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730827) (lf 9298239994716249522262) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639757) (lf 6125057699778824273932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 122889) (lf 1008893184392585246) (lf 122889) (lf 122889)) (node (lf 134702591025301) (lf 918828887621337132) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134423) (lf 1130538755930636302) (lf 14430134423) (lf 14430134423)) (node (lf 16577896691) (lf 9076861011850404134926) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 139646432993344) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 139649654702126) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 972885277557686299) (lf 8523603999) (lf 8523603999)) (node (lf 1153060609606975724) (lf 8707691955289546227748) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88859811084653856798556166) (lf 8264916051025648255006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 1135017065582231616) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 6051207670890045292552) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 8707800059272789360708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 109960357789828) (lf 3195245) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015105872015) (lf 8855446054063609479208) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223433) (lf 1130485978969063432) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368015970476) (lf 8560172032700990390284) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7748434236364146507923) (lf 900814494413422636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9298239971626505338924) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034163414) (lf 882787994900324374) (lf 15034163414) (lf 15034163414)) (node (lf 13724936101522781798452) (lf 8560172037099036901396) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 990878240020267148) (lf 1335380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592287) (lf 7896125296833490157620) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 140751448268880) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358904033) (lf 1153040262869221412) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 31338833174565) (lf 10603724830) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013061) (lf 1144031961552699456) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908967) (lf 8560036922513145774088) (lf 1908967) (lf 1908967)) (node (lf 3277113) (lf 8560262142076933308496) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548871) (lf 3277117) (lf 1153040265822011472) (lf 548871)) (node (lf 7046766631) (lf 9298077834343338311710) (lf 7046766631) (lf 7046766631)) (node (lf 128106595131529) (lf 16107044928) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023655) (lf 7969822176946659196936) (lf 2023655) (lf 2023655))) (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 9372026945722454507560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 1130504670667014152) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 9002947933666353479692) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704687637) (lf 1008900885470511148) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 810743594733699118) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 1130533258909286422) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 9002947938064399990804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12819095703) (lf 1080981565829988419) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 12080283700) (lf 4228243487) (lf 4228243487)) (node (lf 15101305049) (lf 1130537661385048152) (lf 15101305049) (lf 15101305049)) (node (lf 1157564759124345056) (lf 1153052357497307172) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 2483101701) (lf 3539273) (lf 1153056759033544792) (lf 2483101701)) (node (lf 128104447402149) (lf 7895981175048344272936) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132727140421) (lf 9298239987019668127816) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789159081) (lf 1153035862943596552) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834153) (lf 7379508371979579588652) (lf 7583834153) (lf 7583834153)) (node (lf 64327135158341) (lf 1130493675819008012) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040911023) (lf 7969669057857863204878) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 98966985769012) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 963865983540789294) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 8707691947592964833302) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351843) (lf 1144052854756982908) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 12214337590) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 140754334629998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490059) (lf 1153049059096592422) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 98967321215016) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 15033172052) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 7969633027961332547596) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 96217938911371) (lf 900805692213452828) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 963864884029161516) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996333166656897046) (lf 738675560569667598) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303419363537) (lf 7969822180245194080270) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972877321) (lf 117658683621440) (lf 5972877321) (lf 5972877321)) (node (lf 1007679) (lf 11677630510) (lf 1007679) (lf 1007679)) (node (lf 16980386013) (lf 1130517868027969592) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 1153052356557783062) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 918820091528314908) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 117659958689846) (lf 1892567) (lf 1892567)) (node (lf 7047258149) (lf 7674485120582419595272) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 1153035866164822072) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1237127) (lf 3228003) (lf 1237127) (lf 1237127)) (node (lf 129753983303820) (lf 109962437656616) (lf 129753983303820) (lf 129753983303820)) (node (lf 1958091) (lf 138553498501216) (lf 1958091) (lf 1958091)) (node (lf 132507057823917) (lf 8781388846397831544844) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663565) (lf 1134996726899245086) (lf 663565) (lf 663565)) (node (lf 1098977826827436180) (lf 11543412780) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 1130504671472320532) (lf 1777753) (lf 1777753)) (node (lf 16309182643) (lf 7674521155976508391444) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 13422362691) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 9297978767246163886132) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 1130534361507938372) (lf 1827031) (lf 1827031)) (node (lf 69826975227999) (lf 1153029267752779812) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 127005338443943) (lf 9371756724247253647390) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593320968) (lf 13690830912) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 8560262135479863541828) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1153049061915164752) (lf 1204357)) (node (lf 3825541157) (lf 8855401012569777553438) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443753096) (lf 17046683712) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 9076626821371245559816) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 80396297311661228071944203) (lf 3195253) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 385069) (lf 6641611587432091074604) (lf 385069) (lf 385069)) (node (lf 16175079633) (lf 972852292208517128) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 8781623033578455236620) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 11543085091) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 8264952088618760306734) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 140747891458070) (lf 778323) (lf 778323)) (node (lf 134706416615604) (lf 1153049057888632852) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 8191210140077751713934) (lf 1080987063388209219) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 131953475846196) (lf 12819292319) (lf 12819292319)) (node (lf 15101272273) (lf 1130534363923857512) (lf 15101272273) (lf 15101272273)) (node (lf 3187075) (lf 9076626837863919976486) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 9076897092324469669996) (lf 2483200005)) (node (lf 101716168319113) (lf 6715398561528040243240) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625468997) (lf 13690896460) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992019110232232) (lf 1153040260990173192) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 8855247897879028072492) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 1130504670935449612) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 7231862345302922264590) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 12080021539) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511056563710617616424) (lf 1135002771931004974) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810525) (lf 1130504672680280102) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 7969876227838769135638) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1351717) (lf 7379454319987958022172) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 8855337975369133785142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 5460866824533992112136) (lf 1876131) (lf 1876131)) (node (lf 3358995) (lf 1153055656166457382) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 100066832859176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 16912449620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 7674512144379207122956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 10469531676) (lf 10671480967) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 1135001672419377196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1130511268139532302) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419314385) (lf 7969930266636251168782) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5973155861) (lf 131952334995520) (lf 5973155861) (lf 5973155861)) (node (lf 1564827) (lf 117659421818926) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1130534360702631992) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 8560036937906308562980) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412526040113757855906) (lf 8855446047466539712540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1152999579059339272) (lf 7852564549) (lf 7852564549)) (node (lf 3408159) (lf 9076770962947600744504) (lf 3408159) (lf 3408159)))) (node (node (node (lf 73733) (lf 3178857) (lf 73733) (lf 73733)) (node (lf 3154468903) (lf 8855355982071061905448) (lf 3154468903) (lf 3154468903)) (node (lf 1958031) (lf 9372081028500401651824) (lf 1958031) (lf 1958031)) (node (lf 139104127590605) (lf 7674674273965792755724) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 82814444134824463330082835) (lf 92369916002344) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 117659287601196) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 1130531059751780372) (lf 5973401673) (lf 5973401673)) (node (lf 68727329415221) (lf 1153012774004375572) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10478020865789331144716) (lf 963882476215304259) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 1008905279020466228) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 972891879123910736) (lf 1826975) (lf 1826975)) (node (lf 141304358953199) (lf 8781587017975575740452) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005338427527) (lf 8855256897381701435422) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495625) (lf 688192) (lf 13490495625) (lf 13490495625)) (node (lf 7986815079) (lf 8560027915313891016712) (lf 7986815079) (lf 7986815079)) (node (lf 3391797) (lf 8707908145663846449220) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1153055658985029712) (lf 1335431)) (node (lf 57728185999397) (lf 138549069316126) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679563) (lf 8855355999663247949896) (lf 1679563) (lf 1679563)) (node (lf 13282128667113555558440) (lf 8560172030501967134728) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3228023) (lf 11476787339) (lf 11476787339)) (node (lf 7583834159) (lf 7527055302971760164908) (lf 7583834159) (lf 7583834159)) (node (lf 1080987069898653896) (lf 1130533257969762312) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 1153052355886694412) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966516703378) (lf 95668450885678) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076626847213796245654) (lf 819750793988456494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 6789140491931134230550) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15033680028) (lf 16107462768) (lf 15033680028) (lf 15033680028)) (node (lf 17114325151) (lf 139650057355316) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1130534364192292972) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 7969930279830390702118) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 8264925063722461151272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827885064449117683724) (lf 8855446073854818779212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176133265261412394) (lf 9076861008551869251592) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 819749694476828716) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 1130522263121756172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211049) (lf 8781388847497343172622) (lf 7584211049) (lf 7584211049))) (node (node (lf 963857191810515078) (lf 100066497396790) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416630952) (lf 109962840309806) (lf 12416630952) (lf 12416630952)) (node (lf 6510321693) (lf 1044926383417786406) (lf 6510321693) (lf 6510321693)) (node (lf 1112522164304265398) (lf 8707800033984021921814) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88255274414894044026257412) (lf 94568469331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112163609419908) (lf 7896125297933001785398) (lf 112163609419908) (lf 112163609419908)) (node (lf 1990891) (lf 7969624018563054534664) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 8707746009480191049784) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 963862685005905960) (lf 7315234829) (lf 7315234829)) (node (lf 8707854107422429315212) (lf 123159664394326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 7674521151578461880332) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1006739465) (lf 89620801388574) (lf 1006739465) (lf 1006739465)) (node (lf 134702322573461) (lf 8265042159511796252716) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564384919) (lf 1130533258372415502) (lf 14564384919) (lf 14564384919)) (node (lf 1153054011731804368) (lf 1153035863346249742) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1261056277933637652) (lf 138549404860480) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 2056371) (lf 9298167915131978907694) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 140754334187576) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719085) (lf 7674674287159932289060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1368103) (lf 92369580261406) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 109956800512064) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 7969660047360073564168) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 1153052358839484472) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261111943) (lf 3342697) (lf 110512261111943) (lf 110512261111943)) (node (lf 61026049810471) (lf 1134999473396285480) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 1130480481410842632) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 1153022669072302092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9298167914032467279916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 1130493676490096662) (lf 6510288969) (lf 6510288969)) (node (lf 68727329169461) (lf 9076626827968315326484) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10537312397) (lf 117653516222531) (lf 10537312397) (lf 10537312397)) (node (lf 1564735) (lf 1144013269854847028) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1130534362313244752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 8560262117887677497380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322024707295297670) (lf 963857187447767070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638143177) (lf 1080981565829988416) (lf 15638143177) (lf 15638143177)) (node (lf 7986798631) (lf 6789149491433807593480) (lf 7986798631) (lf 7986798631)) (node (lf 3424567) (lf 9076861041537218084932) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 729663413244969092) (lf 3293509) (lf 9076861052532334362712) (lf 729663413244969092)) (node (lf 7046766601) (lf 774711499179786280) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 117661166649416) (lf 1663115) (lf 1663115)) (node (lf 132506789404841) (lf 8560226073697495678984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42333143932939) (lf 3449251) (lf 42333143932939) (lf 42333143932939)) (node (lf 532525) (lf 8855220876281263800364) (lf 532525) (lf 532525)) (node (lf 14430134419) (lf 140747891343368) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 7674512145478718750734) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691175955) (lf 11677491246) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 1130522264732368932) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 7231952421693516349462) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 614467) (lf 100061195796534) (lf 614467) (lf 614467)) (node (lf 843843) (lf 140754334613612) (lf 843843) (lf 843843)) (node (lf 3449251) (lf 8560262118987189125158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468488) (lf 6715425583125804515368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 139651667968076) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1153056753664835592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 774704902311346204) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 8264961094718503436332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 1130537656284774412) (lf 48934106587159) (lf 48934106587159)) (node (lf 7584161873) (lf 7674593210272011567118) (lf 7584161873) (lf 7584161873))) (node (node (lf 1543675913) (lf 109962102112320) (lf 1543675913) (lf 1543675913)) (node (lf 499739) (lf 112161863598126) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 1130537658029604902) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 1153040261929697302) (lf 1024123) (lf 1024123))) (node (node (lf 99517145063557) (lf 98966515908636) (lf 99517145063557) (lf 99517145063557)) (node (lf 1761481) (lf 1080963973643927606) (lf 1761481) (lf 1761481)) (node (lf 1876069) (lf 5534662808028219293704) (lf 1876069) (lf 1876069)) (node (lf 3522841) (lf 8707800052675719594040) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 1144006672785080360) (lf 130303739125901) (lf 130303739125901)) (node (lf 1827025) (lf 9372026971011221946454) (lf 1827025) (lf 1827025)) (node (lf 139104127639725) (lf 7231862344203410636812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435940873) (lf 1080953531370700830) (lf 5435940873) (lf 5435940873)) (node (lf 134702322458773) (lf 8855355984270085161004) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577716439) (lf 140754333843470) (lf 16577716439) (lf 16577716439)) (node (lf 16443662547) (lf 1153051256509267982) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 918844286085726280) (lf 253979) (lf 253979)) (node (lf 1126004372394033306) (lf 9372080992216517935150) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101321431) (lf 972885279906660420) (lf 15101321431) (lf 15101321431)) (node (lf 1153060609606975708) (lf 1153022670682914852) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88859811120682653817520134) (lf 94568603549726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 112155823800384) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 6789077433839769534472) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 8781587035567761784900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900812293645844612) (lf 3244397) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 123156577386536) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 738675560167014408) (lf 7583965257) (lf 7583965257)) (node (lf 9298226494919463764140) (lf 1153029266142167052) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 918828892922937388) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 9372026947921477763116) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564376776) (lf 1130511268676403222) (lf 14564376776) (lf 14564376776)) (node (lf 13724936101522781667380) (lf 1153029266679037972) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1302559) (lf 688195) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 8855355988668131672116) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401323098192) (lf 140754334384208) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224686305) (lf 8707908128071660404772) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 22542605918217) (lf 1134993975837982750) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 1080987063388209216) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 8707610875103090622472) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 8707836094666878156880) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p30784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448c0f9862f048a19b413251af8baa01041f691ad889a0ee2220c44b088214b28c6c5d9231946ae26d852ca353037475890c71ed245c40a38f1909c60c140c28138a34f159c29651a589663dc22c0c5810a010eae014839d01c639841d583ad084212b48a58eeca18f17ec1fb90c6a29700f406e914b1d61468e0bb803d017146860f18734861b1b841af430986120c341af519f82ee0b74386519d901222728cdc8a310ca169a8ccc1a903e91e5e3cb881e912b228444a51978bfa0fb48cac5d90c59464e0a38f68a2f317648bc51919ede11bc758518f8342013c880c5f7220146361f68628a3170c0c0fa5189873a00a41d65187a2b219da8c2c6dd0eae1c228c1c5d9077546062718f18a2ff00a48ab5179808a45e28bec5ff219945ee45488570aed45e620183baa2ef1b147ba517584e207728b9c1471e3145c60a88f56a2df05dc01e90dca2db07748a3d1470fd945ae0058015022945a62c88502a2cf0534776516580ce051478c5163801600548b0c2dd02314576005801522b9457e2c88f7489a7170430b44cf89a6133c296515d82ee04528adc27303b945662db8708a2af0e742e784ab075943c61f790f0a2ab11bc7b75153895a0eb28a8c503077e13f28a7c5e30809453601e914b82ee44128a4c2f3225d451e40488770c2545160c4911aa287016404051418c0e0c6602e83cc862f0c5c1a58318a27f00d4889513d8bae18b2870c19f21c144ee38482b70d0144be0d0912ea27300e402e8080a26f04ec007807ca26b135c1e65133801e002c09a5131801604da897c5f100aa077a896c40d010541ee034907a8ee315b434b8770a10b0e5484243ff87fe1764314512b86ce0d841b18ab2827b00d403d8013017504e609e801502710c9e19387128e4317bc2e186db0c2221bc45088950e4144a60d3803f03991c4e1968b728e1b03c408946818e2616b4386467d8d0216ac33e51278bce0752892c30f060a08e2891c091016d44862f1870aa23f04ac07b82e7066907de1c7839303ed44761c68310a23703c409b51198b5216ac35541b3833e00ac12c81b2a22f03c408c511581220352889c091017544460788091003d1ce63a387450f091cd639a85b30e71443e0d4910d8c1207da45bc2f7116e1fde44f87f6a21718043b78732a21316b41de51078bce0ef2123c26504d6091c05c5105812202e2447c8a3111d440e0d58247003d440617781dea1ff005c2de50fd8fbe22464448890a1f706a430285bca1f3185487bc1dd21eb204c4374cf39aa20b0c67950f3896a22ac41ec89f1079101620290f180760eea877c5bd0e921b8c29648a7880618a20dbc19f20ea06da3cec8a70f3a215c2bc50ed86ca0e6a875c39d075543a60cf81b2a1cf016403e47518e7e1d42871c74921c543961ce85c507a60eaa871c6df0a59438616185c7005e06d286fc5c507ae185a86ec0f1022902fe2b883970ee902f605e800d017d436e0af83830242060286cc3710c9e1d52284c85d10be204221dc639022d10de21b85090875435e26487618f3e1f4208dc54b0ec1045e3a2875f0ec21b742ee85bc810b045c007811a8107021400580828f2701141db479180121e4c3c8443d812a10f405d50d58af61db4869c8b110a91eee44f87baa1a30e543bb50cf8bb20ed2866c1a9060208ac0fa50cb8d6e17b430c50c98b8e06ca863c4d5079909ee04b827b01a94316391859b0c2d430e2eb862aa14306642a48192800f001c00090a0a1830aec1af50bf8bfa0f3285ec2b3062542e60c290b901a942ee0228118a173006409b50b78b2206620bec16502f915fe2bf89c9216b02944db50b381e204ea3bbc7470eed42c62d483bd090a0eea449c24504c5220e45088828f2f1e5c449445f88b6117c857c4dd0a5942b62f38047077142ae429881ea153061409a801901a91f6e45187daa14f1b7439b50a589ae0fc41e650a381e60d7a3f1c04305be04623cdc79b0fc502660b58098a143171430b906f0759427e1638b86a137151420b848708a1422e231909a8f9b422c3e6509d8d060a1a84dc461050d42663a381f70c0a18243bb50978c1207d284ac1a903ed424e07b8134a12303c409a508f8d5242360698286a11722cc42a508981a6421e1228286a0ef41dc2bd50858e8e15b43548774a10706a430581f68f6b22243da487f913221fa840c54508a141fe3a28760a0fb228c40c507b8c1607d241fc8b3107d41e63e18856a0ef40f442b484590be2112421c77918191e7e3cf8842a0eb207c42987e0a0e7152c22b47c98b4e1f2440b5071800e00042e283ab0c2e41be40c88a310e141b631c8678a0d71fc444f88aaa0d3091414146318b521cca317c62f0b5218c2833c7a11159413e1b7904ea0cb0c6c831c353051541860d581ad06bd417e1228266a0bb106c296505b8e8a19d43b150458e7e411282cd0470735415e40687c391521f0a82ac1b904c51fbe45487eea0a7126c264505185a2412a827c5430c961d52826c2b3209709141af504982ba150c0b95047a07a2032822c5430ea5410e2f183ba90c71f64409c8a10fc91e8e3d188128f1f1e3c43185a6a0830e543c1503f81e2007a81ec8a9114d40ee405903991661f3281bc8b90fab217c3ea48b1916622c23e4c8a110c51e863d087c88aff02840518ae08afb057c2ab837d030114162bf85050af9) (ReplayFast.packedGroup 6 0x474c076812902fe42da8fbc1f5040e01341fc840500ba17c425e83cd0c063dbc8fac6b70c2547ce01d83ef010147c634d86d6a2a700c48a950f9840e43e28f7c5ef22f645228f6c3f909aa45028f5c6390ced47a60bf8198a3cb07e403d5161a2c23dc28efc089018946b62ef91aca09b0e3482651d590be20128dbc0f1236d47361608118a387016c1148864a38320243f6476f8ede1cd21d5c21d07554436105910ca37b0e4c0cc51b7861e04ea8d9c03721cd101602681f50b7e171420250f7840e0684865827321ed46c620b8454a357013401d919d80ae01f2862c601218943e60d082730d6e43e28c5d0f50c29461601890df20de454a8c0c20b220245ee87a8616a12f06a4187909690cb06a44325173896a45c642b883b915220ea8a9c39d0b8a454a8b3d0e30a5a03e42515165834209e40ee43ad873a0eb289ac1a103bd44360d085f1237943163b787309bd701940d4830f2219207e2ee9184809b37ac0fa821f103e0f8c89a84bd22e2459c02691731e96051c78c806709c63dcc0a68eed218a0bac8b250c58be206840ef87ed101221dc44e90c4a2e7457c8b95167a2e237ac40f81f50c1a08ec03481471e320c040a68eed22cb42440c291b2a26b07d46f5881f07c6087c8b89167009a051c78c915f1e9617c489a87ed101221dc0a68eed01e2437c30b8f610b863dc416e90baa2bf06a48af513583ea17c40d0821f03ba44d48b25167a2e207d46f5881f0c1a08ec03481471e320c048599166a2eb032c00f51719bd645c440f515b8342456a026c04f009a06a47a5507b83520c0c83d481f903e3da2026c04f009a3d2c78c915f860241ea89ac5f122e943562e285ed0d6e18527b5d17b10752196304918a903f457c8a844078d5243421d5c6bb0c2907d61d583cf080e07d46f5805d1ed608d48ee8eed232e3d841ce85fd103e475404041f583ea08147b583ab079e219478c8067226a3da41ec8f610bb24352432c86503ea0bcc8c08f7289bf137c8d551938fda169c404886c9117019c89a486587563dac44585d91ec20f647b483cf10ca0f2427f486587563dac44585d91ec20f647b4839d0baa3db42eb8f710b7e07d402781a10bfa0f3c68e8d1b079a431c2b384cb1ee617dc36d81df0fce228c43285a7236218cc29684671edd222e1d583cf11163da41ec8f6121ab43548b3516388da14b2445c1f50342013c8c98f730bee077c3f388a310ca0eac1e78f6b0bfa18a4203888b00ce3c6409f8eed22c645e47b88f610db6173c1ce91e4911707d40d0804f23263dcc2fb81df0fda202444583ab079e3dac2fe86290d5a347468d83cd0ace132c8d8852d08d2119c7588f6f04e247328c9c3ab079e3dac2fe91911e3246068c09192a323019c27183cca3030eac1e7888789aa13fa0facf4b080e3dac2fe83ab079e08ac89e8f7100d206a40fa83031ee61b6c17581f304da0f3425e862f0c5a1ab434d85d51ede3db42f986330d1a221c44c88970e4545961399190880f3d5c203805d22ca3da40a791df006e3bb28b2cf6b080e017489a8f1907560f3c8e08f56a1ab01141dd44079eae37ac8b284071e963d5c6f58f6b0bfa0eac1e783cd097a460486a8f71233a3dcc8638f6907b23d8411b9196a33b082402785f7233943561d583cf1ed617f420385d7046e18b284fc55521a9101e1d583cf1ed617f403491b7080e08b431685d72386477484f51c39ed60eac1e78f57226a470a8dbcdeb1ed601a48db8f56a39b473434651e782da064a8f2c5a7239b3dd436286c9239921f6451887ca3c7105c29651e18b9e12cc38051a59132221a866c2570b9610c48da481f87560f3c7b5862f0d5a18b42df85d51eda095c21891a5103e214c44086550c6643328efc3ab079e01f28eec0370101476e34691d98fda202444551a58bb23d842df91a500620eba8ebc185026d475601a8e60a3a7471c77651d181b2452c73051cf807601f23ffc8b30ffe0d221d5c3ab00c63ac402e80dd1bd546362fe918c880b10147b051cd9ede18cc7b65175834208148ba51cb8ac216528d2c5d90bae46947b051bf83f2020a1d5cf6b075637ac1fd91af07f63d5c8e591351ed246fc03e51cb9e323d5c1fd91c1a38201f284fcf691ec23bb42568f571ee20ba484f51c9835241ea8e1d1c31e31471e01b807ca33b440436d8723233a1fb28e2c4ab1839470e04091c1806e050477651bf806e053c776519f8286467a8d7c2350105467e7769195806e01ea8bbc03500f5452e01a807ca19b45dc7b744078bfe08b4203919487573dac86691b71eae0eac8a58f19226a3da40a68eed007a46bc8cf8f70a35f17242e78f6d235e3d828a5c0dd22963ac28dec2ed03bd46b602091aca3770c1419b51b9882e11c2880c1a12201460617782ed23023dca8dbc14502a23c6489a8f68a36b18cc32a47c98c661f228d4c17701710eae038806d075643360718e6087570eac8d943ed82ee064a1d5d1a91ee643347a585f70342452c78c8185222a09b40ee87e71146206489a8f6907560fb47b051358bfa44d28a5c5fd1a3a346c0a3813f1ed23bb41fb914b079a105c23684cb0a5a46c62c38502a19b038c73085fd236243347ab81511ed244d61fb913487db176402083ed077546c68d891b381ba3ac28d8cf19035217f40a3813f028a3da47768f5707ee00f40bb914b0456)) (q (ReplayFast.packedGroup 6 0x3aec75b914904e622343f4859911413ae62b7838f031d346e13881dc8c333dcc30c8f6f1d55186606d8f731d46013430c8f571d6a346c02e91411a3a17c401d914f1d763adc0408eb905e61ad40fc85c3228e44ba827c22d010541162ec83b89ee703840264f718472020a7b7c05b113d186602686191ed300ec7b2c05d00f93d8e2388417012a02e27a5c2b501f93bb62568eec906f1b14314481b882e114230dc8371035186602e90bf1e963d8c1e98f768b2f186c2cb86189ec321bc3084f5780ba42fa733c571031d399620d80989cbf0e3483240db80b242fc041804d00b2439c01d803503f2003c09d8f5700420f3444f8d1d0bd6036c75a8e411d6e3abc35a88b31cbb41bc73040db83f20bac7ab80db1cca39747338e5f00a644d435a90f51cc13d5e68d80db1cca0f4c72f4f4b87ba0f447b24eed9cc21714018887120fa0eb2758c05304e217c40ee4e618b8a185268ec6030799346e75a83d31d5d22ce21590e49153170c30d48a78bbe0ee2451c60503e522868d2868c913f182c1e6489b81e2447a44cc05f226d22362f890f8875717041d548898be243da43cc5f1230121de007910890db011c883486b80be42a2434c05f2171219e0d4909890bf01948db485d8d664332429c19f2191214639f90d8909b1764453417382ba05ca0c1c15f030506c60cf81b0836b067c0da417582ba05d20b7c15d02dd05c60ae817087530e741d443af873a0eba0c0c15f030107860d081e083b306840ec41dd834207720edc1a103b51dae3a0876a90971cfc82747538e7e1d4a3aac73f0ea91db63a0876c902b0f5c8a947fb902a1fea3ebc8150fad1f2e40a87ca8f7f20543df478d90be1e32419c85f10b9202642f88328f7b217c3de479990121e623d9c8530f651e5642987949063223441847ad911a1eb23d3c89f0f4d1fc644f87f0900322a440047af91521eba3d2c8a90f4920be454882e900722cc40140ef916603ba047c8b3011d1fce45987f286eb22241ba48499112226a41bc899106d002645080088c6f21e431b45a790da169a415c86b0b4d20a643485a6900f219c2d3451390a2144a402c84d0a25200e42485129003212c2894415905210523d9c82b08290dd64038374869320141a447b190060d223d7c801069103be3d780ee8f4f1ecc07747a58f6203ba047c7a5011d1e363d3808e80131e3400447958f2a00223ccc799001107de0d481f69033069c89341b38b9a06ca3b8c7470ee1046e3a2811a8ffb085c87047e580ce429213dc06104f503f60b480fc8dd31d24374424f8356093a3b9c7470ee51dd63a3877483e706a40f941f1835207c20eac1a703a9074e0d381d2839f069c0e741d1834e074231fc74b0c7d1d7e3a2875e8ebb1d143ae475b8e8a1d6a15fc1ad057d07360d381cc831f059c0c747638e8a1d8a3dbc37320891ea60329096880f15b4203432f8c0e46420fac06522f902fe3a380be83bf01a484141298a96416a062c4470771021e1a9834d06250136026812900b2077c8bd8f570f6e0fe47b4814f1dda03c40d48037003e021c0fa83ef1ec217141e783bf236e04ec88d8f7305d605fc0c285ef1d62458430b886f10e6228444487a90ffa03140fa804d0252077c8bd8f570f6e0fe47b4814f1dda01641df91b71ee617bc1e783ef1ec217148a280f1035200dc00f841f22c2185c43888a31032346c68e800122ae467a062c04d006e04a406280d9052a3984197817705821c323dbc04d025245ec7ab860b0352016468d8d1d079a135c26e84e11ed2053c776803701e2007c20f852d0f5705e486e44058db61c020efcf4b03ea081c0fa804d080a0fbc7b083f91ed20f3c7a585f10252461486f8eed10de03c445087e503ea17c40d0804d025201641df87b7026e077c0c280531d6110167a5804d0f563d5c8df81f50be20684026812900b221dc7b4840509ae0f3489b860305d642dc7b7487783ea17c443b846f1ede46ac7b083d721be46144388eed114620648aa800121ed21de0fa85f1009a04a402c8eb110ee3d841eb918523a51eae7a5804d025201648ea9141079a3dcc3018f6f0f563ac403e800f23ad21de0298f7103ea17c40d0827110ee45b28eac12909ae3da40fa8f4b0be2013402c820b00fa00ec01b8f611dda47461eb9184a16f09cc35b914703b51eae0fa820b009a04a402c805304f244043f488990f5601f40078035026e39840bf91de9ee301340fa85c30b8a3dc485b8f60a33f43747b8817922cd45ee114915ea2c308740fa50a789c6181c18290a6a2ab04a4078804d006e455278cc5f1034245ec0ef47b7809a0fbc7b083f91ed20f3c1df81f50be20bac026812900b204ec00780f11dda47948c24129809a3c64094805b0f6e3d5c0a08eed238e1edc7ab8f1902923da41fc804ca16f178c8784f6d8d361b4a43bc04d03ea1aec7b685df21e11ede02687b71ed204a411487ed87f2020a3dbc04d025208a402d919f1e3104a678c8f4b02523da40a18eed03ea015410381291ed217c40d090b71d6209c40ee87ed101221dc3db804d03ea0fbc86f8f60a16f013401b805d03ea17c403e83cf07de3d842e290b6a2ab455c8b050b7a1f245527bac6af0c21213e289834923aa213a3dbc04d00ba4742094c04d00aa01740fa83f923da3dcc1798207225e1fb43f58809111221dc3db91f71eea) (ReplayFast.packedGroup 6 0x410a062c041018940fe2349162a05f17d48ad502b82ee448a76ec4091c6e037476e50298b1e140a808c2d903a53f4e1628fd29fef174c8754fd38ba206d27d4c4190c7d3e0e1e791b69ee701048c14f458bfa3c461fb862c8e1b182c0f944098e1a102402e83f922953a5622383b6881b0fe404044099d2a1c3420684091e21103674a8083081a3f4c0fc822f046a08a47c190291f52171c01587d910263ac476e84631e23039c8084d9b8b1e140244cd0eb20de1852206cd9b1f5210342fa902b08de118476e80e1202110362068f10805700ac12990e8881b1c342068f830ba2174c7b9440d913240a46cd8fa904060c743868233081a3d1418b82ed149d3c4644c90291b363ea4101831d22863d1418b82ed1d6a1f9c3ed8f111f0608cc5274f11913240a46cd8fa904061c348888ff7229e45e48178f11058e40fa888cd9b1f52080c0199111036a43a478882c104a6420c74a5143913240a4445870ca22300c416181b4881b103401c8233228540fe01781b49d6b015417691349133366c7d482030e1a17c41fc9155207e184c43788131d623ad476e805508de3d1481584d704e6076c1758898a07f1c342e285c31ee73fdc8a7902e9d6b17c475881dd1d6a3b726cdc70d07f23dcc1128f831b360b0c7888d9d80b6471a6cdcd9b205208746ce805b00f93dce81f805b23ba3c447b982c7058640bc7c18039203f17940e94f7380b6366c814821d0102367601d80391fee3dcc7c14d9ba07e016c3868d9d1b361034116901f0bfe47747c1913d1e22083c81782c9148d40fe3869111207e40a4206822d0bfe44f281fc70d2222453c7fb82c100b608747b9903f1f053dce2e28033036a1f6c8aa88710b2e184c1e985ed1ee5444602d831d22220ba48e383f90e19444602d903f8072089403d501f846600e402d91909d5f1f6c43886149d5b1b4c1ee8ad8852300cc2e38eaf075a205c83e881310e2077414886148e1b407c3868021007600e401b80351fee3e0c7888e95095a094c75691bf04a646dc8d580d91db93abe10983d7236d3ab61e783fb236e084c814470d8e1a407c7568edd1d5e07e48544eaf80b23abc7d490e7079e0fbc1fd83f51fee40a480885c50be21afc30a876f10e23a5483e8091213220547c18f11034e40fa757c05900fa06a402c83cf07de0fec1fa8ff72052404435f859710e241f440a86191e22444474a4ead8e1a016480f80c121ce0f3c1f783fb07ea3fdc81490110b8a3abc35f8fa922f63f4c10e859710e241f43ed88151e2203c403d82251d59455635f86b71ee74584808470da3023a5401a805d0e1a40a41fd807c8e1b017438691811d2a00d47b98fa900fa3abe1e78eae9ee701747a291811d2a00d480f919f00f51c368c08e95006a015c03d91811d2a3d1480f81f922aa3e0c8d491d51f5208a4116902903520f3c0488057006a0fbc7b98ff7213217b48158cc704fe1c328eac3cf22aa3e0c0fc83ef07f63fdc8148f730be242628d4d1811d2a015c8a548378bf220da75ac2731d6945561179154a3033d1480f80d91dba46a48c051d3807201f28c0c0572301473601c826aa36f174c8749075075946ae1e890f6a353039c1fa9010a33f08a48aa51918bfe176c8c2d19903e6074c82681d0a30301f401b81431e2145f62f381d0a2db0fec0414eaf87de0fd4757516188c240aa8aac1491fa5451601c807aa1ef118c8084a4d863a0c5c1768a4ca13300cc2e3861510e241f43ed90eb21d21084128913e9ee70fd480886b51d6b11bc8154eafa0223fdc1038e9b1db93ab67c18ea3806647340da4e9b8be2426272ec30103be1eac8e447f58be208340ee44598fea0bda229c4530a321162720c66d0da5331e13f86052129228e13f88a28f57078c06981388edf397430c470d803e035415c838f0629097e25086e501f9036e02680db0ede3dcc02d825f1d460fe4759870d00f600dc0a18e9a8e1b08a48aa425f87f63ad41fc917b1d5a0fbc757805b1d66097c6648cc700b60f3c0fc807901ce1afc720859710e241f440a8e9b01e245140bb90f702761c343d5830705c545560a48eac9d6f1b6c8ab87231092207212fd1951d6d024e12f863d0125454e2bc880110ad44de22683bca24f1afc2cb511f8c1207ca886c17705d14426391884910e5441e45a876ca1f309342de451f8a3e149423850f7882e107c8d441f783ee43623d5c7ab22cd43d68378596a1c321c430850dd84ea1a3286cc56f031d024e049824ea12f2054755d06f0c211dbe06d804d0ede3dcc75583cf07f601741f78eb51d5e17c410386bf212e3982866c5730331432602e807aa18b10a487250b9882e113a85bc39106bd42a602c807a8eb7151c3ad50a58bbe19da17fc2ff0275425e438907d0c3245dc7204ebb80aa44323b7c0db07f61dba75bc14f1d351dbe026876f01c23ad23b7c0db009a425c0fc83cf07de03847558eaf00aa22242e28eb723de3c6475d82eb0ede3af284bc0db212e013284cc5c50d7e185443788131d61425e11c807700f207e41fc83ef01c23a8c7558eb31d5e17c48e88e9b01e242cc1988118a10705dc04250658dba431282dc6e309453dbe2a2844e81b73dbc06d48b38d361b52450c5c30c2d186601688b281b73d5c06d45998b9e0eb206dcf7301b63aac30c8eb5009a3a8c35f805d040e17c402a91411a3a))) (q (q (ReplayFast.packedGroup 6 0x18cc34653418ade4d020eac5e103a94d4e2f19308a2fb011c8be489f8a9e1d7a40cc069113d19be02388188cbb1d140b287630cde1974296849d0b794d461c59039116215749a581810e2a047427240a78a82029a9a7d0ad235a098a9a6c593092d4d2e1c5876aa69314ec082837302e544760f1911ca41715649055347882e121c23853458a8a12542ca5285876a153494253438aba40e4458818105e21daa989c54126254d061c980d3031d4cfe296860709b60f3299ec5550af14cee99d85bd0e920adc825533b83ce1a5483453398f16421299bc5530a6e15e265accb7196a14b299ac1331d714cce2a284870b29435e86b8180a66311c428c8594a65f156c0918180a65b13b428250d38af2434c3b5532b89d2414a902c38d24094ca62b883970ee54c9e34b80bea64b0d4c991c1b904c9488e14182870122488a907d20f05c54c862a18174a63f105c2438454a63b05d43e588af0ea94c6e2478594a633011491c53178cea046a98ac48923614c4e0518174a623043c881530f83720902733c3971ccd075601f826103a9112621f84490a594c36111886485f7177495e42f985f60d0c17c47f5809e1fd2985c5c51d5645fa96fc3f525bd3a8e3ed8ea2a61301141de4f758b823dd2983c5d921e14c1602c90b2a607048c09289f0a60328ec14a8a5ca5ff135439a51878bba461a97ec75725f716343c052f9859206d297bc4b325eb0b24521518ba3160772979c2ed1e313bb61eb8eeca5e317141eb888ca0eb174c83a52ef862a077a83ac03320e94bb601985d321d10d3e031834ea0eb43ac83a90e8a5d711bc14052e9834e00fc00f51378bbe010489b52e790e2165a967c4212577171487551e187d24aea83bc3e91a4134de83b87549a4311148564c93807e4b9a641c5d5259d31fe6418c7f1925344e397831a8f2f1e5c8f04c83990634dc0ff8d209907083410c8d1298ff320c1008c7ea5cf178413081d0a5cb00dc08a52e3823e1e42431c86321d14b861ac816502d602e405e803f04c94b7e01a807ea5bb05a40b581a900d2007a96dc55d03054b662e0820d0c294b5e2a183730ea94b5681d839a8e1b01a43864a9185e62a42969c16502ce065295ac0330ba64b4c01544018bbe00ec20092b4a5a741d487552d18fb621c430952cf8d9218aa966c69b05050d3e1ac834f02d6059c06a92cb88de0a0a964c2c514394b1e2ff862aa58b098c33e52c390c60772960c2270c554afe2db867ea2c7084c8b152bd8c7243ea95dc5df25694ae62f78616a56f177c1fe92b5888a0ee2959c2ef147d100e201862ca56310c41ed90ea9103220485590eaa55f05940b38192a55b135418a52aba3b60772954c16b02ce0352953c37d07353abe1098eaf10a5461630580692309073e16d81ce814f029c0ba52a58cb219942de52a38a6a41643aa52a186f20bd41cd87f7101d4a7e0d581a905014a7629b906aa53704b4098801ea533092c14352978cc6195c2de52958e0a1c1c2de52938aa615545fe52918b6616a4387528f8a6e49f2946c417250a113a945c53724fa41e42bc5289a0f215ea943c17d2086114a942c5e320860eec941c0b102f91486292852109c94a063e68578a4ff12248dc527d86de02840ba527b872e1e2293cc3d507a638ca93bcfe51c360f847fa527583c60a12939c5a90b6219fc369521f893613ac25c4f7f8a9e41fa7a8cdf11efe08347a842898d520a16144834d05092146299921f10a149c60f18316a4df438c251526d8efa499e34c9266a4d7078c0438282a4d31e8c2895267872a1dd2932c49f01f9494e28b84e49157494c4555263871615743b65261883e026292fc5e103a147de2ee91f70cf5497629f8754a4b703d482d52598182427292bc53f10a14956341876ca4a720f425c52518d024092927c7270e5a4936333865b0b79492e1bf876aa4930db437b8752908b2114264524783720ad417052458a8e158c3bd839120fe1dcc3ba865f2461490e0dc82e0a4831a143b6523f8a42115291ec6811f9948ee8238752a473177c1dd41e983d20c4291bc52508a948d62a3875e859f0db41678752a4671fdc3e8522d8a8e48b2918c601022d48be458876ca45b1dfc910522b84c617840e9522986e6150c3208754a44f06e41715225878e16f2911c061003d4886335907ea43f22b44198574a43b0b74340521b80ce424290cd0370305485e871870ea42b190413352138e3e316a835c10302e50b3e83582cea4230b9c907c35304c9483661284f51895482e38f876a8f8f10d441887c6908b211445c5209901222b2903c043039948160f182808057174c0155203807207427abc3fb1ead48060198fd320ea455a427c49b109d47fe07982bea3df47bc0ea4cc780c2331a8fec6bf0c2916662598598a3f7179c1fe80c49147018445151f9858206d28fbc5b70e1d47be05a8084a3cb00fc0e851df858606c2751c5d31d45475e11381d2a3ab1b8415f51858bce011c8c251bf83e641348cc51ab80ca0c048cc51a98086179416f81d2a33f01041db519187d60eea8c0c5e30779458e2e3802aa2c34544207515b81ea128a2d5c5b70b561c3a8aac5c70bda1adc757802aa29f088c8af51438bce011c1dd511188b643de26884cb0a593a560208e948f570efc3d54edd84f21fd271bc3e9018910262048e371dba03a487b5043808a) (ReplayFast.packedGroup 6 0x50e609f8cf4a86f38040fd8df4a63b0dcc2a1931c9653050c6ed46218c422ca2a1ad3b121b150ce643821d192950c630f85bca85f17ec3bb542d86a6098aa15c35f0a520262a14c057284a01eaa13c5fb0e65509600680d4870f156c1c5920b024e4f520c1c3870305508e169835e8f4322b43d09348a8433e4470082151ea9507e0e2811105c150767e88f3f028a38ba5ecc07317b1506e02c813aa83300d41315037848a0a0483480c10d0640dc96d5417838e483aa0ac00f0275504e0f68282a82300dc17441838d0a060c81bd03724c507a609781e8a81f1fcc3dc5407a80e0aac632540d89ea056aa05d13321515026122908ca0970e4c82553598cce4d62a03d3fb280b0914a01c199211b0e4c8465401815e098a829c4eb20a54ffe09082f6a7fb0d4c17053fb852a2d529fcc4f5188d4f9e2b383910e5e4f9a9fbc39127913d862ae90da8e331c6438e878f1ec14fd605a854d23614fce1bc832307354fc687e8700a7df15c41cb8866a7db123404153eb86a60b9a9f4c72f0eed4f9e34b8776a7cb0914335876305b60992846c69b21194f8e2b38818a7c319b413553df849a273a9cdc4072736182414153dd837e0b82352c3950d4a0a0c304938a998f0e542de93ad0d4a0a2a433c867198e4e2a9e4c69727914f6e3bc9084823719a408d537d86ca4c4a961c055258522ee9be88baa7b31a649c853d7a6964f5681b8180a7a315bc34d93d0a7a7145c2928456a7a3034c93f53cf835a18729a1c37f26854966931925925b54f362188fb08a2b145491f53a38d524e8a9e5c56724fd060e2ae8182a6872294457934326f94e7e05a939ea79315b43ba53b1819e4ec29e3c1b90c821bac907533fa4fe105c067933ea78b150c3aa53c3a07a1d528bac0d122e94f060b482b520954ef62a18373277a05ca9d6c0cd27594efe15a810f05ca097c384528382224a0a9bdc0c3070e4dea3fdc7fb115d4ef683387b68927124c72053bb8e120b8a9b0c25b26c14ee62758c46a76f1c2417253b5821e044400f539182ca15b420b854d27214ece251852ca763032400f48679bd6219c0308e66998f331c4338065031d2d4e155829516a50d661a9835921f14ebe1a982e2a75b031c00f53ab856e1ba23cbc7970b314ea61918abea7470e5484449cf883a18fa30ec2b5003d03de5c68c69139e18749d180f7274f2b241478b2881ef066434c938b01a60efc9a0828500ce429c07b91bb10be088c17353a5853a29629d1cc69171a273c30e9380a73f15340be53838f760562396c72d27054e760f280cd05094e6e141910f050d4e463a390d10a5a181c37184db0e6d43e683090f906bd2a7614a829f15394e0614f8af4a21f01848cc4a29854a0a7c514461da70218748878198a49f1a5c2b68391249e1dda887d3910d921a5c2b6894b072e1ddc9cd924f066e06e40cd910f1cce0efc1e190a701ee42cc173510f8192033c88793a2a73715b434b83970eee1d1c9cf939ca7231a5c24690850dae2ca431386218526296230ed3811296123434b86d30c42189c30e81990ada1d1c0b3839727214e069c081990d2e15b43a38397264e1ddc36493a521b20c148dd83bf0786429c0dc939aa74b4abc83080c9019e034c51b83310372443c0cd93a3847601e400f93a1856a043c40f82e6a73f4abc83086670cb641a4066933b10c94e761ca9086a737226c09d5399856e0d7a0c1c0c303054e5e2d685a90e6d4e4e15b82e6a6cb4d9417353818d2e4e0431086270c3a4e4c0cc539586be418412485bca72715b43a38167072e41849c8c2d10eee09242de8727066d4e3e96a90daa71b01041de4bc9803204ea51bc2a5052a28da4e7c9cf0f162f22828c6e30b792f265ff908505322ca253ec0571ccd273e9c68af30c820d9c18e8747052a0aac53e8b5306620e545e4905106f2026c1cd880d0f8640f499087550a7e273a828c245255e41441314c37816a066a4e7cc37016a273a9c6d38d15e5025e04b824e95e70aac14f8af285a30994168835ea71b0a541558a7d16a606e4995538b8ae20e5c3bb53898e022244414538782ee0b9a9c2c6a50b7929f615282ab14f94e0e39385bca70312343694fa984923ea29bfc37920b14df63d1839aa6f7156c0c15379890a46c29bbc0b504cd4dd605a905ea6e70e3c1af5371849218fa9b7c1b9264a0b9a92ec64924b94db60e08240a6d7092c902527d8a8649f29b4c6910da14d9e425854320ce49f29b2c35304d14d8e1698268a6c305dc170535f8d1e1a4c2de535d891a1b5a9adc56708e14d660e3932b848a0992348c6910d2a16f2943c54d250d47be01e91eea13f1d0484f530b87c64c2a96cc5f125b14a8e1b392a28edf0f4c3b74e9b87a63a6a942c5e3250949061c49240a5f3154c9954f758bda3dd28efc5c3257146de2e892f888071764201506b86d641aa8aac02f23bd3b7610991549a37013c76e42ff806646da07bc0f705fd1e9e0298d1a8e8705843d340ef82c203ba31bc7430c6d1e960b087a48f1b058c3c6408f82c6023a3d9c39f0f6510561cf8414814f0dbc053534b8aba4d2a905c38524154d1e2b09346a6671584999532186e64c8298fc545263d4b7e02e92de9fef00cc7fb41cf8bca073a924c53b249145fe1ec917e8b3300c42cc535780b2446a8c8c0452321475e2ed91d69d63081c758535584ea)) (q (ReplayFast.packedGroup 6 0x18e4a5354c581f214b2a61c5e30e1d53060de8238a863188ca1854bf8bc219da9ecc32105ed1ec6320826a8a17040c1b5815d27b20b2c28587b0a7b30dac08193d920d54fee1b993fa822700f40895415863e505253fc38b14fd52f60f1838d206d52ee0f1838d20d14ea61bf93a8a9730fd403e54b589421ba2950c2af254136eea5a80e701d236eaa5bced701ba389aa5ace8901c6389a950c31f254152ce00c800f0171496681c88b124b10b3e37b853b020e0b3aa58c24501a64812085c10b20ce4922a57c32928b241aaa56c6ef233552ae0d381a90471119623290d8a9431234a5054a9837602cc13554a78b521aaaa52c1250211528e15c8314a943189c36c53e987224fa2a4bc5fd0b790b3637582cca913152c3349314a8eb1de499347f18dba4a4439947b18fe21ec272fc1e31cbd49c63548282916f51d43e2479983c64e1a043c1e3010e49c40c2920482130e1438f88b72415040608081090f310b360d782cca90f176c135410b86d614f40858172a8574d043d49386a82b0de41cd525987164962a03c64104c94feea23906724b94fe61c99486a7b31f143f882caa70b175c3855209801e005403d508f84ce099480fc03f203d31a610982111c111c0e01f803d05c11bfe5e58c690e3e315a2cdc7030b361bfa579ce6f1c0a035c76240f7a80e03dc5794a7d8726423a4a5ca7d04791a7e34f938483df4b6ca0a80ba81ef52240f7819b02ca03dc3a293fb03320e4c830854f280e4824a3487630cc6195c361939d27f24f640be8111021e252a9ecc16502ee4f629fcc39306a6525a9ecc35f05ce092c0df80baa41303dc9fd94890e8a066438287072721459e313824083df501c9fd80f703360664a4481ef02ca1d141c99061113e3dfc2a787050e0e034c9a0856f2922482433d863b08e2459c1df849683df227c38387051efe046c0b28745072641842a792970d22079c30f81ef050a05f489f9113037e08ea9c8c393211a4e1c0f38358a70300dc11b51e582ee479296dc013001602ea904d3410ade105c29684dd22cd46f62ae838b03012f8e1c592da97b34fe46114437886e482492b4ac98d524e4253fc39b20763d82483c69b24fd1fee2b880d32682105c354840708e2121419742f9849602ac732424d817605f207bd407120e03dc1988a7e81ef501c8de824d120e0b043fd87850eca03dc17c8bd88ff7066412693fb280e2bcc06e80e900e62b2414f87fb15ad2b2607480dd15e62f643fdc0d3091a3b5a17cd40727010936a0391bd0332241c12687850f16066c18e93fb0d324e2c38a940727b24d049c3811d03ae4e045648ba317c60be43fd9256a70f034ca15424d920e0cdc0cc819b27f6501c57980d327a2423434d828506a60934114822b0446373c36880d90cfe36ec2ee9386a93f043c93253a5a74a2b22a1ec68301820a12a15c69b0509500e8e4828495c716dc2d88736920f066c4838ae29297007c9d6824b2855241e15993fb280e252c14f8a290332241c88e93dd2805252e1598ac912960a7452c911d27ba0664a01c1e9030a04ac9b5801e95c72b8c5ffd40715e72bcc56482a317fd48ee2ee867895c72b8c1a9940327f52b8ea038ae3237b2bdc14f8c0295c74fec34d91bd03362b8c91d819895c7501c3758ae3053e30029d4c8bb0ed948ee17181a705ca043c08893fb275a4a64142943d003d07bea4d811103dd2b8e56493a9157e2b8c1bc83670a7648ec1cd41ef821e4eb494c828503de007a8ded1bd27f552761259260a93706ac0d48282a91b45d4a465233a4660bd290cd2630716157490c54998b7616bc384549782ca4e6414181e70b7952562f08678a927079c14254918d421a9c2de548f825e04ac00f548781a64d04a43806505015236142929903d6007a9ccc7492731522e01e803f05d15226a038a7f95ea0a7453f5487850e0a043029198a90b0e5c2b8877709c6399a51bc54f1efe28dc31c80bea907399c44d83bf28b9520653e807ca5071534941533fa71615c43a3933ea8ff189c9ae547da32a45dc0be547b8dba18c43845479893e14b29eec11127b94ea69d48ac8a8ef1f44a3ac7bb02ad51ce37580ff243d4896238841d24494796a3891e505c151c617085e505c951be1c78312a8bb019c09d53a7882e1224238868f28b907a61c781e8a6e70acc9b94a9d953a4e9a86bc55b09d6435aa2dc41728b5054e3e887bb02a551b611c824100b64252a35c0f5022920264048438a8d3152c3348762826b006408a405f80be04d2a33c05700f5411e82387b6a8cb15bc93f54638c0e1ccaa30c6090e65517e6fb8de7042e37f2a2ec48908e21a4c2de92a528b7178c227542f8bf250ba9fdd3fb1801516682b839aa57b14f495e5457a22a002c8825455825e04ac88154538a7a0d9495ec10502e50b561a982d504c948c613582df02f928de9949231017d188651b86208a3b0a1c95e828085a31d1416882650a3a0b6c3b1543780e250daa28c11d2681513e0e29400a8330714a0c544d8c0a1aaa9ebc715023a4f5aa25c0a302e151260548098a88f0dcc98954458436087c1028f8ca7074e0c3e8504986e64122a21c66d09121b524e7d24d139e16f286bc49b21ad501ea038c00a7ab0e2c2ae93d524c5510615b8732a87f1d243a585bca87b01949a05037871640daa1dce01040e38ca53ec05914f9) (ReplayFast.packedGroup 6 0x1b743819283082e1534a8286d30cd21e12381c84329da53ec2b987030a9e066406980c9019e4ed40be9113037e4f7412082370566187c84a47038ae6210c381817b0a06304aa88c19909e2034ca7551598bba456433f47038e06444a609cc13272f38740718e80a5a7175c2ed82e2982703a4433c0e71b6d210e23194ed0ae6066c36e87850a9e0664067873925a6062c83080c9276a05f40699397030a0cc40bd850308d24e341e384db03be532c94b81bf2506210c43384f0952311e423e84f31825210e4219005009a40047cb8fff1e6a09541398a90908711e4421847d051e2b4a7cfc205043e3e7aa82c6c92306113aa76c5732a094e362a7816500c642fc81f86d329c603d4007938c9f1714d42988bf08eb31c7c5fc446d9e463f3c1798f8a82f715cc36e848d02f6189c369846908da0efc3ac8785276645823acd2af037e090411d94ed0f0a01143ac8757056e0b9a9b2c04726c9543e6d980e71c0954366da8e210862384aa85c0112a134a543b150d38aaa434aa22d4452a12081c10e8df6aa1351146fe82031c11541e2a5844e85a300440e282d104924a5490842b7856a0ada95fc5ad257d4ece3318669077905ee0bd948a856f0d5c15b93b2a71b153c3358669222605f20bdc57322a205ea172d3cf05ca0b8c0d393b482f74e34246857302f61b4c20785df077a124ca82c19901a62a4a0bdd38d077e0f042368469091a1b742b986c9232e05eaa81c54d089d05ee3c2926f0a9e1d8c00e810f02fa4a549b8817aa71b15cc8a8938caa034234549538d82224a0c24695010da6103c9c6817d0a9e1b742b98784aa0315cc36e846908da0efc00786c924df05943c294ff0a9e49bc3b154ff82ca1e1439c854f0a5953ee0d394fa90cf0a7c14a8866a9fb0ee400885bca4070acc1c88310983f17849014b2189da13dc60f4a5394a60a941498b2094a728cc14a8a52a79b4f347df40a797ce2b3405389c2a9f706a411b54f98bbe0ed29c6c5df271953de87182e4a9eb0d2c17354f3863a0e6aa77c43115a5517ea7784f0a503155c94081808e5b1cb43bb50b78e8e0acc85b4f8d830a03f27a7cf4f29e63e34100821928bd53ce7a782210416517a7c6cde9041a3d227a7cf4f1f1a07f410a945e9f1b3e340ff8e089e9f3d6c7a782091bdd3dde7bb94f3040208646fd54f39bda08347a64f779eee38a40ff8f9ea9e313dc5335365808201149b254ed845213f420754e3879a16cc251549f848e09ac132803d27d5136e26d903e983b13cc27b8c1c8dbb1b74a45c5730335520e1478b26952753ac54954718a6a14cc5f4542b82ca1876830861d06bd4efe419857aa77703740708e1ca277077c11f4a9395260a4c1478a1e95272a4c14e8a309f4309d41388fa08e071c0ca45913b0bba175c36953a1834e06b49d053b78cda12249fa53a18b7616bc9dd539782ca16dc04b939889e32fbc2788bdaa37713cc5f7486789ee2a52421c47d08f22cc240fc5350a6614c4618472782fa007c28b80fc8dbb15cc0cc884323761c9c40f877910ce1a5c9c58e6709c61b74087945c8dbb1b7415a945c8dbb0b9436e8ae290cf210c8dd8727103e0e5c34b938b0e8e05948308779030a527c9cb93bf2761207e2b683972746219c34b938b066e06e49d08e67276e08eca40848d2906207c36953b78c4e0cba9d0c1b90e8e05941cb90610d2e4e2c2b693a1047650bc36494ed264a1b8c9d8810f0dba226c07e53a18e8e05941cb90610d2e4e2ca408235091a1b4c9d093b08e4f46ec421874702ca0e5c830869727161de4159872728e20d7c06793b726222b8a9dbc84327460cc49ced4ef165a0a4c52e51bb90861a5c9c58111038a02bc131835305ce207c13548438e8e05941cb90610d2e4e2c42180d326824edc2719471272e46ec34b80d326824e2c1cb8747270e50ac143885f27220d4c36e82e4a61b13b42798c44a3774d048dd9391270e4e7415b86dd261a217c17353b78d2e210c9a0938b0ef2538c1598727060a4edaa38c697271615b4a38549fa7620ad4a4f54ed8e8e05941cb90612762043ca764843a9d6210aa77c2a5260153b63bc86970c461b242de8709083a4fac31f54eb852a53a614f8aa090871d1c0b2839720c21a5c9c5877910860acc393835f29be4d041258305276e523aa38ce67291e107c238848d065d4ede0888ae3a8e24eda421c69727161de42b994df0ff64d04271939715c62f240f7867f09fa539c4218acd17ce02943278e8ca9cf13b45fc54e59d8e381c06b8e70a9c74d0434b938b001e002c271813aa9c30a3c5964acf851e2b3aa6fcb2d29bb0a3c5664bc980262f229e2c3730f8640f499093c501361ec208bc54f022d1fde1c187f682f705ec2279112a84b015ca12807ca9b7179438840d581aa017aa00c1bb280128de1cb81650e8e418451b54d9860a0cd2727cdb51d0205347275105806a441206ac019002a0352828d0510a59049e2ee87108213049c084509380ca424aa6bd2910ebd054e1c2855d0242054c0c054d581a60662a69c1332681464e0d0919303b553461b38754a99f127429654cda5b6452aa65c56b02ca50d40bb849f01fa0d5c29650ef8c0e43baa64c107243d1fde3e887f727fd4dde3369376a7ff0abc19093fea8db16a42f0946ca98f02bc0be53d7871a078c1c5855d223a4f5c189506da0da)))) (q (q (q (ReplayFast.packedGroup 6 0x146c1ab81a70bce0fbc87785bd1b260c4c30182ef0506363c1398b18875700e43a585290e920d74291851b034e22842f390ef0b7a17ac30195010756165c86586bf1b2e47846bb48a18e960d6c1a88747114234bc6a285f121aa39846a786ad0d7e180c355908b1a8d22863a58749034e22842de85eb0c0654248658d66aa13171430b48a99b2e43546b248a18bc2179445085f11a7634fc35d88a891430eac4508d98aa03354c95c85c10b2e1afc6a684011a8d53fe2e285c31ad101fe02d822900fd47fe1178082a31709548744e6380a6081c138918a9a6f095473145858b0a43da302c4770c9234da2fcc5f90c0a08ea169c2d323fd53b62f88616a31717c48c548b7820a22dc95e54b58d0a427aa52c3710c9634da396c38d0e594f96082904920f24f92a4fc12121b60c84a3b41b78ba606da80fc2db203d527602c91dca8435084717814f1bb550860a8814b1e150826a10820903fa37d2a2fc2c3058a3c4aa2dc1491bc9512e0a68ef8910310c4016888110b943f601984ab058a43f47e9541785923bca9f2c4e9266d4f7e02d91dc917722ec925520f8aaa483c9254e0d895638329e7cae50c9e30b260bc47d08f2305a0dbc1b7075d405e0269017058a3f1a87ed0fd0b353dae29885531ed6487a1c1c12107064a029dfc54902f94eee15794a4a767187c36948aba4921bdc45553aba32e42e29c9c38921a54e462a0944aa1130e4c84452fd8d9a4bf274dc2071d3546de01791b6a53b0dac94e536d819652729b2c2bd29694d8635093dea53f009c026465d8a9e1972148c5f10521488ea4d9222a51b15349464a4d823a293269bc5351a6d49fe9da93cf05cd2c5e1c28b16a45f0d94917526f8bae505a89dc555227615e27d0c4d70d253b660d494ec9c5338541e98e289d833e8476082731db148c61b393c2a45f51640ba50ed86fa4cba6e4c37d21d936b6a7d862c94bf037406c80e11b69294e291852908e11c0e07480e71b591a4e03383cc8a5f004c00580b6883b182c2de424f80820ee2125c24b1b92038c7234247a6b60f320bdd0cd0ae645440bd41f7a77610740748dc882f7091c12781f70d860b4434786930d361b1c362868302f61b742b9878528b6542494a85170a5e153ca4f91e5038e06e49af93ab065e43641bb945f14a637ec52f847d213d091e12786c50ae61b740fb86c30d261a3c363840f048e0b443c29509252a152c381424785a21e14a898246a2c3220c86e4f9fa6ca0eda4e7c5bd0492273a20ed3bb1d9d093ea4581f70ae61b743c2854f0cd61d8c91882d502f615bc20e824f261e4d84846939c883b19ac36785fd08e20b4428c841d2a1137ae2998531185d093e0fb85730dba1e14127817b1bd61b3c8b0948a94bf28f414a8a5e9bf73e7c71482071bf5458633582d10a9e1d8c9f282db2462479413280a9015e08ec1a68337291e43626f5c1f70ade15cc36e878502f611c420e866b0a321d8c33586d305a217f494a424f8ae61b740bd81f70ade12341e084710a3210743c2866b05a25422126c5a90799092e06c80dd1b6d07de2b986dd02f637ac8b086c30ade1b3423885250f0a1d5c12581a90c1601a40fb9297065e4eaa125c24d1bd61b0c364823f049509360bd856f1bd61b0c2b986dd22c21b34238841f083a14a428c86c90f0a1d5ca45856f24fe0934846828526820e4c94f8353229e01a49da82e6849b47941279373066e08ec16c81bf04994586361856f0d9a11c420e927f0d920f048b085df0cfe1d5c9d9886d002201149c99296a41f4efc45c513ba45e215287dc555249537ae87d920f1bd605ec36e85732276522a8f2c1df266a206289dc7850e721b3c12081bf26da12242b7854f0ec61c1416f939102fa44ec05d843d266a49ba87dcdeb0d8e483c125c573033615cc36e878502f6153c549908d050a4d041c9929f06a6092c03293b523ca05f26f5d20f02f61b742b994ff29f65404362869b0d261a3c11f936d0f0a4a54a84851700d243ec0fb8deb2755540690794ff29f615bc0bd86dd0ae611c43698519083a17f4a848784a9ff54542b7817b08e21b4c28c841d0bfa1b742b987850ec64a540d59500a8b71a3c34984170a9651a4a83945b2a160eea907d48b0ae61b743c2854f0ec60b6c38287070e72483c36286930d1e4a5487d81ab04764dcc19b520f82f615bc93f86dd0ae61e142a7876305ba0b6c0be92db241e1b4c24680bb0ade116ca7f926f078e546205dc019001e02eaa8cc3cd266a137419b81f70475483e93f86cf08e2107420f85fd2a1602ea381c86d241d0b460d38702848f091ca3482db0e064a52123c86d04ca091c1a6804505a1544ea898784aa2f153c3b155158d362a4a0bdc46f02f5544e2a79508aa230dfc84f543387c23b720acc07302b14e361ed8fd8a6e7059c9b95061a866086c10f8d4a982701041dd4b219c3a3cd409f8f0082f715cc0bd81988e0706ac132417b819e032406981670ae605ec38186dd0f0a19ac39c80c10336062c0c2854f20c21d8c60993b505aa026c05793b101fa127c590938d08e6141442d87ad01d6544414a951297bf14cc2988bdeaa2701cc5ed551180e62cdaa82c5e10cfd1c9e9da93cf0e4d53b630592a49d0b09541298e849827066c0cc854f01924ed40be470388c615cc381819a9087051479a470382f615cca88857302f6) (ReplayFast.packedGroup 6 0x18540b086bf1ab505862f88615009e00a495d847b111a037413740ef87e240a2047c04f2a46464c11881f9011e0f3c1f083e307b603bc0b081bf03720d2417b902f05610bde02782f706933ac4817826e85ef42b43fa826d256e118458e886a82c33ac4817826f02c20ac62308d6682c30584337426f9aee11bc6684161808e0d6c8fd411f8b82170c6cc90771af103be8179508811f464c38881f9009e548c8178eb101de023c6d0846f19b503be02781f92a4642c48178eb11ace11bc667408f809e07e48c99523216250fc43a80e310e241f443e887329fe1fd41378eb10be244d41c081a1063a1cf41ce8029257646242cc84b1094e455c0b080e905320a54147808f23360ac436d86ed0de2194c07784130f22047c3d2845881df1e3421c8349106a0dd43e58170811f07e48c99523216250fc01480e910e241f48ab804f29fe462425384b10b324aec1ce80e3111e1fd4137902f1d6217c489a81a1063a168420886370f1a190432287f90dfa0abc17b914902ae1ee404780ef0f210bde0d795230fea07e48c9826f063a17c4027913507020abc285828f27fe0bdc08e812506b614a41a8851b0e8a069c58089d3142e31840dd94cb04cd1e363de878d25c6055a31bc411101218daa1fd4ff03f253b2388c7490e8a549216dc2db0e2142c602781f9205e42c4a1f80e91aed549616d94daa163542c02390b0aa47464c11883ab192a547ca90c0e91ae5547e23180dd19a947ee8fd92b704cd54760a88d80a92f069c2ed8c738e961d24a4b416388de32620b0c16102c631cc0d08794aa371d2c294835d0a46146c8778d6aa56305440a58ceca31f451c8c74023804617049585519886243aaa8ac1451a0d544e027887899af180ca858cd6aa1335846c2943f8c06542a979c46119313436027874b0e921d1c0d3950b0b7a16fca1f95011a1a1cec26a95089a1b4bcc68655098e92148c3a385270e661392a80c1451a0950fe3a48747287e364c6b1873b07b213546c0543f8e921d1c1f183db1ad6358426a873aa84f450c64553058b821abc3095193875608fc2fe81a7075608fc2ed943ea1971d143a385910f01354e3a48747284d33e667c8d6107a635c267cc3d707ba356a66ec323180d335e2308d5a90d71d143a3878310d6331657d8b59051a301a58ec4950e721b4258cc4011b3121ae35b8da6875701741d583cf23a50eae1178225046607e41a883572326204c1d58d4b1a7221ac6828b1923da0fe46c98313163a3e8258cc3ab046607e48c98813045e352c1128d3910d634143a487471632335413880530f4e076488085eb05d633746c94b198466089411783ab219607e48c988131a9634e44358d0500721d2c1ad852906ba148c1a8851b034e11bc1418d8f19ae17d413981db16320bbc8778d929633363c6b18d810bc217946c68d9109561acc3698b4490d70154176902f03b254246c743aba326204c117822503f20eac438907d10d62c642f88eb119f2331402a8eb5205e33342378d4e998b33ec6628d031aa634343a5852906ba148c28d81a70c0e43bca8585e10bca33fc6838d0b2a02118c6804cf99d6217c467c8cfb198a47b46868d5385de076c139846f1a1133e62f88eb5229247b46a94b1990d6089467c822f1a5e00e458c805d2a312c660a48d3490d707e4112822f075621c483e886b0bd617c4a8a486b83f2464c40987490e8e2c649828eb103ba44d413682eb10d6181c66ec4e30e7521ae175822f19ba21ac6664cdd83f2464c409910110d63372982c225045e07e41d5887120fa00e41a883572a260c4ca8a930519ca546c69883ef21cd546e02c91d11a6a54661fc807ca60b016498283c500f9545611280390e961d240d3950b0b7a34c42f281c11a7e166488b8ce4aa271d2c294835d0a46146c0d3860723da0cbc877950b1a6a0fd42f085e51a6234cc69d95011a7d2c660fc8225045e464c1d5887120fa204c3a585290e920d74291851b0e8e069c0008b190c0e47b427190ef2a161cec2f282eb2a2634d469891571a7d544e75881db04da21a46698ccf22ae336a965c4d90e612c661ab8351044a08bc189835b25962c64112822f2326204c01c95131d6233741778cccaa27332c0708d3319af0fd48734b1986ae0d44112822f062607e48c988130e960d6c3a481a72a260a0458c95151d6209cc66c86032a1616f466785e108c241c466b842919a154563a58749034e332c13a8d3d0c06542c2de8d310bc211848388d3b085234ca58cc1f903b62c6466583f501c234caa89c35706a20894117831306b64b2e965886aa32721bc40b822f044a07e41d59192aa171d2c3a481a70bce16f2a80c5c9095610a41d451938466089469c822f0e960d6c294835d0a460d4428d81a72196358c8c98d9321de47b42df85e10bca06f46c08d8d1b2212ac8ab83a9005a10842148cb91ae644fc1fa828119aa09c459951938466089411790cb1ac60e7469c8d4b03f21d2c3a4835106ae069c38a85f705de0c4c58e85bd0b7e17842f28d8d1b22166436d8cef2326363ca80950984e211bc66a55019a720bbc2fb805d03f2076c3f588490e4612f468e930507f234140a48d80a32709cc3199192963b34e4177835b06a2180c1418d8f04e62c641e283f9163a3604261814f1a0a4c1467750cb9a72352c3a5835b0a521d241ae852306a2)) (q (ReplayFast.packedGroup 6 0x18423d2c21d1a8d1e4612b8ae08f1b33541038cca8df71d2c3a294be8cdf360c6498cb48ca3008c6cc8c93197d18de01695188c1345dc65d45a799e2324c65145a1a38a3642285c7490e8e18241818732882329a453186f714810bde2e286db0c2221c483e888f08220eb41d486fb05ee325a269c7450e8e164c3c344b180864042253c7450e8e4bea1baccf1235236620f0c273146502262c687450e8e0222080c0230a52146c2288c93089d0226367878080eb0f3c03a8101011101d603a9497079e07848a18d6283c301d41e783e107c6078410f914306e9116631986af0ca90dd60118d5b1ac20dd46b484591a62472440c82eb08c212f426a8d671ad617b48fa86db221111662f884611ace47d443788131a3612c21bac0230e9614a41ae852306a2146c1ab81a70bca1c4420e90ef2a360c4c6a281cb1a61078603a83cf0e8e17048a18d5b1ac253fc6b292fd1ad9072e1778a4e811301d41e7942680eb069c3a4874b011216f430185eb083a01d41e983db0b8a0f3c0808c8d190a32642318c790d6e081c8a38eb08203008c89c408980ea0f4c1eb83db079e008c02591391919012e2f285e10b8a0e7423180890096019c034805d18fa32146488c97193631e42f88461193218cc13c810102c23272080c1a10db60bcc2d391c103c102262d484630bca17842e2839d074614a428d83cd08c20dd401c8043007e072c6488c97193631e464c8c7b02fa31dc22b8fa109aa17b431984b30862022463e8c9d138e2dec4b580510db604042d34375838632440e18375091e140a1bac7450e8e163c3c08ca08387008c04040758046525c03a8c95079e44e203ac3d907aa0f3c0118d731b02070c1ba8074875709cc51740759a0a05846c991c91a720bcc1ad835108c2118c6c7828b19aa09e403a8a2e86eb0584011835b06a20d5c18d8231a1161c320e1c4d71b35023e8e492ad1031008e1ad835106ae0eac04782270446008c1e7860b1032542c1188375192a0f541ec8d73038636021bac3cf1032182c1ad835106ae0f6c1eb83d31922070c6464231879e2064305835b06a20d5c6458d6307c20f8c6ad8d610387422c7d084d525dd07062318cda8047069c047841d0382070c0de85e50bc2182c253845906ea088c11381f909a6142c11885a1004508c60fc808f044e088c1ba8459034e10742f085e5094e182c0e181c109a654046a540238462008ca8a4231846243542308d4e8047008c0a28d0a8c2f11846d040238b2e21c483e85990046051467090831949142e6a381451a01134e2698d731af235d488b86bb19d6165c837859889a71f94269850b0b431aec35b84611b2d134e2698d4a8a1700a42698d511a9243d48ab44d3a22e4ac2253c4a708b20dd404782231ab63514305814502a233fc3f28d608963118c66744a7811e069c2f3841d8e961d2420e445981d20dd60478227075607e43a585290e92146c0d38c950c16542c2de8c8b0b7e17842f281bd0382325c64d86bb0b2e21c4437887d20fa220c1ba8c9908c2323422784290752116432886f7170111663a28c3d0dee191c5544375992a325c35d8c8b0a52146c3a286830bda18cc1ba8c8d0da6113c2148b7f18761bdc1d4437588c6437463c43058e961d14a4a867704c2108463b802d25750bde3228003233508c6014887120fa4aec21080e301ba32bc8898ccc82c713643a487470c121cc2047c3ab03f2464ca91808f190a058c69883db05ee34d43888d3f02c235048ef887120fa08c20b0c7490e8e058217bc3db0e9614a41ae85230a36069c17b8d4121de17842f28d3b1a7e1aec87a917e85ef0f6c2e280290e921d142f792b923a221c4672907d05b2455ca6d8d3e8463166467282d9010a05dc0718ca882c70eac0478c852326548c118835b06a2179ca858603050634f435b80e91a6641dc1f48e37215a099c58e8cc4811f07e41d595230be2023c8c982f710de204c7588c7902c621c43888c9b0b860c146488375079e0f5ca13437599360bac2098c9d0db6324483e81a10e961d243a281a706ea542c2de8c8b0bc20e742558c972336313c32283a886eb0bac2098c9d06b60d44301828319320dd413983c5166d104e3a4874728c50c16a9183ab011e464c0fc85f105ee21bc4098eb118f2058c1828c9d229231f426b846f06eb0d6c1a88747050632641398b5d0e3e2d3a0b1c1db04e6058a182c37505d60c148978c7c86eb1d1c97f42f7811e0eac17b8c8b0bce548c2f881f90e961d141ba84d30b2e325c35686bf0cee11146464375811e0eac17b8c8b2326548c2f881f9079e0dd430985c30e22326a1fecc8d07ba32421bac6bf0d7632346908c9685ef0eac04795230be207e42e286170c260f4c35b92f319190586303811f89aa1cc2047c08f102621bc3f3907d2a4617c48c981f90e921d1417b83fd02c2179c16d950b06ea047c1f0912682c30ff438894ff02c10ff61fe871129fe17c4a76861307c60f6c35b9508882317141ed918887fb0fa48a142f7811e204c43795230be2464c11881f90e220bdc023950b08220dd41fe92b7215a104c35d861288270d6c1a884610506365c58e86b704e62d62208c5c10b86366407183eb235a32fa1bac37507c247f21bac60323ea35da17bd1930e22023c409886f0fce41f4a9181f929fe03bc0b0c16107c20f6c6ad41618be2) (ReplayFast.packedGroup 6 0x325464985e1197210742de842b1a72180c6c7828304e62cc41fc83c51b022cec2758b38807f008c047803e8097008c386869b185900fe01f80030046325464c8c8b0096321474d846f18f1012e45180e118f100fe001811f191610a41ce8c950bda170435886830c8211cc080807500460d6c1a8874506ae149c16d88810da62cf463b8a6f1876012c141803f20c2018c8a7886524461c4407e8c9d19360b6417b86f716fd047e011808f80724322025ca6f0d060d6c1a882870e1a2cf413a878c8007000c025808f292e070464a408fa92e012ca8f80028097012c0478cd71acd023e0258003011e0704979408f8096000c08f80750046023c38884611b42070c35684d31b4d070e014839d0b821d143a381c31a7a06842f8820d009e4b64985887110de361483e881307e2058495d913514d229ac6d186450e31070e8e482eb0606368c2f786db0c224c2c4378d85112a0fc439184bd1031023e0258003023e17040e6846107e2183403a802306a20d5c6a7822103861f9404783111a1234f452582f11a190736025800308c236140a88d4e8387182c3038d3d2a26368a025c0030096070601c805d07ea070a025c0030bda047c35785c100ea008c1ad83510096322c10f861510de204c0e082311a61070613987f48097000c2f6811f0d5e17043208075004622040e681c118ee407c64d8eab073a17b403a80230b3231ec258804b0956455c17b8001193a223483d8c84809732441f8804a838301d42e088810bda1abc3208023043e4354438907d039e407c06e81c100ea00a495d842126161664182846319850c1603a80230e8a0b6420883f1229a334a0e7c07500460d6c13381cf197e166465182d9240d073603a860d20c243544378883000617b408f86af0c66008c0e6868d05b709b4139870d1909073601180750006047c35790d501ba21bc44185ed0c660d6c1a8868d08c6422c139870d1995047e0119497023e36346498cb901c6073464a411f88c2047a0e8d15720de437a08fc02306b60d4408f82310046081c10f8c85039b0fd489c411f860a047c01181cd1b2e324c60f8cbd01c632620e6c075004617b435b90d510e241f41ae81cd005200b464b92df197507361ae85c500ea008c1d682db03a207342d485e51b3216648ab8cf11b060b641f887e51a9a545402542db80ea008c28d8039008600fc16d8cf102fa0fc408289ae86bb01d4011925f0b3a0084967430580ea008c1ad8351034e35946b385e1083a34c41418273111228cc02783f51915047e03a874b0a520d74291851b034e047c45490d50bc2107487788a11b461c448ef8da0823f21bc40981a7023e365c2f0841d1a7a3ac42318cd8823f21c483e85c500ea008c2f686b7023e29941f883f505b6178437d8305084200a487542db8046360c64b881526160dd208fc86f1026047c011820b86b60d44118411f80460d6c1a88283023e1b341338d3b25be09cc3fa8c96823f01d40118d4304e61fd451983f51941000e03a80230e960d6c294874906ba148c1a8851b0e8a1d1c0d381011ab6525c6b9811f000635d42f08677249a107487785eb0c0634cc1418d7b1aee081c13990d5147a28cc43783c5102628d438f81da8007047c1288d5b292e35cc2e2839d00ea008c3a5852906ba148c28d81a70c82082c6bc82db1a8e000c6bb86330d5e17b47ba887110de21f432986d3043a23cc3c786db0dde35ec52281c721dd000ea4b8d730d76047c0d387490e96180c2de81c9038e525c6b982db1a8e08741058d791ab601d4011859710e221bc83e859919d6000c2f885ef1a6635ec03487a91a0205148ca8c8c800735e46ad907d0b3233ac6b985c5073a1d1421287971ae2455c2558003075229dc5218645295910966a38d731af2356c2e2839d0e8a35ec36d8425239234cc0d0887905de1e3c838864514a110961a88357222e0c5216dd4971ae6082c6bc811f04a2356c2e28c7500ea008c39e82db1a664724034914f05d60c0c6808d7b0db617bc2128d771146334435d861110de225439184bd098634746b883f901ba3232212c5ef0db617141ce86330d5e3dd4390887110de1da43b3887d20fa466c44a84590ca6068c00181a50e461094217874f109e0eb216dc20b1af2047c6ad810105b607242cd94971ae6171403a80230f2221c483e863719661aec731914d19a11e46a76820d219232322cdd4971ae617c42e2807519d61ee42cc42dba92e35cc2f881a10b8a0e7403a80230e9614a43a4835d0a46146c0d390ef096216f46bd8ceb0c061b6c2cc87c91aed082ea4b8d731ab601d4011874b0a521d241ae85230a361d140d385e52352107487785bd19d617ac3018d770d5e0b6c6bd8d330b8a0d441ab8d470626082c177918f1496474464683f91ae1047e080811f196616742cd8d748b3b1d2c3a295048b37356c2188790823f525c6b98d5b020201d40118c93007e44a46ba81d1058217946bc811f05b233ac25985990b3a2074448859b0c8f19243258ae0823f525c6b98023007e07442f28d790b52324c6ba8d5b0b8a0e7408080750e8a1e943de8a890e921d1c323811f1af5191e8ef86db0bde21bc3238a2311d619143c746478c8e193c478878e8f7b35e46ad87451ae212ac5368a250c9e29da3cbc7490e8e047a2cec5c50b321e5c83e859d21c11ee683e88710d76))) (q (q (ReplayFast.packedGroup 6 0x53f44b2918d232e122411a8d7f07be328210ac161065e344410a8d9505e20bdc6c581cb14ce08d40a38ca085ef0cbc68881611b1628bc0a18cf485e3072c10a8d950a16350c0b08d8b0c0e000c69682f703f60bc217bc74b0e92017487f8ca10bb20f646b642f1842a36540b08d8b0c0e1d2c3a482f119420f641ef8d6d1afe17641ff848929f90bc60e582151b2a05846c58607000634b41ab8235232e44f48ee8d6d1b5233d4173867b25e908561978d11039605846c580031a5a085465091c31a8608042f8805505e20f741eb8d7f1ada118420084631b4e367c66f86330d5e09e495542f1865e34440e582151942470c6a18055000634b410085c71e320bac2094215865e34440b081471b15072e6ab82f71942072c19785fa839736ac17886d105ee000c0e582412391072e6ab80031a5a328410a8d43047a072a178cd5705ee328417881511b150bc636882f11aa636aa178cd5711661b4400183570ffa0b8c5b282ef05e2350c68885ff1f411b46368860b05ee32846ab814502a234447d08d8a8da30d441ab8313065e0c422fdc1451a210bde02e8d5705ee1b4445987eb000634b410783570ffa0b8c2fd822d148d17ee3a483510e8e0d5c18983110bf64b2a3fec7490e8a1ff2459c0031a5a1d243a282c1058a4e146d447eb8da2000c6968d57041e1d243a287eb0ffb175c38447eb9aa636ac6ab800306ae0b8c523822d1a860bbc5b246d185ee47b46d580031a5a355c107835106ae1b446a182390626072a368c2f71b2a36ac6ab835b06a20d5c3058fa11a220c5417881df211635fc35f91f1179d0bde1a8800306b6362c17b8d430fd61ff43688d570a4e206429184e5035210740018d2d041e0d5c11685d725a65274a2f8a468ffb0bdc6a181a9083a0d6c1a887fd045a175488f862f211622ca3fec2f71a861fac6c5835100060d6c368cd9507ba0f5c6bf8d6d08c2422c2008da70da2367c13286b319891fae6c58d570fd606a420e85bf000634b46ab820f065e1ff41168a668ffb355c6d580031a5a083c6ca92b910e21f6c8b187fd198245bc67a47eb8292344217bc2f706a20d5c0eb8311082634440eb8d8b000634b46ab820f0a46149c6d584e5098642fc11c8a4c85ef075c0018d2d1aae083c1a8835705ee1fac424832f1b560c4c2fb82ef147a08e45274a3d8e961d2485f85fd097a1c8c36d8da90bae24e42de42f7800634b4107832f1b5617dc17b87a71b4e11bc66f4a358b521cc2517c1f9000634b410881fb19424f7c6a149c79ada367c0018d2d06b614a428d8cc104d2115c12c94ee93630ca43d449af820a05c24d5c697267d0b6e523832914b90b6616d82d891e744dca61876291e3003c89848eb91d623c474084291cf523c621684311fb123ae7ff8e8d08563fa2390c3610e4122a61b2840c9143084464c488f8aaa4902444c48110f30e24a5a46b58aaa1ad243ac8751eba086c6f84875841e0844705487387164cba435c0031a3e34642558d2890cb09546cf484f8f3a1d5241ac00304aa0132418c53b0936041c455481d842207ec1098dfc902b000c13148099e9208146f447f99f02081c7aa47e5870a427a3e6c5c50066084c44c47c9a4f249da3e3c33b24b90dbe1b7825702e919ee255867a8f7b000c1ad82648f73052c77447a9a1da40ec95347a58902305a3d0c5771062216a3a7c4ed0e9e43b23cbc50907351e4636e93c88f1b1de49fb476f8cd23dfa3b4c62700f91d9e083949e8e9f1f342bb473d82b61eec407839a8e430ca41cd47198cd64caa388d325244d05ce82b81728dfb0d9c9f946fb86fe434a35ac4790af51ac608e813f031e0304075467b895a3c4a337c5470ac61dec2ca45cd8b9a462a328c5470abe165231bc25525d918661298e8c8c2345c425b460991221bf20dbc033036d180e3d092d68b4f06e49f5905487530ea4824459d8566490a0d2c8570a09068e0d181a50f5d166e42b87c32691166615793d8885f028c3e344258b223f92208c7c5107a12da206c37f07350ea683392d686eb1bac07f93bc86e3026c98e435d8bde0f5c2e29096860b16a42d8867a826b04d48d142f785de09cc0ed42db820e040c4d842d9948604144d542318b8e1852110d4fb11dd073e1b8864b0a6a1d520e6c42b2569070622285dd0769047e31c94a70ced040601983ac811f095410790e880eb011c00192dd2309012e1b9905925ad00fe103821d1a5d008e2c887388007000ca8583c12286000e01180e90005008ea4b800308e6040401181a7007e023c0258c971916324c2f086fb044231dc20e86ad0bda073c642404b80ba07040e68221009632ec0119176809707040e6811f0442360c0d387490e96365c30185bd0bca366425585c5000611cc080842b0c3241f443886bf00ea18442f8804b1a75088600184730202008c3a58749034e324c2f086fb083a16f435685eb0c0632f469e81cf840e1dba0e6c74b0e92069c6b28d670bc2070e30185bc8383000c01181c11aca324c0738cb0838317b400186b500ea008c2e2811f0c2221c483e8619038620540e086512352169a0e1c0230a52148c28d85270cdd070603a85ed00061ad42e2861110e241f430c805d0046069c8ab80010c12324c2f0841d25e232a208fc05d0072008c206408f807e000c239810100ea008c3a5835b0e920d440d38d8d1ac6) (ReplayFast.packedGroup 6 0x1d242f585bd02c2348c6b98255085223fa0b0c1a90bde17c40b08d330852257a018c1b303a2146c294844f00060d6c132826f006217bc2f8816109a610a456982551a56142c68a44d39af6142c699416187a633e40b08d7a84df035c001835b04ca06cc6918d7304aa10a4569808187a2008c6c040318b96146c294844f00060d6c13286bb00620f4c1ed804d106a3234019821310a601743ec87dd102621fc1378431196644fc01a8cd101021e9c1148d3284df20d451191b5045209bc3d38d3280631aec2e58003048e01342148ad3053a000c3a288990062487467142478d76172c01982551d5d074600187451aea34946c686bf0066174c10983d303a2091c73088710fb606d41608680848f17bc2f884090a1634ea0e8cd8d00061d2c3a485e91b3207442f585f10b7a06a469d41d1800634942e987451cc221c40e5c101185106ce06b80030e960d6c29487490a3606cc0d485ff045607d428585bd0c5e320c89e85d90d8a1b3c132844f03a2443c175824709a617ec6cb8d251b32102468385f30046360c26181ca8bf7000c2fd804d085230622fdc25514422b4c10884290862323489f8cb289a7000c68c8d65088b095456d42478a3614a422784d31ab63594222913f048e10b465844d38a3614a422787490e9606a42de85bf0a16134c6ba8d791af61b6c6bb8003009a067c1ce86330be61e3c43d87d910ba18dc6598211227e3232269c3d507a2134c0418c9689a710a412380231921091e001913f15c209540f0c257194d074606b81b3045618bc36786c514a5072e0198eb68367035c3a5835b06a21d1c0e581d10365072e2fe846f0d8a0a0435541b38bfa008c0d98c83227a0d6c1a882830bfa18b42df800304ca146c2949197089e078402e8247018244fc26981cb009a09bc2fd8d328397000c33d8d271a7a365c0e58d6703f610a4511467b800619ec13985fb10d6349468c8429167119ee69d8d3119520f4444045fb83f609cc51d44d39ae2039c65b41e186b60d44141800304ca111426981e10bf635c41ea8c908bf70f641e88c8c83c317ec33d8255042a078469d467b800634544358273166517ee5108ad5042a21aa269c00306b6099469388a1193236146bb81cb07be28820d9c02300060d6c1a887450e8e08d40d9828304ca134c64c8d851aee365c0e583df0d7a23f42238ad889a717ec001804d1a6635d412a82730d66134a2fdc0030d7203a46428c81192e09cc12a84d3953e23dc223c62318e511166ad82f781d2322a10ac1fb042232120e8c6cf09a5072e0018d2704aa365a0d9c6c90f050406019907d0fb6040437b81b481e31d243a285dd0e11035e0018d2d01ae03c41098d9481e3035c5178cf503f2000c69683570bfa44f46d482e7059203c46b684b3170d03c667a80031a5a36a4164835705ce1d2c3a485d9080616f46c584af1251035e0e580f11b16074406b8d950bfa222c8bc84031a2233d411a813f1941035e0e882151b56000c69685c70bde035c67a82f70fb621c40d98d7f0d7e184a0d9c1d1000634b42e380d719ea0bdc3ed88710fba21fc10a8dab08c2369c222844703663302222c5ef000634b42e3874b0e8a184c98286ad214a367a0d9c0031a5a171c21084451b3e096422c40d7800634b42e381d101e2362c294851b2322177c3c98d9f0842035c660845504b206cc3ee887f08b211846d340d783a21e4c06b84471afe0f8465082f180ba452a06bc0031a5a171c0e880f11b1608546d585290a36035c1788d110bf60bdc67a91910bbe1e4c22a915d229605dc6508085004e47e22fdc7d90fb6204c438914923be350c6d4841383520ffe2f1841c85ef000c696802f0e921d140da91b7058244846d442f181e2362c0eec4d709fd035e1788ca103ba3444a1c81d10f26118c22380d683bb07440788d8b1f4216a423180c501af337c06b8cc083a303c46c5902903a232840748d7e83a307746b6805d03a236541788d7f000634b40e6914b19810bc602e80031a5a11848a58da71dba33020eecd6d03ba36541ed83d3194235fc02e914b198203642318cde83bb35b40788d8b03a232841ea90291afd07462fe8d6d0396000c696835700ba08d48ee913d19ea0b9c97b8da881e308546d5852306a20d5c29384e703ba35b40788d1109ca130c40c8d4306360bcc5d583d707b236547ab8ca081e307746b682151b56072c0788d9503a20f648d78ca083a308546d581dd01e236542fe874b0e9207444b285bc83a335b42eb91c51b5103c60018d2d1ada00cc0e587490e8a17bc1eb81d123a2437c6d48cf510e20b740788ea3007a049c4e341dd842a077430585fd1b2a0bc41ff83e305ed0ffe10a81dd0c1617f41788d4307fe0bde17b8ca085e336ac6a184e70a460d441ab85271a22139418d84c305e62f1a0eec4e7042a36ac0018d2d0a46149c1788d950b8e077495c886f1026104c68884e5229220646a14413842a36ac1788d95000634b42e381dd257221c43ed82f71942009c42983ff1a8606a420e85df10c90ffe0018d2d1b5636542e392b910e21f6c01381b5058221bc40985ef0396013c89a82eb06690bde03391ce83bb08546d582f11b2a17bc27381cb0a46149c1f183dd194235fc02e84610802118c1e68da71b3e337c272930522f621bc6a1881304f2014c0ee42f183961d2c3a485d90b7a)) (q (ReplayFast.packedGroup 6 0xf8c68f802704a63f4c08f87d9065e204c75d8d0285f7001c044803f0c1a000c17b823d14cd0bde0038003011218347b842c78e8a1a02137c14919ed09b612983dd05f5094e6a482c51b0d047e1ab83510626352469a811f1b1108c611882531552192455742538c9e192c5bf423197062acc3268b9082c732740018c81190e0d441ab8c850626047e0fe92b281e301148c1408981e2001c06b80030e960d6c29487490a361d140b18253270a08c404490cb0d920994137826d023e0b1c0e89179089e0bdc02682fb9a8e0b146bc42f785ee299c1ea8d45058a35a217bc0031a3234941ea842914c10b1e001835b04ca290450e807f07aa0b1c12a91971a310b1e8cb8d6484df53eca18411f84da000c6438c81023e4b2464d426d800609b4643820f190109b600182110436345a118c74501ae001c3a3823104da188c3c1426d8e8a1d241299385046217642ea862f0d9e09b40018c8101d20132136c00306b6099413682c704de326c6b483d51af10b1e6a48d4507b2321a137c20f058a2874039811e84db000c1ad8265088a21d46c18d4d1aca48046cc425386ae4b4c118cc730b6a36b20f0c32314fd074600181d11a2e34a41638ce283a333cc16282c919cd058e07880d702c61d143a390e70022020c223878282c7035c8b4800706a20d5c0b18d53209e0c420b1c5270a4613947ab40f1800e035c00183571a9603c40e8823900b6078411882e1229633bc0018d23041e0d6c28d87450e8e32e4131817d04a645545598ab5136a1f7c0a78141020a150c4488d811a0a16440b18aad1b2615542bc8857207a1edc2e88404846303c400181d11b3a08e20f0c0f10006074411c805b1a46352c16191c719dd074604180f1992a54840018241192a0d441ab81d1041603c418941d18006090464a8d4b239203c469c8d9305de000c1208c951a46352c107835b06a2075c0e886c71b1e0a0c1d541d19a96129ca8e40f19a960cbca804007800e03c406b41cb80fa00dc0be41b38d6e1aec6c28d9707ae10046b3416180b2452a078c5930e7102061fe83e107c635c2011c543245d001e0038023239e0174011c0070366035c040802301e2047e0018c8104aa325a078c0d70366001c040802301d201fe41a8d7480470204001807f004601346ba8c8d0426171c01386bb01e2214a011c07f010200c435f811f01c231e4011846f1d5a324208fc6bf0006148c29383e1043e288456c823b0da601a440c860b0d364254011830306021392080c00302020784692410184aa094c65d40f18fb21f6c409887101e2134c2f7861281e3013c1a440818062000c3a587490e8a177c8d686790cfe1b0c76c823b00fe020464680e3196502061ad8351050603c4103808081e3000c6428d151a7a50cc6544081800602040788c8101c6329a078c25301d231da040ca2114360f841398c9880ff02046b9403180060d6c13191ad0f79001e0d980071ae600c403f808181d2325203fc35b00060742018c1b3000e358c6b980d7010206cc00380d70062008c0018d23042232540fc81fb1a724f7c677805b1ac636042568ad504a6452c65c40318366001c6b180031a46174c019803101ae1d2c3a487450046360403f867f08423fdc410879b036a0b0438585a080ff06cc6c085dd0b41001e01880d700061d2c3a28007009a356c2e9821300fe35dc2f686b701e2040486a87cd10e2108433f85dd039635e2080c003009a084c03f8d770d6e17b46ad83db191a01740809163229632ca080c003009a174c96840f1800601341098d5b00660d6c128826310a61f6c43890d507b60bc4646407f9ab6000c026874b0e8a1d1c361807f191a0f6c08082510cfa41b491d842104da35e47fb881720fa204c43887f501e104061ed86c300060134019874b0e8a1d1c83a885308421f643ed811f0cee204c438826d0bba1fd46bc80f1a3be134a03fc2f100060d6c294851b0e8a01fa003c03101ae000c1ad85290a361d140b08101000e1b0c178807f88a24b12003c3d30006001c693821304de00d403f807d1a7a015c74d8cd8800f1afc0018231000e07e41038d1527be470c6718d2b06ba008c68f40078bda0f4c2e2800301e2008c4358a63000e08a44468d14846317b41e986bf0e961d1410981cd0f9a08c421088710fb64bb4128867f0bba0bdc84c8a5285ef17143a281cb197d09be0018d27039a32f2080c0d7036600c40b083d30b8a1afc00187490e8a09bc0748c8104260bdc64c86c305f6309c64d810125cd0bde0018c81042617143a587450bda43543e6887108421f6c97682510cfe17740e58c9a84df000c11d826f01d23212137c3d30d7e0d6c1a8820714ca1b0c1418a3304e603a464c4161800634640b0825319620bc417b41618006346410986bf02c2322c1f0802710a61f6c973416186b6000c0b081d185e2098a0b0c0031a32084c35f81d1191605841ad835115b2288436182291ace34c41418273152907460018d1907c2009c56c88530d861f6c6b388710bda08c2018c1b301ae000c1ad8265006234646b2825515b6358c0b0c02319f100c628d8529089e06cc00181d10b9600c42f4816104de1aec285804d106a00cc10992d110a5142e137842907a63062137c00306b609943a587491a4635cc12a84290d7a2b7c47f81c30da5058628d8529089e000c1ad82650e96) (q (ReplayFast.packedGroup 6 0x1e3e18f834386ce4dfc3a942cf8a460d0c1674775a08e0e6a0e8c36503a11da65f1943d24c51ce67178f3f027e3c2a385c38f035206b40998d128e0714d42bc46c789e6047a28dc6c712a5142e285851a8da304649df46c7853e244235ec3950d7706a40d592cc8d73153c0be45d38ba6253c15188f888fb11f44928329126d1abe13a82731d8519e633c89308d3b081c6f7467b87a6226233cc6f712f918b63b494aa8c2f06ac0d68601a55e0d7a2fdc67505a117a60d48017003a06b409b946f0275174e14f82ab1219172e38f85988b83158498d45a186520abc167459786fe148e25392488a37232408189288a17041408388c08a1301cca0644d389221652256c547268a1254334923e86d70daca5744a7915e1e8c390447d86420c8c49344598b6a06a42dd81ad06220c5c1c88730889f1e2483f44478d321dda222c1e3217910ee52f87031b8e038c722441d883a3784790814b1dcd107620e8dd5028a3bca20ec141027e381210ec41d0876087410d8dee887710747ad821f1bd110761078c6888270a1ca4d93ac8027004c00580b8880b4b540c044018a82028c91743ff8e7e14ec400417586ca22d445c87c30faa05d406c8be287fb142439043ab88fa14121aec11d0d064f521a4c4ed0af10c4e2a9811e8617127c09684e486071cac39285bc85f713b499b42f7882e153c33a8129016a4de49429072858f19d49ba42b18aaa14c43ce924884df45c425c426d86fe1c82065c2450152032c930417386ca05cc454425386fe091e1b08543295d08f624591ca842f0df4a3b81808417122c337418d8ac6151c3b9818d0ee90746a2c92bc839b048c86b41c38d461a742de4027804e07fc0278863226907067e986db0fb2225439141b3840a40ba0c6c601087641fa0b1c6390385047e298857881af0ecc0588450818b010489b83bd0bc61d8a047c065031a0c2c84840898a6a1554427407f807a40aa01fc1852849001e06b9169000d00c629d88aa805700ec1db40078056001c01f81a9083a178c018800306ae0b8c03f8b7903a2011429388190a46445c272407f800e00ac01f81a9083a178c001835705c601fc0188b79065e06a420e85e300d207440228089011e342c1628cfa811f05240a3807d190d0226001826f1a2d01fe0018d1f000e00ac018803f03520d5c20e85e305c6094c5bc402b806200fc0448007000600ac03f86b70d7e349c230804c80ff000c68b821d1a3201a40d4841d0b2e21c4437907d110601fc010802900fa320203fc0031a3216fc1d6886b0bba3494862804d08c2118c6938cc90bda4d52015c03f0062022400380d70e961d1c0158d4500fe031404786ad0d6e51346a7408f9a8a047c0b18d4f011e3b7465741639a8a000c1ad85290a361b1c3618d471a9a0994227825508522b4a047c2131a9e023c2f686cd048e353208fc2130e961d1ca268b351a9e09d42f68edd199a426465740c584260d6c1a8908b1a8e1afc0e68caf011e11bc0708ccc811f353c52985ed213101fe3068003190e090410580e91a8d00ae01880890c1a001c001821700560904533402b8112085c01f81a9083a16fc018800701ae1d143a3807f011e00cc01581b50fb621c42cb86ad0f0500ae04482170062001c01f81a9083a183403f808f01ae000c16082c70bd203142cb8c2510e21b0c36687db1b42294c01585ed213232fa062c7450e8e1ab435f87810b2635e2047c00306b635a42ee82fb04aa099456d407f80060d5c37582c505c62de2018c03f03520224306800701ae000c1ad835106ae023c37582e3018a00c467c8461083a118c2f486cd00fe0f8c1eb8c8b1a3208f466782c5211606cc13a8b1080ff33e423080c5011e170c0018d1f1ac2361410b83db006617b46488fd30fb621c40d986128063035c0038089007e023c375800306ae0b8c0d4807f1a3e094c20e85df1b0600c412a8ab080ff0f741f1808f0dd6000c1ab82e3035210742ef811f02c601fc026826d00622ac20b1c06908c2473c64c411f835210742ef806907c6047c8e78c96823f17b41ee83e3018a000c3578633023e02046408463042e31e4982916110dd047e3578683035210742ef808f0dd6000c1ab82e30c1a058c018807f009a1b4c1368aae818b352418183d700ba473c6a2408f8352023c6a48d5107ae10742f18d44811f047c06281a9011e0f741eb82b103820bdc20e82fb8bc617746b242f79af22c646b442b187ae0f740d4841d047a178c30b8d78847b0ac467c41c1811e0f7408f80c5035210740b18d790bc633e20b1c35b0bda016c1a884630416422c0fc91e5260a21c443e81630b8219049a6842108b2452c0804163891e0662047c1a90006347c6c385c7082633e46b0841d08c200cc23185dd1b0a334c6c185ed0d5e18cc86e88850fb6023a08fc1a907c60f6c6c383ff1ac103160d48c9119360f5c1ff8c8a807f0224306800700060d6c1ab803f05ee08f417d808102c60c0c08f83491902324464d83d71916178c82181c1018a0b8463d8c9718ee09a4189434980060d6c29485230a360d5c29383e307b6347c6c38d610bc6410c0e080c505c233b46c18269196a0c4e161825914390c0e6a483e3190d058e64283e31a69047e00183570dd60b8c306823d007e0d4408f8c81058a058c197831118fa0bb451f411f80060d5c37582e3007e) (ReplayFast.packedGroup 6 0x144c3eb818091cf0d9c95348e39082235a46fc2ab1331134e2a284d291b313e4273898b11b2237c4d2855b11ae211c3eb801b06ee4cba46fc55b11ae211c3eb887291b313e446c898b09ce156c46b88470fae43b44a2815f07420e7c1ff895891b313e446c855b1315236642084e71316235e1d08123098d0bce17980268dbb1b743c548d585660cc49ee81e9003d234e12282b904ca4ba482f4679871a078c141867906a60c749eb4327864e0b6a468c66b0ef23dfa456c53f0d69143e1c6926a82070d84081816fa8b205ba018c4f3249200c4456850f10661b1a466c32106462dca464c063217d23162a3876291832e3462386f718cd22f60fe9100826b00f409a48b38a661ad2455c20504223d4a454c34b20c50766138805303b1184e1648213a7e206d20d5c5c70426184a008c0110355058e0088162838700440e1430380220c0a00dc01100351cb6008872c914300446394899802249fa110c01104411c9e0088726912b0044828488d80224ed208bc011022d220600890ee90f70044a4748758022524234fc0110d3d21ae00893a685a30044168486580224d7a431c01128692176008917490a700449d8484f80224eb2425c011198d20d6008924e86b300441ac48098022493232ec0110cb91a4600886908ffb00449b447f580224a6a3f5c011252d1f7600892a48f93004494a45bd80224912186c0110b79007e008801e84330c343af42018dba4c9a0ffcf5104023e940ff8e30840308641008dfe8f2f49dc3e4900f07b6389a104c2091f223d7c0ff8e108e171204a5246cb872602e20dec1bd26551af61b381e08d770794068828480a3152c3b1400981da0144004464f8eae461a21bc64f086d1a76007800b02750bf618082fd01f918b677a813f1c0d174e1c68353057614721aac38d06a916e60b389aa81af153406b44ad8efe12b22dac361136116be29e89ae8a37059c82541b386424eea027c04f03650c2e2b5830a888f0e5422341ad869a06b2285c6611f5111f60018d1486b7000c6404359a6b24cea148c20705210d56a4d948c83df2f240f742d18ace489215bd4f91f3d08869af89ce84370d5415b420f86c24a82101c5d528d907ee2ea926e835b0d6c1ac41ab8ad20c0c3b941a985761ba20d3c1290cea02d49cf91a904d506361229376803b1e5c2bc401b8ef6063200bc6af1dc209c47d640118a360b4400d851b12a600741bb81ab034e19040d48011002e19ac3368295124224641b3853f0eaa0a9445788ed0f460e6c18e862d046d007600e81ab852a142c48e40b98e8a0d7a00ec6410cd619b400e82951231007695781ab035a00741af407b81464c7200ec747000e02e414a892106ce14fc152875511da22bc31387a329e652aa00dc01d0a3606ac0d3807b02da006c4ab81fb0f9622bca0392d683f706ac0d393210136098a03dc47d003a146c2dc85af035200440d58017034e23141688263016a250433b86bd12b6080c03d88ef03f608d403e848d23e21b0c14194bb072624dc46b8387077e251a0fdc1a9034e08ec31386cb0d9224fc03984751c4d01ee2da81a90022005c0fc807100f6083c0fd881d19063802107c1a9034e37d46f386c90d39080e1018011002e08840fc807b0ba5080e0d48011002e069c18e822103f2080c107821b00f6379a110c011002e088431688ee803b146c00e847d063a0ca49d089308037069c00d401d834e1aec0b6801d00371c6400d401d8d7605b400e819a8d7716e42d781ab034e11f446682d104c602d433b86bb0b7216bc23e88cd05a206ac0d38263016a19dc35e8641071a0e4c3ee870b06ce267a3eec8e711b2235437e853f246220323b4c39506bd1c2e0d492a70cf220344ba89a7207a14fca6846798ed24a9a084c2af0211185e2a0922e8bf707ec1098fa68ba706a40d3880903f608446fb45bb8aaa4a2223ec7450c2e11f41c985d30a1616ec4a745d38a3619ac168450b85560a6448b447d8332142c23e89528b770a5448e450ba45a146a05cc37f06f6248a00dc50b0022006c05b85fb0171142e0d581a704c6174a0cec46f271500764cf88cd0a16267c00e87dd119900760ce88cd003a142a22cc29f1605067618e819d119a11641be837f06f2239c4d3870b127911660e88980822b494c2ca401d80220074a4c81150fd50676466819d133e11643e6847d8556265a22cc017003a04dc23e879d0b760c741918459127116ee1b281ad034e19e43fa88d306f61dd42dd839a8feb0d940d681a706fa4a9c3ba85bb901a1bac3e1904901fe0b9a23ec01d002e04dc2dd8679063a116423e46798a860d94471837d0f5252bc49545bb8356069c33c9049264203fc04d87eb0dd61edc45787a30fea098c2dd47f5803a005c09b81a9063a480c37e89388cf319e418e87dc8cf31f2c45792d70c8206ac0d382650b7716ec1be86788b770d941cd880d207a16ec3d4867991be0a84468450b8cf2142c9de47eb835a069c1734445866211123eec1ad034e17a6171837505c116ee481884b1309067646683650b6a06742dd87310fba268c1bf88bd133e26242ac85e903a2094c454804b0eea202c2e488b10eda492c319871b0e2e4e222f4c1a9063a17a418b47dd919a268c3f588a9101622c43ee47eb864624e23eec989241624e23e6c77d264d1e762b1926c8ed3202c81c88b10ed1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c17b84ba87e3011482192392a2d0e7607f85550e82082c1ce83a1073e12d421a85330aea215442b8803105e10cc320951726a635746ac83f10a0512d607f855508f210d608f896c868f0d0407f828d1046155408f89448683233c14688230aaa1ae404d83470682254421a8943273e0a8c47d4341868e233c411828d06824e7c35c854f0e8a15543a08165073a0e841cf86110af2454c42b883b0dba545c37584b5098a25ea36ec39d089a110c87b8d5c86830a3441188cf0aaa1d041ce83a1073e1cf406291530682357467484d7028233f21a3c8cf051a208c1a385550e82082c1ce83a1073e1cf4062915322a235721a3c555068d184629887a1273e12ea08fc39d074214c4308811e885f44dca8b428d919e0934105842f0dba264c4c18995041625343df820b129a15a4468877924ce2424146891a8dbb233c21789a1134a25544bf86dd11ca0df42ab8531073a0e849408341023e215c41d8141096d1b764aa8a370ef2237a217c9a5104e1b744aa882711ca1ddc499842f12fd1dde1cb82ab0f2226623b9c7730eee1a5c3c54827841603dc496842f12f1209624f812d021e3d2a0d2c533073a0e841cf81a508661904a8b86eb096a45c428241a5905e069236ec5570db92016105819a8f43082c39e89790a7225c239ec5310a6625b236ec15f073e0e8439f85351002215c381442f8a7610ba1a3c39d074251a4375897f0a6245cc2bc434187420e7c2bc834710aa0d0419f8802868f0e841cf801d068a0d1c8a94435873a0e7c299847908690936126897e898b0a84480424d849a208a062c54f018a1ae40229353077a177ca8b427f86c2041c194873c849b09fc2ac84bd04160e7429884c5049a357427d83f90f423222126c27f098a14c42ac84bd04161b7427d824d0f42323a36ec27f098a14c42ac86dd0f4315e41ce83a110aa215c41f883b098e04fc25b46dd87d60fbc647424d80ba093487844c58a6215643a083a1073e454a21ac7a1086909fe13f820b03362014262853b085e0e741d086dd096e20ec42b8313041624b410580f68dbb208c2a986dd023d208e10589908dbb14ec39f83a1073e2154430883f10061e8c2638345067e05041cd8954898b082c1ce83a1132626a447485530a62047c42a8857107e20ec26284b70e2a041c99486dd126920164028553097a14c42a7820b073a0e841cf811f09fa215442b883b096e12d407f86eb02fa545c89b8d5f1aba200a402c20b132a237451b8779129a1efe155898e84ff082c1d0839f02be09fc2ad812311ae211c3cf87d703020d1c402853112991d868a591c70d710f961e4807c8417255410583e512ce06443df876087cb237c1f2897303264edc14f89128f7f13d44bf4551882e15140b385612682034c9a386a70d261374289c0070a590ffe3df882687cb237c1f2877d07fe158c24785950a924c9c0c944118f26467c9df43e587ca144c208442f873a0e8492486f721e510461ff842104160e741d0839f0322154429c8411085e11d4039882d104a20bc41d8433086a12d425b8641014a1bac07f8107117e230c9b782b701063852289c20b0a260f942a8c20b12c2064421788ca87cb0f944bf820b0a2713d44b343e5934a0dfc3a082ab0aa225ec470855d073a14e41d0839f02be200c41c84b71046082c4b18513027e11d41f2455187fe1544105896108ea082c4b0839d091e3f647b480731c39154629c89a50e820ffc1ce83a1073e23940af855d100620e445284b5096e1bac07f87610aa2268492494d124ae24cc320891326de0a9447a45518a92057c105839d07420e7c3bf889f0dd64a1425a8d5f1072200c2a8931a885f11d4217482d873a01cc1f243ff87fe082c27f43ff87fe269446f855f0efa499c14a891e8cdf0edc1da800b04990ffe1ff866e88231044463466f841623944b38475085e19ba1ffc4e707fe1d8641e88ce87ff0ffc29c897e87ff15741bf87410a2625fc1cf83a102be200c41c882d0a92139c105839d096a12dc37580ff02824efc1ff859101361d7c21a847512d10ffe0af83a1073e14fc93488e684ff156c46b876121d9006e1ca801a8417122c46c827f0416236c4748547047a2554105877f07fd236e2b288d911b6151c2ca877f11be255246dc27f134123664aa84e711c620f6208897e89770a7c4804411873a0e8429e81050822514a13fc20b04fe23621ffc2ab11c109fe4aa854307fe157c46d820b073a0e8447289a512fe0414a2987c50f8620f440684bb0dee24cc1cb82950dfa247c49d872f27d20acc99a813304fe0c6a1ffc20b11b2262c4bf84eb07fd236e47b855911b6238c4bf815d02da23b247bc98b12aa0dfc10588e312fe074419182951276247ca6988e491c7082c46c48db8416150c29d88cb0322236a46cc8e50cdf064446743ff8a860e741d0810508224d22105c48b07fe238c10588d90cde2572105c3ff11b2082c47b442f873a0e7c9be8541085d23de47183ff11b2151c11e877f0556266a471c55d07160ffc2a3874511b205fc11e877f077e064c0b288f917c61f5445c876d11ee238c342899891f3030c47188f792920aac4c348e3870e24ec4cc8955123e16d449982a1209a244a1ffc3bf1342262c4bf855b02be0e841cf84eb07fe238a477c549047923b639f83a1073e200c3e09349119d144e0af83a1073e) (ReplayFast.packedGroup 6 0x201405c91d5118f04b49a0482d86c250522ccc0a90b3120160b28245071a20ac4028789113e3dfc40fc6710e1d201633587192a2e1794387478f89e6314237acc3d18520e9462746b580ba52e2322c72113c90ff644f95170cd61e22158c2b117dd0d0640f8341052a2c321a0c37f0aaa13cc36386fb2276215c43085f3207a1e8c14a8b1516160d9c3a987550dfa1bcc3768645122a20b218fc36106fe155440f86b507fa25ac5da8b3918620c7c3c7834127521bd437788048d6b0d841bf8555065213cc00e43fd86fe0ff435a48c38dee279245fc809037a088244bc85302621fde3fa91030fed005600a800b023121fe09f8ef89097050479f48299d02201e06c8ece8dc34c3462b411f8dc203cc425811f245a201a370c0f3023e212c3bf922d0a8e158424785950dc220a434d8a570dae189c27f486ba62e04a405a86750b264a1a425cc5b05562fe2424c0bd1d111de620b90e310d515d62468818883719a4a8b876f02ca152c2449315082e15bc85c90e30bc6106c479411f9096047c0cc94090ae91cf62d181988b3302bc00f411f823e166210cc10702ad047e08f8bf50556315208fc11f048a21fc0798745117e08641558c5f06fe1cf44e683650a6e0dac4248b8b26e641545e2809b064648ba39ecc5f01e60b1c3bc8c330a6622cca8888550d0622c4a5d889721f508660cd88bf17fa047c12280f30e8a05942a782c717c222cc42a873d13ee0e4c3c48f7f043219c4069851c88270e54122816501721d14a27932527824e64338869f082522fe0cc93a3023d22b6338865f0619224619881b9056622449b9489982ce0cc40dc82b3216e22469fe81e9283e4c423bcc2f70ef120a6152829d158d166641485988dc31b84448489798be484c5e245438a8605d49a5487f90fe295c1548bf691232a6c14a8ac6907b511c83c88ac90530a7c1518bf68b3320f4563411f8b32047c5934599852a1662402c6890d0e20a48da47b38f66201239bc737100903ce63080f310972fe4403c29f15dd1cb629d94d08c2f1a348d2880681e70b3c5fc85750c2e03cc396884b032609149e880d3240a21fe15582a514f1212e1678bf90aea185c079872d0326212c16785750c2e15940b38545090e105c2a8934128ba03e4296874910ea19cc1d890b890972fe416785750c2e03cc3968193059e15d442586168f2b1724380c70111221e52425c0d3268d20ae3a490c08e5b06440c6884a81e71fec0c983950ac61d1c1228165016a4e7c1af80f3159242dc15d882b0d3e1cb2415c67304d2010c08c472d8a161cb20e9c04303a5185e5fc8617059e15d441582a51422318c43f94bd14f521fe1b381e1178d212e1b3884985560a9462f8a0f14f20784a5e8bc4905b1c8c424879490571e741558c5a8c2f15d4122908d059e15d45fc81912746034c1c9824505560a941408c3318be273453c81e301460dfc5e283230c2d195632a882990fe201a08fc2ab1699002608f8008900f047c4034805823e20aa3dfc11f23351e5608f88288e6f047c3ca45758aea2fe2372c14320391a9698f923921351a661c981670cda09149ac905f27321ef405986912782104a223c48b081d0e460738e4886870e443be93c885a7164c2c78fec859f0b4c62c8bf501ee2e2419482cf18810b4e3df819b03322fe4169829f068615d2184c2450726059c3a38571088e1a64352835f20d21b94184873686870e4c29a80d32682502434d811d054a4e1c94c8a2703ae07940f18abd0d3a0c8c1a1820f0dd62aac44c914f05c918761c7880521b115d614a8b4e85a71efc5fc819b033215d4239848108f230cc169829f15d90b4e1b393f5273e190407f8c4309e600c40448b8b18be0b4c30e457597f20a7c5fc87bf033220b406983930a6a212c1558aed18be09142ba484ba74620f61558aec905b0aac30ec2951699166614c8bf687030e042cc441ba1e205ea169c3930e8e4f041228167273242dc1af8571016a4e7c2a6928305a6086c42782690836106473386730c3a01944254827848a0e4c0b393592732513c34882870826043c9e082b50a4e3e32411c0b527c11efe0cc8bfb0f7e0aac62e480590f651543fbc41f28911efe5fd829f052a2bc4a048b508f434c349454779890211e4619477784ea03aa3b9c323271d1cf681c92591ec20e345d046e1853e520a36ec121178d18ae40488d28c231fdc86d45e983720acc2f445a5901a1bf22d1c779146d167e335856f02ce04a42a59489082e1224a8390e30bc602cc11083c1077515d684e9510898b1b84348828689770c749e344b585660cc49eb436f8a861f04452836f25ad129e1e680150945047e08f816d100910d61b293f288670e4439783f08417178c1da411f8416047c4c8442f812a007a1f8c56d0ee50e8604d80ff0d710e7e19482ce873b15649d443478ad61fd40c743458fea218a1a0c4a729a106760ce8e66867f14849ad428d834a18aa126c3f1250a10bc35c40ab815602c400f41a58bae1754a8b411f823e13cc4bf411f849a0a34411811f12aa14d41d085550af221843d1839f0e82454c19f8089068a434c89d85a50b3e1bf43918897234a1acc2cf85a3052a1a3208fc24d06822634411828d119e06944b7855512ee047c07f939f120a0a7c4a441a588f206944bb434193420a344118555119e0d0407f8347073a)) (q (ReplayFast.packedGroup 6 0x15a43a3816527d205e4351903f0342127402188ad04d504460648185072e04442b980bf066a070c9c5846522a23eea0e1c7250e560c0c45695170bca09aa088c65f0b56545a024c573033200440648397104a0bdc06281a1015e071408882b10091068644b8862817f070c4668ba6802315cc0cc878f017e46ec35780c900224f9c0e140118f2203243578011072e1e3c34080bf0e4e1ab43b2857304a24e8c34b93e707e24fbc19a87250e5608842df86cf119e3f0c7df8fc11f1218cc2fa81a10d16221443e87bf0ca61bbc3768b868d9f123436794c129e2020ca2247b189e62d1a3c8c6af264e03223c7c6af019215cc10081988e4f4edc357470f9186282a357c573033202fc8dd80c90ce74e8c266c2ab08d70a545ac41c78d5640920e1c8cd038d02fe2b98199019215cc1cb8673038602fc46683f10e5e071e1948b64817f070c33980c9072e15cc15593a307e21cbc05f93b7038e2044419850508f2092661e8b81006230ba0e3c295038d02fe1cb857307e21cbc19a85690e8e05943c580bf1fa2133426c8e6708ca11ac7e3852d08f215345bf8c3b006230b20e3cb1f0dfa2d6a0e1c673019209240e193a3052a071a1a2c32317a1071e1918b1e8387032412488250ce60e5c2b982ab07e21e44392878b179e02fc1bc81c3068a071c63587b1254509261cb856927d21cbc99a88990266228c12446738ce62dcc606803117dd1aae5b98c0d0dee2fba339c0c9072e4e8c3c88660868b02a405783448cc32cb414c8c0688a3120423c8be480230e5c32d866706060044361938a82af51440ab431191b2020a15bc35326c50926159831a848719cc330830c841f083c00f40cf899640fa064c573033215ac0678825019202d49cf9283048609240c7834d1cca0ada185c67502521f8c13442d781c203647444249819e032494185730332209442941bb88a24c6422a40c98ae606640678825019202a405788de819306ec2b98199019e209416b831110a603248a881c502fa145c412856b09ca0efc1e382490092020c46a944106150c462b59335031e0d2c1a6926122a20c2e0be85170d7213941e4947b0e4e071417342d78ae6066406788250222214c2b981990ad606ec067818f069a498415bc3c911190a2e7848f3b02823f1a124d285056d07ce00194228377135c0678573033220940c2812d0262061c0dd8785077e307474880d91db507c61bf8389162d06ee0b286b902220ff488182d7017104b605486aa819f15cc8a881bb0ae606640969341019e0a2c0e4c29516b9033e0dd8573033204b49a081650e8a153c1fe929103924cd41c780cf04060924057833903e605f41888043285907262b983fd252215ac3f8830b09ca12741e4870f115a07c40e480af04d504b60998185025a135c3c785730fee0a2c3c286ae8fef02bc158824a825b04c409687f682f3059424f82b9207e05e493247f5828e3eea357c33508be3f42286cfd11e56051c708445f86460ca45b4428b96ee2fcc6088031820e00c20ddc573033205940dd854d016a0a2c9cf4457877e001a145c56b082e0efc003852d093a127c85d84570ce619843574277800e117a121c131030a1fd4107d1031cc906ee2aa87410ae606640dd850d0a6214cc5ef8b7b06fe0d8419487212752202c3418805023a04cc0c38185176a0abc10787ff03ae090c13b828b167120169a0829516710d06098812d22060d02355c0af0fe91466524832d11950d0609687f5023202a40be851901310c7e1229400856302bc104c0370d7107c608c801f01521ae20ddc1f1037646ec5b982b1181906ee0f8857303320ff440281bb06824cd43f88209063e2382104c00b04110d060cc88050a9e1d140b280cf0412080e101885284130ff494881f30672153c05786b9232a010c1a092210412296c291c29914610d063ab826a837715cc1fe8249266a1fc40dd831fa2a20c2a0ddc57307fa092499a8335252220140dd42498a9e1d140b288dd0407127c81f41f18aaa15cc0cc8251097a231c0f8878504924cd418f820311ad0c7e99a813302ca15cc24f82b901fa45441df846902f20c2c00384de84930d04155831e84071a041bf85550316061442986ab04061c5487d88b9106622cc2bd848118762dfc2918c2c84071a0435580af280223641a982490cee080c18d83150452118c6dd4203866a080a355c555280223641a982490c82199c355871521f622d445c903d1066534445986c718611aae35586af878e0c32355c49d0dd107c62b98199118e15ac0b287450a9e0ff447188e5064e0ce42b983fd0b564a440cc88e9266a07c447687890d563f5c35782a5055628e2476d33523aa059433588ed0262061c05c9103015e1ae4021826a91db43641a6908e91d315cc0cc8853019e02bc35c9195008623a43c48e7701c63842474c66b04d5238e2b983fd0a9e1d140cc856b02ca238c472c49f0a5a4544234830b266a1fc2471c5730332231c2b983fd2522237499a83350377238400580af037642549c086b891c3046435c80a911bf0f2400f48dd87fa153c3a2816510a6236c3c48f7f0ce21c3c24e903e91b719ac46cc0af037609aa463c5550ae6201446388d7864e232c4088833267a15ec467c3bf1521232e1bf82a507360d841b38a48918f0914a0088c70726213c0658346900b09141c9816507fa) (ReplayFast.packedGroup 6 0x1462043c071116621843d1826d0a6611e4053811f09da0dfc2aa801d052a0c7408f920f0e3e1c54276874f06fe2e545b284bb064e021c58942a18a662e3c5b2847710f20a841538b13156252ec52342bb85462b42038cc0f014e047c276857300e20ff43ac8305057516de1518ab6860b1d143c484fd0332066c1828f7f0b6e16c431e873126e61034813475987fa01c4053811f252615cc3c487592916227c8fb8f7e8eb313b423c82808d630acc19893dd10f6447215dc479014e047c276807105750ff6053811f00e24334a6f88b310aa22c49058ba7159a0a743cc8a5c85774a4c140cacd10a230320f8c245019a20ac33388090d22504a088c68b02310336122838f02ca417c3de80a905760d7c14080cd11a501c6a4580a7023e13b42b984791166215442b88b1207a01c43c486b103e20ff47bf8705115a0f0408841f18ae61e2408f920b0a6613b40f883a1174a10345d487c721a50e860b2904d09fa362a0f8c8c3165901c6459885b0f5a11e4a4580a7023e13b42998573219a1ac441381f10eb21d141fe88910dd62cb452e8bef071201c446e909f07421dda3acc533023e13b4866882703e215cc3c2875883e310340f890d28eb3433408f84ed0ae613f46c5889108f2401c52e807127da38ba358d48b0ae61ac41fe86eb014e047c4598857107614cc5b994c917dd1ac65b980a7023e30344188bee8b771c5422245098e3e2112206c759174d0bd614f8aba814f029c17a801107330a7c570436986fa1dca17ac0a717cd09d6a388383173908664e4906b1701055e1908218814f433445180a70d52034ca4240a7814e0a7c0538157002209d2165c2ab179d09d61558afa82af029c14f801102ae2c0a0d7c329172d055e2dd80a7053e22cc43087a310b21eec42a87f306fe004445190cd02ae0cf41cc9341077e4e1c08e827503ae056417a8ab882af232c20640a7814e15cc3c491bb077e0442053c479181e029c86688a30b7614cc0088acd053a06bc8dd8ba714ba1f943418157063a034c1c9828725320d4c9ee834682af14cc2aa857b10b61eb405288590f7615ac1c981570d6205641df8bda835f46ec29985550af60a7442c87bb10ae1fbc05f833516e60da45f78ba714ba041c157815b0596142403581af22ce2f6a053c0110a66029a2ddd0cd29a6228a053cc0f0b76029a34ac695292524069b0830c8c8b0dfc50c43058a9e3dfc182864491ff000c15d48fd877e307247dd25717a11c4e5ca925715610b6e16d832b0e2523e62798b8691ef155c279876691eb14d461e48f396b6495c550427589ee2b6a138c27104ea09cc75f48ed943a495c52446a389ee1a8a41bd119106d23a6147829915fd09c67cd82711da50266881809882070ca40814899852a2262181c66706051176099845c862713a4189483189d620c22e5c3850b950c1e183909286f30df41bc48e58022047a471c3ef1ed1238602b917691bf09149024445871a111233dc5c50cf51dd61b28774880b0df420248dd89da3daa148c3d70521172e09285ca91b31584998474f8ab61d3a28fc0c10a3e4d4246bc66b0ec512ee1b38555003a4cf419684ba91ab14d41b3801c919f0dec1bf8b42919b0ca41b0801c8f930a3c56146458f921d7a25dc9d706ce215c430903d0f4653443a9864509760e6a465c3231581231e37e8bce9187301c43c8c0e91470044a6f801129d5226614c828f1595225e14a8aa0910b08247b2487f911a1ae243eccc5099a0a645964209806a0822431c567242d207ea178790900b2f5c5ee803116d51ffe895801c847308e48e9823e8577091415d47f780721fda172c1b9261e1fdc11c805b05ca02a432f47f7806e4ff4a0c41118ae6140c08847e380760ef23dfc59902ee49923d2d0ad269e09923c8c1a50c510bce2fb82f28f1f087c1028fa684cf4e7c05a82668e4b405479d8e89201e3e7402691630bda09cc961462b90da08ea1c8d4b701d203846e742d785ae0e443924601858a505a15dc1eb0c020aec0f6862a8ed31754a4341b1836201323b2c49d089118c62d686308e5f3b1406e8e048e57159c23793e88e531ca418641a9893a1ca40d44727847e08dc2ed88368bf308ec2fc909485ff0f6417f472585ae3b5a377c74904861ef2367d4211c22512c7e846cb90fe3caa030c06100ae08fa357c2452456417a351c4f318351a2e0b490a28ce718ec9ad465f83724ebc82a46538026452a2cdce2f01ba3b6a20ec1770839081e6fc82071c3d12c61e4911484cf098c25882670bc2098a04cc01f0b3202621f2c3bf07c915a61f183d71c2513662cd86c6899f0aac14a82a514710de61bf837913e511961d1845288bb1cbc0ce44518a2e12743af881f20fd0d0612286ca8607188c36942b1852a4924589420f8076229a088c5730221071623390f68387214c0d041bb82d251e2008c0112915068610780ad003d05e63a382450ed10326064939e825b05047e84111892e1e9480340c98a9a02d420b81ba809340348058f031fb612cc2e786db0c2500462b981990022032446880490ce646ea024c0c9002223449d182f70092120423c8451052a2cf2024c0490022153c064874702ca04447339335025a0d0405f83350562539426784d9271611745794111802203242a7874702ca0444057820282230324024801102221ae40c283970a9e))) (q (q (ReplayFast.packedGroup 6 0x12ee2b7816d02ce094408d80f30aa613b4945444f8022113c1478b02889f059c2b7816d0022046c2aa844f16021364573444f8aaa23f494541a3a07a068c3a982dd8b9219520bdc295162605ec16e430b840221f216fc53116910b7616e820109990b7614a8b5b0ae61e145ae82ab16b20b744de94e9276e01c216ec37f0aaa0aac5ac829f107a2a8459f82a52602510c0dc8683278a441a0d3c2f710f905eea45812982f621f420d8070801b00342a7874502ce19d40949317016a4e7c0d3844f0e0a1c1c93d810f056e0b7416f88910ae24e5418593ef285e252c881417b85ee01c208dc54b02365224a34817b0ef200d489144798756155436383bf183511de0dc882288bf043c92343ab89ee0eaa222c1ad050510162028413882615a4165441387a20f741ef8e16880b38a470e43fd80ce04da1c2c13f1e090e0e9dc86e08703088443293b2855b156415642818b960494275828086eb13ac45b4355919211c21a4c6670db10c260dc90550cbe0dd49fe42f588b6137a16ac2d5211d0b3e33885d70ec50b2e7ed8ffd07b2387a13ac467215d09267f38ff309863cc210cc0d30ba501c616682190492522c03885730e7a06645f383fd05560a9414a8a6f08262cf2124c219059a01c413a824917d20aac1008c3a849301c416683810ae6029c16782490a6a02e443087a30dfa2f9a124c4ed0aa62eec5ce870310aa218481c87a304920a5458d8b9d05960c2417a42758ae6029c1c182ce849313b413a838506aa15f437e89ec8433092410c82cd00e210142d1834885970b2c5ce424980e209221c1c38100e213b45028bb911ea0e0a202c0710702029c05f840517022f9c2da8a04880b2edc5018b7d17c204842ab8361080910e62e88612870b049409189ec84eb09d44fa438180e20e141c0834887fb0a7c1558ade873314d4a684385a19a522c16680710ae62f9c1cc933907090e665f3838517ce07241cc4385852a2cfa1c0c78d05990de605d92db026d086603880a7139214dc10c8c3486ab281c8768be8861f13b42aa83850e3e0c3c28390d286932f9c1558c38859b37ac166430fa416049428442cd80e230fc038830f06920b3427680b90df6215c38a871f10762ee461782a514e2111423b831086930c3c03880a7186a02e443087a304da2e02188c295053e2a5a187c07117cd086605c88570f860862166c0a700e230d20bec88d02f90ac6092812313d10ab6092871f20a50a8634d83548503503c0ab41f18dee53220e4c38f02ce07c205cc553069101c6a458071014e43340e49475017221f49a0840701a60a24187885f03de1ae205cc071219a4e8c0e49475099a02e20e4c0710ae60a040e4878b210a21f20e4c281017201c486683970ae60fc429980a7023e13b42a9857910c21e8c42b903d040244ac9f987130e420dec479938726820c3c47d81c8850302e403890cd0a664e8c26693a3014e047c27685530af2215c81e8201052a2d6c1588b4683932c0437e8ac0817302e403890cd08f214cc053811f29ce154c282885510ae20fc417948b0392168c1409341080e047438a84c925f2144456280a5087219345f64281814e01c486680b92916047ca7381c90b4621f20e4c4790aa60a02066c2a3159902e605c8071219a15cc0e480cc801b003400580af10fd0726468819a8173433403880a7017203369d18660817314cc47284ed08f2154c2bb88550fe60e5c2b9948b061208041f88715019a2cb405c88e4819b080447284ed0ae620d435584fd0d02400c246880500e638b4188948081732e9c5b981250701021e9e78c4c80e301c4043845900e2029c08f8479265a21843d182a50aa6522c04380cd039202e48668827054209140b283932732209c1558a8718de0c7c0dc874504ca4f04338884f0a3902e61228479265a21843d188570fde14cc3a7816508be0aac1bc839307fa02e41568b970a9e0d844168bcf0e320b3446b43fd87fa2da437e8b9887fb20b4a048bce86f30de439089e6819b01c4053811f08f24cb41528857207a14cc3a7948b010e12ec299850f29620aac54380cd07fa1904a688a8c8a1f2764a5d82ab0d36285225dc071010e072223bc2b3066206e41709473244d0ff633580cc8743091440a851a810f01c429980a7010e11e408f920f053e1c7ca4583a11582029c038808729160e84152853308f2483c38a829f052a0c9e1938aa0874322cc152853308f25444341811f241e1c7c3a783a1052a0ff43a28b1f13e2293c1c9831f210e4f0442743fd90c21e8c2aa8bd1163e27c441382a087430a9408f853308f21d3c14a83a10e8a059482689e1112228ea1d0c2a5052a047c27685730f0a0ff41d084cc87fb1e140cc8827147613f46c58890864f111451643058372224a150c3670c0a231a043c0710a66029c23c88b3023e483ca8888610e3e1a0c3d1826d010e0a82153d4bb1491021e03888b310c21e8c136829f010e2ac445988610f4609b4053811f0a6611e4907871f16ca19ac45988610f4609b442b87c326fa029c08f853308f21d3c14a89bf13ca0334589408780e222cc43087a304da215c81e853308f2544434180a7023e483c38f871509da0a7c1bf8555010e1ffc5518295063a0cb4547850f11d9021e03888b310c21e8c136853308f2544434180a7023e483c38f808706ce2d9c14a8b152976) (ReplayFast.packedGroup 6 0x2d49cf8269036607c40218003071a0442097cc0d003a0b34097946902ae047c00e82cd014e13ea0abc6eb04de2fba097c12f034e1554006817b023e06ec6048ba91f162fc428884810af613cc0ab89fe8377029c00e82cd001a4334055c56b07261d142a68165082e0efc9a083c7037614b412681310cba4754055849d27a6177487c417b825e069c00e82cd001a06cc5d48bcf058e16da097c00d219a05ec866801d014e15cc25e84ed025e1e1c0e3412f89da12f4006801d059a15cc095c0d326820be4097812b10f602ac104824b040210ea0d3c1a70062007462841a7803a069c16685331821069e00e81a71821055e42c87bb28a2055a0d3c01d18160074166800d058e0aea0d1c6330c2d05eea69811e82bb05940ae40b9848a0e34415869101710576065869b017309141c6882b20d207b447f880904c901c62b393cb01a20afa006d48b219a00741668071083602e400681a302ba0d84194817b0f6213da0bdc0b9219a003400e84e880e301c42aa81a701724334006825b02f6215c3e1929d052d05ee05c86c702f615ea14bc0b91379069e0d388e510f9069e86680710aaa02e400684ed034e068c0ae837f1199069e00e81a7059901c603880b98ae6066c22b801d059a433414b84b90172047c2b7816707920afa25cc01d059a433414b841b276e0a3c25c42978a5e13b408f83bf09e20a5c351452f8a62155422b86c70a0a120414a8bec88af433400e82cd0a5e4edc20d8536857f153420b845703760f1c29680ab093a0afa29bc531219a003443087a304da2b3c018828f158914be29888551162433400688610f4609b4447801d059a2fb4018852f181114c629890cd001a00c400e829517e514c62b9819b003a14c4638801d059a14ce20d90cc84df041c1374531803a14c460882ab18dd14c600e82cd0a5f0bdc44c44e996be00c45a5415d82ba2cbc0188b2480e32d7400ec01d219a01c4006449b8b32417a189c6a9072a4e6a038c7fb00e109be2988313093613a413744658e162b121d5c29f15f500762b9819b00e2433400e85a305ee1fec43e401d803a433403887fb00622fbc1bdc295168d0076038852f142e1194606836106520dec1cd8811106614bc50b801d07560efc614401d80e20074232c7fb16b500766068c6109da154c1bd8465003914be60683610ae6155c2da836918c210cc5e8420d9eee130c6ee8f1d041a3c5228dc69b26b91466297914a8a2f1d0439f8c708a232ea447b8bf08a1f143c60741f1975207c45cf41c78d0213f40e34353a1c64d9216ac35305a9143e25e840c87074c341c1441389ce104a0f8c53b03e110e660e8bd88683059c1a0412982ba2c3a07dc0fb0251105620a87248407059c10142138ba2084a017c02f08711426742804c84af142412b8d368a1318647bc44f78aaa13da27dd4690cd215340b28417091213ec94683b12a05141e1558aae89f7105c43144f786fe007226fc6830cf1136678082c92005132612a8fbe897706b431f44b98a6a14c457444859786482c62944798ebe1b343b140a7814e4332232c531189d113e2308284882b17ec3fc4359848a4c8c32d835887e3145c91b4347848a099a18ac29f1455046e3c7943a813b046c04e430b837e5042053c071014e0b049e8815c814f0b040ae80d305820574185948b014e4dac35840a780e20c5405384bd261a15cc27e82c102ba522c9a081891b16059c2a684170a5a03e4a2e430b86160b040ae93410582057418a908529160c5405384bd0ae613f498682cd250642a42cd431580e20b040ae85730ff61e22185c2c101a60572053c2c102ba15cc08f80a703360e4c4129283109e0be41a342fb8f72378a0e7c1cf14190b7e3a3856d23c5073e50481cf13b50afe3ee931484bb024400f425b8a6e14c44dd4201890a13ea0d1c53505bd05ee2408b4482bb0034866414b84ba096c229400d801a05ec59641298dce0afa006c00d02f62dca08dc6cb02960514775409d9bca38440a08dda81174d24573400d81160c2c00882010ae6066c0388571072e1d1c0b38417001a15349cf83f10a5a043c82d408b811605ec038809d02520a6408d89c0813b303ca45815d104a004404e838900e246ec5678535250644ec341885328c9057604e94e700e23e2c1c4939322761c542068683071e0acca328185062a0c6c198870c813b3e2c4448c0681170b340bd81a3013a022c14c8c0a8117105c2b784210a6e05740b387410aaa0e2417d844f0e9a1d142a5930d0a5a44ec9c9857909321a1c342885722a61f0c41d84650e2e312c08285af243e12dc04585cf0c121052232c8e515d9113e1c485550a6e03cc276913b0af21a1442b87c318d64d2462542fb8aaa1e8204ec56f02ce105c22787450a9614b424c84790022108429b815d0e8215541c482fb08ca13cc89d93930af2454c34386890d0a215c48587c3107604142d784b9096e027436d85cf0f65113e2278479802223a2227c0110a6e155422782fb09b211964448ae4889f004429b888915fa0bee29b928f11121f0c42b8478834705b408d817b089e12ec07981a305f64f945f942fb891214dc58284ed05f619b442b87c31076314c24d81050b5e12dc04d8464823715bc0b3859f0235068e1c487410d5a108429b815d01e630341b984ed266e44ec9c9808910ae1a1c34487170345)) (q (ReplayFast.packedGroup 6 0x304104857111b6045c008443d82521484104c719048a0e4c1a085e509890046060852f002106262b6819908ae06242d1819a8313025c0cd811f02ce1d142a780ab01c2037406c857901121cd419a8e751f8a383c104843d04de04947948189298a506a137c555053e13ca100c26f040111161ca869f088914be04b861d0a5e06cc2aa42818502025c297455798da484c5e744f189122a2223ec5ad14690d6e23e820506b5122653a86f7148d03de2a2841701ed120e0e4819a88f3141c2b9829f054a13c415d848288db06cc04b811e88cb11940a681431b61119672581471b5d11762fe9272886717d48b24405852a2cda1ccd14b239900062fb8000825b3cfc0968f0a872f0e5c1cc8f17028e37a21ccc14902a237721cbcf1b1eb205146f6430f8556309212dc25b061e05240a78eea861f212c785425b9fa2093677c81431e55073e19183290ad1056627a815882630a542b74117852a119204bc5790156025c08b8433001a1a0419a83bf0a0610e47e64117812e0e5c0e7819b0af202ac2b59475018a0efc2818439103e125c22e83350bf63eec1cc847b0809025e1df85030336073c12680c50a9e15cc2bc80ab02ce045c098951711ae11e432b86c904b60cd41c794d3266a025c41583c70fd5096e2fd8269053e0c3a098c1170872140c0cd81cf049a03142bc80ab0eae096c7d98fcb09121fc42368131067a01cc3b08e0688db066c2bc9341110a077c703846d00e6155a244c19b0a9e1d140e78579266a04cc1018f230412381c316807302ee0e642188e7084b702ac0cd824d0a9e1d142b983350672534c99a820311b6092a08bc4390a06066c126854f0ae615e40558167113e3f447bf92910b560cd433181170266096a126c0ab077e140c21c8616839f0efc0cd80ab0c320cd42a6857902ce140c21c8d49025e127412682690b721fec0e7424d882e15cc30b84890c12093230cc417033602ac99a850308721cac2b984890c2e19a4126c24d2a0d185e3c2800d24a118261e387dc8253182409440a3814642d2309c4650532115a304c29509f518160bb936d111917ee2fd8fb11f660f747da45fb8bf63eec1e98fc88bf70f5c1e88fbc8b3b0cc42ce432d865a301a2f1cf210fea38122e4c5c914b90b3e2a382ce8ba70f241e184fe8ba3177c9844325865a0c945d345cf9f6e3efc2158e728b9743dca7145c9865a0c8c52745b78bc623122d7c37f1175167e24f81188b37118c733832f08c24e2a298c87b2946007a209c505082614c40d984f2881b10342878bfc830315741c593830301029e0538ae88afb151485c42fb8afa0bec0a8814f1ba115f66ef8f23029a3b922bdc123024a27ba170c35700060b822bcc269065215de05584f6838317642ef86d880030bbc36d81c10e46000444e91c11179003600688c08ae700345ff4571801a18822b7c00d16ad15b60068c668ad300345b14557801a2eb22aac00d1745154e0068bcc8a9700345de4537801a2faa29ac00d188d14ce0068c488a630034575452f801a2fd2290c00d13c5144600689f88a0f00346014505801a2ab227dc00d16dd13de0068b8c89e7003455f44f1801a2bda276c00d13b913a60068af48973003452c4483801a2a02240c00d090511960068b5488af0034632441b801a3012209c00d15f110160068c208733003460a433d801a308a187c00d15ad0be62ae837d064604840f090db067a48ca166c58b0a590b2e46f846f29750afe069819285771a6ca5d402386fe008a05cc667255e02e2153c793008a1a92143c691035a0a1a14bc7490e960c3213bc5db2581033609580cd180d09be0068a2884db1014209826d05960f547f3426d87c24e32134c00d1801096e29088628497003454e4201801a4e920f8c72f01c203a46e241eda206166413141cf801a2d4a0e3d371061906ee3878a16834f00345e5415782ba1a6c06886bb280504ae15583aa81ef158429640ab801a03da053d3cf0c96192456e4089801a1bfa018c71f13e100763bf876e8023003491688d118090036a45801d059a003486693d10062029c47c80ab0062029c14f80890022141a044c12b0aaa02ac1bf808910aa22c43b68683053e0a9442b903d0062029c08f830f0a0e00c4053801d059a003412282c7016a055c90a839882af0a9c5b3412b8156007401880a705562e4a055c031014e02ac2798b6c8157029c01881570aaa00742b98b71090202ac3c38b75294a2a9400881c68157029c866800d003a0b3405580a70062003400e82cd219a055c2b9811f061e04ac5b04157803a2dda097c417234d022601880a70d8e14142408b8480630074166803101120032018c12f00620d84194801d059a15340b2800d02ae155413693a9101a2044341903d10661b1c0d380110376073c2b584172682034c1df827708e106ee0d380a7003a0b340068573015606620d3c1570aaa00c4136881110661b1c1bf812f06520074166800d023e13b40d9932d11aa06ec0d38481189906ee2408bbe834f15cc240812b141102aea6980aa82af055c018417b85562a1a0abc01d055631b2097c17f219901c60b2869b00e100c6018800d003a0b34044d3d1219900c609781a70062155404484ed11ca11945f64089834e155409785350af2215c41d836d01121904018874d014e0074166800d17da1c2c56288e5048a) (ReplayFast.packedGroup 6 0x48427384f9025e01cc0c08c6d0773006c235437b83c231b217fc16901ed0bee039812e84f74f440c941f39e4a3f240a38e08828b0fc428a845509ca1064394407f89ba13842244075828a0bfa023d14307d201d411185e721e201a402381f300fe103c0f8407f83e6011c04d914307d20fac03a82230bce43c42f180e900fd07ce023914307d20fac2f390f104f607cc16681f7029e05448b78dd484f7011c8a183e907d6179c87881f303ee053c0a4815106f645bc125c0e11b7d07ce17d8047a2860fa403a82230bce43c421d8047011f092ca874047a2860fa42f390f107d6011c04780e901c6393a047c08f029e0ee2047cdd501ce36ba023c04725ba179c878914307d60fa407f808f059a03a40738db70292104a047c185011e445c13d81f285f7011c2f38405077905160a282fa880b01a40238091003e000c96e914307d601d411185e721e2112c202814508360bea03fc003008e4b748a183e907d601d411185e721e201a40f88db30122007c1de844b083601fc17f441b81f240fa209d1430bce43c403a8069082636bc6d88185077e446a209c4051ba2103e0c287ab2229101604885e7234601fe03f81b923dd0ee64339396874b161c067437b9baa03846de4293854a0a4a1bace9d02863a92149c2a905262caa15dc03b057504160828bee85ff0bec3168143028e374a108c14704220bfc79642cd859a0544421436b96420dac0a1814d1bc10dae7808ee7028e3752136c26d081e04ba157c2af17f10da62c894d6865b0cb45414145828205240a28dd6867b2e3c1948c06864b10b49e6430f8f2e04ba180c13901390b3670e81491bc10aee45385b70771031e2a380aa8173091433380b9018e14720e0c1c107790abe2758bee81e71e7439a93d1027203cc08f82bb081a064c0c6829f055d0aee7948fcf032605dc0a18ef681e74f4424a84ad01e604e49818e5501ce3c82157cb030e3e2b02143c665050e1f72123c735048e103414dc2a5053e28b2143c297299d0a063b287dc84df39d40738fc4849703a40718e6e848f3f140748e0e84130c942e441f581c2039c72141ef8db600ba0e8c5cf1cda10a473741a7874a04ba089d4b30225065619885e8820f0c8c1bf8367048e074402587750b5e041c9d4412f97b60c3c5ed812f17b606540d38bdb03ea2714202833d245a30a45ed81ef18561a641298b78834f059c0fa89c503de30ac5ed8c19034e0a5459b82a5053e0e4c533835915b507d65ed81f5025f04bc50041f583220cf20f7cbdb04120cf4125877d0ef6309461481ef18324fec0fa424b861e4c9c104ca01025e2f6a0f7c1ef184a1fec14c8b3683eb06444e241ef97b60cf43ce8404834f0d9498987c3101a0dfc152829f052a150421a8bb106d62c2452082cb154d04562af811482bf1194728412f825e0c3c19e815f068630aa0cac29f15b5057e14f829515b62cdca5e82a514cd04be19e8bb1052a2cdc155829f184a2b6c3ce922d18561af4614408d8b223842040c15f077e0c048bd815f03ea023413684dd034e025c89992dd01020edc04b812f0a9a0652040c0811ae636041ef8c94834f45ec0fa808d02be13741368301034e44cc96e83b7000e03da0d3d17b03ea0234136830100ca182c84a80d3087615448cf408d8c160c04032909522f6057c9f184dd067a02340c8855101a6059c21d80bd2112119c00382cd0721023608e81d70602057c0d38c2b067a023450082f917b5023618e89eb237a40e44058b9b11ce2ecc155808d175d069e18081df02be138c203415f8602453c0ef815f080e429c2038065060242cc09c8a7d27d653620afc1a722f607d440c840f0602453c03292af02be1d1409d81390d3a03e407b91811135057e032917b1032069c180815f047a4ccc2a4813b1cba52cc21d415f834e45ec0fa8819081e1e0c40c830103be07d428d8f6d0efe177c18081df22be04e472e93d128124afc0af41a7a2f60c040ef81a708ae04e406993d1281207bc21d41a78d5a15ca0afc3930d2a0a1a0a9c2450625041e36d86330e3a1e52046c77f0ca101be08e813306ea03ca036c6ab06fa05d41b0800d065201b462781a713960a545a3879d18a215741b4872127522f04405868320722f8c060815d24ea2b9c14d848880db1aac0ba832906fa0d840af800d0dee1bc437c8107133a0a545ad879d0a2e31c42ae820917a20abc7b087670242054c30887cf0fa21294254874300da01bc38e87af1002023431a8736841305d437b86ab052a2d6c14f82a516020aec54441a7989e05d400686ab04a631443ce837a82eb05d40dd81a70d56068e14a829f162650245584175801a069c5ca86ab02ea26fc0d18b970efa421414a8b1283470d9c0f0829516ca2c4c0ae829f156105d635586ad172a2e1c37986ed0a760d9c497800d053e0a545588b1304121e745b28b97268605d42a1926325ae17cc0d142098d5608240d38b13054a0aec2784209852a1aaa0d3c6ab03130aac5c74129971e31ac37b8c4a8113106c2aa82810a6d0046008856d23d2115c0cd808904de092c055812927b6062414f851108da106a0c4c4ed012e104a094c4fb053e1412044c19901125024055812881135024160833511a215e404b811f01121cd476488691e5204940d340118ada47a422b80c1031219ac0cd9517015610f40cc866b2a2e)))) (q (q (q (ReplayFast.packedGroup 6 0xdec2ea85d70b5205b40b2854905f638842028e251bf236d42e687df0f6a00140bb8dd4800b0b24086800501da40bc6f08e2304ea1a4a174c13524210b663bd875a84271b6c10942a38546188c31282d905bb0f4461c42d98baa17642398623054615f422b42d582b20ee471c85911c550a8e31283bc853b0a8c14e83b9074e3822151cfb11c0a0f547de429d9c060b347da429b9c223ee41dc8fc684f7301c566864d17cd09be1378fe905ce3fba137c3d507b24062123c3b906c63fa210cc04d253e00cc709421586620ba20e8c5cf064a0742100cfff1f423cda0fad01d059a401a0e7c1cf1fda401c1dc8e2e839f073c7f283631c35073e0ac83d91c4d041608289c2838f0a8c274417b86e20c220b9c21506b5054e3db92d724fa0b72079c809038d03560e78555064213ea05cc5c5005a0eb2059c55f2072147c5f140b18536297414e8acc80df02cc152829d159a02cc15280b9273a06440379409016101be05982a9054a02e49ce806f01aa03cc604854702a60d02079d22d181903569ce940900de02cc15482a5273a02340798c0880df4e7406a8167011a4d243e588af00de05cc826406fa73a502406a83730e9a02cc154939d011a2e3c195806f268105ce91487bc82a70b543b140f381e60d02059ca5d053e28b415580b9273a059c04682450322054c15990b7209a0e841a080b301362a144d9832d004605ea0a9c0b9273a064415580d5011a0b64a0489b3171e14f4194810b150a16f40b9817a817308049ce808d02a612e415580b882a70a9413440d5a73a0354a04841881670e3c3a480b281ab035414e82a51589035606a8a5481e719c410c40d5853e289420c9409273902e62418456816702e43de408d811a091c2458442816326b415489c0811b02c4079844b016612940a983dd0efa1a5c3e683370412510c06a808f011a1074a2b40f38ae2054c10040b38162112c0a980b1048e0f743be86970f9a0fc2058c0b1048e0efc05983c322ed02c61048337048e02341df811f0e6a02c47e240b384120cdc08f873504de02c621482a50a1d02460bb8074811b02342398209011d02360fa80b3011a082407481f5048e11cc703939d0122380c13683c1016210648618e0c81630efc0794091848e0ec423980e90162381c64384a52392024413d801f05fe128407c849f1bbe047c2618e0f0c0e111439d427b88e6018c252408d841207d404680b3986e0802046c0e9011902c605980b1152609ec18a41f5841211cc123847509ce07d4252808f229a01d40c283bf027107d607080e7092a07d4a3380371c9a050c72a818528151256470917700b245741ba447581c2039c123847507f23b1c4708e7088eb03a470380e908e6129404694d50ae1091e0418209048e4abc17d8475094a110c19b8c87011e38148cf8e0302b20e9c7038e090b0e033e06788c888eb0cdc23a44558b1e115223ac4750106163c10482fb1c0e01cc247841888eb091c2b88201280a125a123c247088715c4100824527f20662123c487048e0c541ee82450412020c22193f90325110e13380b5011d091e0418495094a47241a784a908961514104833708ea091c047855f08860f1c14344a98106125433684a50a8a11d623793ab0da5115603984748497092c6f0444d889a1152252c337041207c2244ce811b6a0b9c741448181c20364228447f9c660f4c70d4475834e385222ac6c904d9114673c8e8307a63a02225c3150f3a2a4a21ec035007250b221ac5611a3a3d8a147c28f053e0a5454c428f958a0a3c5924433899a19821eec4cf07b904a609482ab0d550c5618a82a505520a745654315862a0a8c1558a1e862b0c5452d4429949e1c7c545441988320aac1528a7288332fb41548a5484f318cc02985f504f2476a209c05d22ed044e0bb811287b7439430d83da881f17b433d416f86ca05ba202c42b086238821f9d17d1ede324c84043f1a8520fe446c43e982b2381a1f3c77b262d0f8e2ad8123107e131a1f0c07317dd04266058bf7171e27ec0848ba487bf3fc40ac901a87bb0f74149852287bb0a4c52d43cf879e18521d6c3cf07590f6e1e78480825f0f9c09743d987b204ba1ebc60f025d0f561ed812e87a70f5c09743d188ea04ba1dec47f025d0ee61ea812e874f0f4c097437b874e04ba1b1c3df025d0be6277812e85cf0f8c09742cd87c204ba0fec3dd025d00060fe8000855b0e3c29842778d8a20da029c053086509961f9859a842f17fc13b40c7818e1d8a0ebc297112906c61b3804b073626e4406853f278505661e8812e82430b342f1407389ea04ba012cc07004a31ac1b383230dfa1ea44078c5b0f76048462583bf02b204ba012cc070646048403981b118da3d8481c880b053e2bec0128dc927aa0be415289d1099a1a0c0eb8a83058e40dc1228285037241541a5914d05ce193c13240259ec21f443cf84570a8e312c1568c5b077a009427a83e883630ee46034073980e2e3c1b08073036231b484284cc83632e3c60383230212316c22b855f06c201cc2a3874502fe03340c9845102ca0ef4296845b0b2901ce22b877b06f50096191845702420b0403985930ef631b42ae818103c24f5417c821706c6013c102802515f61f9c54181b90fb603a40d8407388ae151c1918121077231b40c0807307d308f409743b98772115a1dec32308ae) (ReplayFast.packedGroup 6 0x340628335017e17f40cb829d0b26025a0cbc00d0b220034948923483030e341228175a5d60a0a0adc0331f0504c684d800c800318bc00086288253188c1a44117882e159c14340e3a17e002c822400d801a15ca030c24103e2023c03082611eda445206ac06b01c603a420e8e56819f0c7c0f2801e818f151c3bf85948157402c7f083d32005029e12b88eb15c1025e043808905a60f5480e408985ce0f647fa408788fe38ba036c06d0375014e8b591c680a304fc72c404f82460602008d14b039500362bb826903360664006829f022e0724274400d801a1ab4008804f00a200340cc86ad0022013c2d0846d0a6501462a985970a95013e0cc8089001b066404b800d0336168c027850708f204c2027c0ab09ee047c4188534801b02ac35680110e9a025c06a833509fa0e0c006923c802f0c443e44005877a0b72000c0a70c4a001c04380510bb617642ea85d703f200047fc90311f0a00cc7e987d9102600142318ede800b3fe495781f908c2116c81680531f5608b440c8e3907b2013c8104001810e188c02880a70baa175c31285d90bb600142318461000208b440c812908b6118400380170d6638ec6d283d92046013e2c28578802f115c2438174800307e411b8285002e3d5c25e80cf00023d547d78fad058a09543598a9f0e222e3a000c04f000217d402980c703b60cbc1778ee2800340cc7c38ee10002076481a82ed065e3d1a027c7e70fd21f6c8d28637009e3e1a067cf951d9a3fec02791d900a5031e2fa80531d6a3aa2053c6250c46001c0438051000a176c2ec85d51f723f546aa8f5f03f218dc3ec8883014e08b470883d91fa2118422d88191fae16143598456814f3e4402784611fad021e028800505463f1c2ed8005054601442eb90170bb23f942ea90130c46029c2be875b009a031c0ad8231010e443474440c78c46175c2ea80050e2202fc19e829905960aac583408782b62122028c0a70b22029c2c98051014e175c2ea80050546176c2ec86230c4a0b6404380c7019d05d661c81a71895033e0268fbb20060b143888174818f033c90640878afa0b64063920d18723ffc7ec81a7010d031e02682fb018e033e15583e0818f3ffc7ec8e1d02b6533474040a78c46115c0e385d50c4606f430940518c4a029c2818050814f029c00282a30bb2175431285931f7e3f742c88fff0292053c1ec8f371e0a46cc71040a78c4a45a402885930bb60a8c02680a70bae18942ec80cf00a217542be80c7032e400c1628fd90dea00140ba81fb0c8d065e0398c4f0c9230ba063c5d50bb201442be85db0546013405385d703f21d340d282cf017a031c7ec815b1d01031e05e857f1d0e43f473c40518546176c2ea85d70c4618943c080c7034a01440268085087213642bb40a7800a0a8c2ea85d70c461894053878100a210e47dd40a7819e001415185db0bb217542eb86230c4a164c026857d1f863ec47dd84ab09921acc7e08277037a2314053415b8862044e12c8ae0819f001415185db0bb217542eb86230c4a07e422b80cf02262e3c17182b30c62164c22b804d0afa3f0c7d88fc51872069c1bd821282270b043118457000a0a8c2ed85d90baa175c2c9804d0afa3f0c61c86010226074206ecfb11f760f6470240cf8c4617542eb80cf171e031c3c140cf8c46175c2ea85d90bb60a8c22b82c10b2601342be82c5058630e47f08f070862044c74340058baa188c11a8005032e056c06e80cf1c71056e0028623019e06740cb815b000a08ac11a85db03f238046fa86370fb2204c02984611c75067606e819782b6001423186230c4a065c1ec819d019e3b6a0cec6250c4600140ce81970456222c23185db0b7e033c2c785011d7a3b0c75484d504aa0bcc771419d88c617540678ede832f056c0028463045608d42ed85d503f2370c6e08dcb0c6e1f644418461009e37320adc0050c46118c06785d9046a04a670d80dd1d99033e2c9878b019e1e22027c6b30c6609cc2fa868c800b013c09482a3046a176444580051c263bec09f8f2c822b0e141004005800a189417d4005809e04a42ed82a3046a01342ea85d71c4238946ea8255059212cc0db80050aed013e2ed82a3046a176410c804d045617542eb86230c4a16b42df81f902b604540278e211c3a173425587e121560ebc0028572809f056c1ec8f971ffe17343ec8813009e40042378ecf03b21e9c17585f7200a442c0e7415b9fb23f747098f930b9a09543ec8813009e3f7c2378ecb0f4e17dc0398fe3065e0842097c4d10b0104a6151831d0c4a139c07f860d05f604bc1ff815a80a3014424b40cf84ca06940cb40058c4a069c1bd8421046a0a8c2ed85d50bae188c2df81f9009a04a400280070fce1f6c97681b504a2142416092e1017a4b6c2a490bf066a033c0ce822b1116431c0e28e5f04e22d1a094c4210bb217542eb81a50eb60b3c05e950d07b2164447540058c4a08d42ec80050b0e162c0e740058c4a08ac3118005069e033a002c1f90c4a0a8c11a822b000a108413a82350546176c2ea85d70c4610ec4458235017a0ba409481351e0e389409f8f3884eb18942b08421045608d415185db0baa175c31185950f060a2443e876905d2067609481159c4a0f6480140cf800e158423788c9207e136c06784dd022a1e0c868819d10fa12c43b44005800e176c0268561034e)) (q (ReplayFast.packedGroup 6 0x238c010803903f202ac024c04d009240147808fd90db612cc017404980e601241e98fe303de3bea130c5fd0d92000212fc1a700e63f6212cc07305f2311212bc30d0d2212ea04ec09d05e9030606080e11051029e13580a684ab3ec47de83d31f7505ae032816b20b902ce45892630d0602ca055c0ab07be07f41d38fea849308fc023824081bb037412483b907d1092670183631f65031e4e58c2f00f6313a006c0c7001908f62be800c846f0b54006423188aa0032116c3f3001908ae1f8800c844f10d400640b381660032111c3e7001908661d2800c842f0aec006421390d60032108cf6f00190806269800c81ef03dc00641fb868600320f9c2a70019007600e800c83e31704006401b803600320f5c4250019079e169800c83c71f3400641db8aa200320ecc4110019074e3ce800c83a3161400641cba77e00320e4d3470019071e9a2800c837b4ccc00641bba63e00320d2d22d0019065e2af800c832313e4006418d8ac200320c0c77f001905d63be800c82a3158c00641278aca003208cc19100190446248800c8213123c00640fd890e003207dc595001903ae2c9800c819f162c006409d8b12003204cc587001902462c1800c811f152400640658a8a0032030c3632031016e006856110ea22041a94043801a467401a88e32135009e638871f17a10056006854902ca0914013805f002a51f402193bf0b32016c1c682b906be149c17e82db001a339c643814d1a9216446ab405b8c164662021c00d00be064412283ed04c6010c3574015802a0034013805b00ca017c0f5833303224efc04e808c80bf003401381e300be1e7404792ff001a009c0f281e300be0184047879d28c2024418f8119001a009c0f281e30322017c030808f0f3a5184048818d063e21dc24783e507da09b48eb8892812300349df859909c6097a047c00d00c2017c916802703ca078c18f8191011e026404881e7117d024600693bf0122166204cc00d0abe4244093408f801a017c916802703ca0c7c04c868126ca16643684061801a017c01381e30322023c44982270446089405f857500c1023e006802700be023c0c881e3027207942cc80cf01d60cd404640eb83c604e40f382252656202425082bd07da03f2067c00d245a024404cc1e710124cac11381bd001a1a443fe858d0da5024625082bd0d021ba2047c00d0f3a4682046c3ed00e901ae245800c80bf003401381e503c60c7c122819102ca02fc19a805f011a01ac292852706be09f404c849f012101ae006819100be009c0f181e703ca0c7c03592ff001a009c02f81e303220c7c0f281e700d6003402f802703c61cd42af808d066a079418f854909c6033c04785950f061efc0cb8893042e09b2047c6b5033501ae0068335017e023c09c909109ae033c03586b50b261b3a067c04711c64634120406b877e01aa047c00d0a920594048855f09ca13e403e8007000214b41208417222221b414e408d801a017c01381e3066a02fc0f381e5048a06441a5835701f60c1c046868b0196033a046c00d063e06449df939f0b320af439980910abe13942c784f901d601ae03e80010539017e01381e302ca1d1c1ca817901f61aa40ba9086804f02340c08335011e01ac0138245047e017c31381090d9e06743c1410983020cd4035831f011e042488b819a821300340c0833500d608fc02f8627046e000c18f808f0322152408481510b2a157c09c4109804e0914820811080bf00340c0833500d608fc05f808f004e09140c8805f034a06ec393828320821b2408441bb9c223f441b18fc6834b0034035808f03020cd402f81912436066e006859302a1017e00681910302023c035833500ea08dc2a4800302ca1b3c39382850836017a0a8d41d0a1a0544a2d4175801a15240b2903e82b71ce40ad8b291bc9056e0a681471dd5049e2cf84e4811f00342c7800d00d606041228191017e0cd4047939f0b22049c0068591066a13e418040d581aa377a047c00d03020cd405f806b03220fb404741278f4a0a6a084c3ed20bd03d62c8800c813b164404e406b80d61fb403583f9063e3d92035c181017e01aa075d13710da4caa035c06b03360c7c1f240979dfa3cc40a18fe680d700341228181033a066c18f80cb004e06442a48165027201747ab88e302ea01f400f83510782069414280c1207e128407a873b277e04244048377023e07e40358251012e03aa084c1bd120103ae04d811f03aa049c08480eb1e3a056c124410989d63cbc79e84b31dd103ae08f8a0b265e1f4c81c87d50f5a202c45c80eb090a1afc4738108834b00342b08549063e1ad42ca824502ea1a6c820419d872a49c20cdc00d0302009c1228549010651f4189823d02ae1e0a013c0270302065a0ccc8ef0019065e0cb83bf1109065e0068335017e006c91681910123047c39a813901223ca404bc2b1055615ea048c40d0556155a013c2c7018a003404b8181066a02fc00d819104a2152404885eb0b5217f430383c5047e047c09c836900ea074c0f98f4f072e10a42e38f291c1e3e3c09280268123003404b8181066a006c91681910a92065c0cc828d063e032c11e83c3077e007c09c87350122417c456875726c906660068197088e025a0cbc09703020cd41fb823f011b06040464097801a060419a80bf058e48b406280970f220a74231844e812f) (ReplayFast.packedGroup 6 0xa5c1d88006808f07e438680470c1646ac9a080c7068e064a063c1f9016101a60638f4508061754030404783f2011c8cb81f9008e182c07e806500c2206c2ea8f110baa45b407e818d00ca03ec22692c6808f07e4023806901fa019410e91f322ee206a023c047016d048681c810910e602cc08f40dd83460622028c36b01ce014206cc66f04d902de0308c93026100b64e18c0d0d564ef200cc02d09d612f403a81470986048c505811902ce0f0400c8c871c1e496c07b4019806e4b94471946b003204c407b86ef016d02e6a3580f6805b13ac25e807501b2051c2608123024a12fc505811922d604d404282c101ba0484737919511c63d5c0fc8fb11f7a00b42e280b9102e2084409879b225e06d40a88f8881bb046409a80ff01ce36cc6568cab11c639b46178423084e200c3e09391139503662758f2101ba05dc06c40dd826a036672a8c2f085610b478f85d11e4d01d606c807503f61e4c0cd80dc83f7036403a80fd024203741b181fd008a460c70440d991c607ec0ac80d902863c840758f2a81b307ec0ac805d2296471c7798e4d08c6036474e41fb9e3e050c77881ef80ba471a0e9c07315ce0a7c1f041d1893e13fa0e2d1c900c622a203fc26d0492020403f862a82a3089402640d583c6074c0fd81d1066e082434b817502a206440e28139091a08ac06a819283a31a5c0ba947e82a305d40a8848d01f6023c0f18192838b4c0c36e8a1082bf428407d4127824e064a028c46502be01446db41a986fa1912018c559006216ba043c451035207f40ac8e7c806b021c1c0401380260f3485f85a9049e09b48828035044d06de032810d0363112491c80ed001e002c2e5418b8b9603da0a6c417031a0d52021c05d1a3a010c0e441159e760e9c7a14113832e064407d40ed887e53e2051c42d0225012602e81c51a3900be024802f01d638e2017c02f01d60122017c02f00920f640779020809300bc02480f51c7200bc02483b901ea404a024c3a3046e01241ec8e2080c3019407e90b8805f4abc01780a3022a03b407e81bb047a010409f918300c104fe07e823d082e019487b810c81db00bc07681159b1a35942ec88a081db028c01780ed022a19bc957845b03a21e4c8679019029a3c3208ac0ed01d63fe2076c0a301da3f7412380f51ff103b633780a3005e0f1c0768fa10f26433c786813f1e8103b6867806180c24022051c02f1c3238c42ec83b50bb2304c0dd402f81da386408a8e2b03fa38840178e3501fa082a017c1151c5607f47108c97255e00bc20480fd013a19ba017c1151c5607f471086db01fa42b46f881151c5607f47108c970c1a4abc74a83b70f260ed46dc800b1bb216a425782c9005e04240fc83d703fe30e45c791bf0396028a08ac0f51c7103b616680ed0362045433792af0315045616682e7255e132c08a80ef1aea03da08ac793076a16a4077811483630b341738fff01d640820c5c0ef1aea04360dd80f700820eec2d685a9094d03b6166860d04de03bc7ee40c78bfa03f40de84171906465c10840ab8bfa0424000409f981e21cc4fe409786fe012a048c1170479022680e8fed074e401a043c0050dad01267f482371ffd00fe7598f7b1e9a09e47bc4011810e022480e83d51fd90026455881d1be5001613080eb01ea085c02e803f00121d5c2ee80cf01ea19040038005238e01f404186c30e121a048ac80112832531c2ce92af0dbe09140ef903f1d82062a01fc04900ba00fc00480118eae033c3208011018d0126075826101ea085a01fc0090eae098406780eb01ea001c6b785dd29f21c2413686df00ba40fc8a5880708a1002604b803f0b5203d413080eb0bbe09b402e83cd015617842df80cf0c82001c002808300fa452c8e3804d009211440fc8021012219f412894c721d21f643ef87b5018e138c0cf8d6f1fb23cd478084d909b612cc0db80ed021a3b3c04f8008812f00fc2d480f504c203ac2ef826d00ba0f342f085ad019e1904003817503021b0c33392af2296471c0d884db207e099426e81ef03fa056404b41ef81ce06a20d8c26d238e020c05581b1266a085403641b184da452c03e873304ca0cfc89981190afe06a4063c073018d06a673d83a71d15062e4de8b5b0c062d1a01fc1ef0302098407580f5042e01740c591d3007d062e10b820f0156017440c860b010601f48a5822906161aac0c5819303622024a0481a903bd06c633f857f0c7a11448468254831702ac08c806c807f03d407580cf04c207bc0c086c3042e083c02e8641000e062c8a591c70396085c02e80830472471c8a5820f255e064c9c381b109b600fc13294df04ab0f4418841b185a24cd412a92be831703ac07a80ab00ba06040ba80cf079a450408f845d03160a148a5808300fa471c132823905f2169ca63831d1d821aac1e888cf03622d020c5c03f2296224a01fc03f284a01f48a5843d0316020c8e38239063609562d3833483df098407580f503de085ea7c826c83df0014075820f00ba0984067800703de45041f2914b0072024433e821709b6224c9544091a28203d4271805d07ca00e48e38091019e03ac00388850326059c26d9335031e53d405f833504a9085e33b91eb0ce507be13080eb01ea01740f78677042e0996041807d009307e40558021007200dc02441ef80ba16c431d8639079a4d6c8ce8083238e))) (q (q (ReplayFast.packedGroup 6 0xb6c03640c78f5202e614f89de80db047c03686811f9a0abc275912b0f52282a05bc06f032502360378193016e4e7405c808d066e057405840b98d36063408480d102ae46e496d408d80de02dc0478165031a04240af86c9273a1a6c8bb80b10f7a057424d94030836023205bc06f031a04240af86c9273a417c05840ada73a1a6c0848e410cda465c03040aba73a1a6c0848e410da609b400283c30326032c00a9137013b023c0be409982123db2048c8f100a101f619c82db1b65003e0b3800f01ed00f644580f5007901d60ee801880ab03ac008400f801e149c91c810c801f003c00594e2809b14a42958525088202ec020842e80930e6403e40478082097200fc07900ee007a021cac1096a2a8201bc749094203da019c4d70021006607a8010800300440cc801107ea00cc000900704b60634100813500910006019825b008600441fa80010292006408f403380220fd402e800100ea050c019919522ee3c240738e52806700441fa83fb000200cc0268047006d01360cc8010806708bc114801107de0fd40008075008600cc7f28f9d01220132019c22f045200441f781f900ea0264019805501ce39aa02ac00100aa039c74d92f11c9211bc74b4099802200047ca8f670d7e01542f885c7079e21bc409902f1d623fec2378ecc806708bc11481f9000201d40a180991dde3d540bb86bf006602740708ec2813b11bc8828fad0842103a04cc22f00220fd403a80430002015404c80db25e211bc7c340998002024602a829109d6047a03ac01107de0fec1fa90071fda407403a81f9045208bc7d18f7d0d7e039c2f88e9b00663a4433d8edb084203a203ac01107ea401c02e91770093039c7484043877e004201bd00f015604d404e401180ea01240218011000202448ff803701de118402e914b0156026474881431ca502ae3728f0e813302648b187db10e202ac7fd83d3204502ae2f686b7035502667b383d31ef902460248011012200de01b86b48123012400080ef025a05241264075809203bc0088083046a024400080750259024600880370d6a012203ac14900e9012600881ef0022020c024823500860004048812d000e01747ab914b255e086416b40498022020c02180070002017403e91c7229600e40488089013202ac6be828b009208a420a40ab8086004402e914b01560e9c0738e7e8157004402e914b013b039c749409182863bfc0ac8f08808b33745e7404391c6004600880ef007b004427f82fb0022327c0038219072100ae2fe8065047a105c360811706a900460088029839e00a4015803d201e0d8c719403d85ce07f4713402b839e00a40fa8e2e805300a40cb80fb00ca433a014c1bd01c5004605580110212001c000815b2086011401482f900e6051c08f8e33193e38f40cb9143013a47842e18df51c7e1394017875d033e17bc36d8c4b189e167c32182c10e0100a617d8e2e8003000479d80fd00023cec03580011e7602dc0148f4307a60b9c799802b1bc900a60008f3b0052102c056800101de3cea014c0011e7603bc0008f3b00d6379479f83d901e1000601480011e660fbc6f283eb02b600f40728e5a8053031c021802900023ccc6878d110bfa4c1c6f283631e7e213404886c1027d024602185fd00023ccc0148d111a1e4c1c6f283631e7e04bc426847300ca06c436a4043805200047998f43059a3da46f2402980023ccc1f581bc8003037c05c806500520e8c2398d0f077237942fe80430122000206fc02907ee06f405c40c7818e037a014c0290d7e3d0a014c473022a3d0c05c84210236379401483da823702e40de847307f2045205cc0b91e7e056406f80e71cb6038475480e98332441206fcde501ca396c06f8ea9229a056c05cc0b901d2379416683b91e8603c68678f3281d302e4063c05d2296039c72d40b987f203a46f2403d807a343c6888177017204d205bc0ef1e7d02b679f80ad01061ad447180371e663bac1e98f43046a053c79540ad9e7e37941ec82e71e663d0c078815a80d30924136406386ea053c0a48e98809f27f40278bf8808f049c100400980d2002400583c3077601a40048063039207e405b919700160f0c05680f90796031c1e480470bce31fc08640f98bbe058a056c5ad077500260fc8069232e046c1df811f07620f0406380fd255e03dc05684a1061a03e41f58047016e049420b881d052606b40ce88750506142c1c6822d0e76083400440ad80d207e48cb811b0766007c0a880ad0161054603481f9232e046c1d9801f008e02dca22936d02a2070c8818267032505460fc8a92824b01a40fc818d232e046c1e080c707660ec405b8047082e0194957944501ee0cdc09290e30dc64d9415081510cda2a4a0a8c1f9031a01a48cb811b008e02dca2283370766105c03280fd255e0f041d8812521c6031c07b86e326ca0a8400f91b1015a2a4a092c0fd0fba2194369411b800e01a420b818d00ca4abc08d90f7036d046e07e804703f201a405b8dfb103a046c0928363228637ba092cf99040a081a08dcdfb03fa087c10340b780ba47ca034c0fd00ca07e440d841300d202dc07e80f504d901a60fc85fd00d102de95781bd03f2174c023841700ca046c05b91f307d605cc0c540b7837a07e42e9804701fa019440d80b722ee50da08dc1bd008e07e4904817301ee07441fb811a818f) (ReplayFast.packedGroup 6 0xff41f593650fba0182006c00d001e00040c98187255e002c041803d00ce006405e94b3025204ec0868047012620ac4324019831a0424000800b032606140e383f9072100360008193030a003200bc00b010600f498787f7037207b2000c00b0106011c237800107f204241c84013824a002a000c00b00260424041810d008e03e40004013831a004c084800b0106011c0af846f1d71004e0c685ad0212002c1008083008e1a6c0368001800209b2007c3bf0015003608482d6801700340c9800f03020bec0068193001e002c0098017003246b47b9846f01c9006600680cf000e4abc02180df01a21b2436288c900c240fc23480bd093a03ca00bc00d0326003c009818501ea033c003803d0212014404281f30086005c46481bf0405005e07a80430d9200d413581d28027015c8ce914b007600e4009846f01ca04c4002400b831a00340c9800f01ea002c00b818f069a0e4c00c805305e20084131828e804300f40848233228647fc2408062803306340068193031e0ddc00780f5001604240fb843b04960f840a48143013605bc4e54017801a064c00780f502ea002c084801703ee10ec12c83e1013604cc4e58c51189e2f041918022802f00340c9800f01ea00f40fc81090d5a014c02c90e7229600ec01c8013010e120419780e71da23a7c76a88291d9617bc7764013a29603d436480350092074a007c1090022061416b81610721003602f800b00263144005811914160df40068017001e03d4090880b053e1c84005803d15ce2e1c14a81b926562d1a00bc18d0232042436480cb02bd004e0058bee801f00441ae80e8801b002c00680e517de002c14a869b168d003603a800702324abc084800f235a48e498c800d00760242007c18d0212023c03a80fb000a010c1788130801b00f408491ad24724c6401d807f00a1002e007800b09fe003405981bc801b042400584ff001e23240688319001a004c015400b801e034406f8297001a04240108073001602f432992af0442127400b8029019e40fc0fb4017804200340058653021200ca005c0730016003c01e8109002e08cc00c84d7006a3a440739006806b042401a4019801e00f400b8233255e01cc00580d101be0a5c08480190432000401ac6c9014d006601e800f002e08d4006805300e6042400c80c100c5005e00b802a806703d40144017801e034401092af00e6002c06f8297021211a410c8033207e07c424e86c90442095c47580168067042406780288057042421d4021831a002c0078109255e00aa005c18d001e034486791831ee6019400583cd082e03ac9578286801f003c00688e3004204c4030866d0a310086007805d006a03d40198020806b01cc006800f0ca6238c084808701120014024857e8043003c471800d007a042427f82f100ba0c6409880871a3a16cc2d480350afd003e0068109000e010c01480f50326008400780d880430034084802903264abc07a80cf0086001c1e38021268200fc8f281df08de080c020804f0bbe0392027c18d02120ed41408134807f010c8a1823b007900860c6800d021200a40c992af01ea033c0219143000e00f40fc86ad09ba0614099851301ee04bc0768467076e0ed48cf8081066a00bc03980210b7e03c4160803f036a1f64409804f0146391c7458e691b6e346c747404f821215fc2444029819600a2021c10904da03d4187400d831a0424021818101960032021c05f008601cc60680db159a013c5f380a5034e0f4421b404f981e0beca70818d0232023c01e810900e21a6c27f804f103204b407d80b7063a238c11f40db81b64edc5f3413da88e054a053c453014d04d60328144825f090401e412d81fa0532094c1090251049e01e832c824b020c28d411b8106124a08bc359007904569b7803c818b084c062411180ca0b7a086d4a1007903c6084830281af044406b40ef81fa4fd2075c0fd236103a608486d481cb042436940e3807a2a0a01bc169006d038636f915a81bf188c01e40d18c3e00f205cc66d295200f202fc10902ea1dc40c681e302be03544434043853e0a5403980b901a20bec01e827f00be036c06f847716062c041b381e10085037e61e803d06ce30fc59f81e1096a2ee202fc03d1562017c58940b98232037c05c81191416042406d8a0510464ddc8a1814a81b7042421081a707a2076406d40df823227f206dc1eb04bd034608c80d113fa04640d440d187160df460740cb83ba004205bc41702620bc40c6810904da1b141aa40b382121b140a640b186522e52056c39f0b6a282a055d30f0079018e03180ab1d42050476340ab80c63a9a04ec89715990236033911a8107189c01e405580aa02ca03ec11d0322004200bc01706222c8a036c03d0fc601b4436800b0bf101b608481c0809b023c0b2847d03ad011e08486d6807b04249ce869b008e00f436b404781ea011a01ec047021244b41fb803c808f011c05680b0808f02349ce869b031a0424036807d027a4b6c05d826d008e0134238407d80de0634084939d02be3db400283c322ee02aa036c06f031a04249ce808d02be01b47b68005078602ac8a2889280db4e749b6806f031a0424046815f016e01b40418005005e09b48be82fb01960f2404e833905b601f470280a31bd1032e084808301b101b605b939d26da01bc0c68109001a0f0c1df809d0672)) (q (ReplayFast.packedGroup 6 0x479c4e88025179e001c63687470016003c219400b800204aa003c0010756000400388a500160bdc0778c6b0c821cb46254007a072001c87691bd01ea01f408f400b800230e40128bcf06fa202c41c82a50e42038c5c783310566167491380ff26a61bac6258539243e047c1df83d1003900160008c07000a27f2003d039004221cc08f4005800203340008193001a001c008800b0866072c0b2908502f2005400282b680171d1c0b280af0152004c1ca86a902f20054122800f2856002c0e24013800210ca008c00d000e0efc08f80130002047c091855b17de414c38a840708650036003819302ca008c05a939f044603fc60680fd022203240988499077e0e8c5f782af023e14ec25b83e31071001e0008193181e060c596800717ce002452e80cd016a0062003c0010326303c0c18b2d084211ec003827b0c9200346064007800211ec2108193181e060c59680270f06008c014800705f60044007913321ce00bc71388a704622fba014cc0f071601ac1df8d7f023e2fbc007850f0399009e000847b0326303c0c18b2d001a0332011c001019900363a2800f174e0e1c08f83bf018a0f840068bee804340e48de811d077e0152007c165001d007e4e18c0d26ce2b3200ec0730019005e000846b180d004e000817f1082211c81e87d726f643b49978b2d180e2f9c04f833b00364974606400fa09a0052006c1a703ce07ac7ec400b848a079414140038d3a063407e91b90d4e1a8420b806507860684957803700b6090c1d880608003007400b80030002009c14f80128003000c08c8001003a00341b3800f023e002c06a831d0f522862009c0010016035458140038006005c01e81b90002003400e800b01aa27540ca93c50b4a2f4a001c001003a002c06a84588003005c0108023001600f40148077003e223420f818d0026003c0108119004600a400f9357002e043c013801d001a0d9c000811f255e033c01e821b018e0b8c1918003044a14b482d8317053e2b02009c18d0056005c005803d004600a403b8021003e22340bb80270002003c95780cf01c204c4302841f00260274080852c8057008c01483ef001500a600080f50016020c01e810900d1007e00b8021004600a40e5800b007a007c04a818d05c2000495780cf0a5a003c10d94f7094500a60e580270002060405d82b5006e2b8a013c00b010600f40dc80ab00f201dc22f81ec8047008408c8017003a00341b3800f023e00f418e83310f5200c2010c01d06fe005c006800b010600f401080230d0600a401380e50c82012c18e817a80530a7c00e4027801a0074007811f0ab2005c48781071582022c00e837f001e047c2ac803d03f21f04458876b052a1c541934023801a008400e800f023e0dfc2ac80170eda22d445887c3207a0dbc9a490490f6e4b5c07f86eb0c8204545734021802e064c00e92af053e26dc14a80211379005e00e800d001e047c00b8023004e00a41298831139500a600e800d06ce0dfc1cd880d207a1f0c007811f0ab216bc38b871b073a1ab44df892f012e18cc09e40278046064c00e832901b9008e00e800d06ce003c08f8017007a04640118329017e279414a81231626137c9ea4023823200740068367001e047c3d480ad13c9005e00e800d06ce003c08f800b01aa008c3d48017023202b44f34023803a002c06a81ae802f003400580d513aa2e5c0858c50801b00040c0800b01aa31c400b801d0002003c08f8181001615641bf8b95016216d43908361142e20349d481190f861a0c4e980230236003408140178002002c06a818118e2007400b83650002003c08f8181001603542ac8029068a009c2d74029803a005c000816d032600a40c0802b053e2c02015c18d007a0acc19881e9001e000400592270b3a046c33680b901c241943de816b0559005e015801d0002003c08f81810016020c01e89d30232285c1c38bd1053e0cc458080ab0b3a01dc0878016805700040c0800b01aa31c2014c01d0002060400580d5007a0d9401187c10f8622c440693f3052a00a45af8bd505960a7c5824029803a0004007811f030200f42ac837f0ed62d6c2dd8bd080470074000818126fa30f200ec023003a0004007811f0302002c04180d5007a303c606838900522f9c29f802b1386046404f89fd0f9e030c1c3903d24322e9c34180e50c821d543a8836d0dd62dcc19882e48057003c08f85590016020c1b9931300f61f0432088b124aa0392014c01d0002002c06a8c0f0712003c08f855903023034011811b0d061db445a88b90f861f5404f8119138604148244023a9ba0076596801d007a2b3401182cb174d008e00580d5181e003c08f92af070e06cc4fe8b7300430e4c08b401d8002003c08f81810016020c06a8b2d0132190400e8be7181a495c03d88a5138640e408c809e803b063400580830132241c20b86650cb20f041868037057e035c42e4019860a0052009c00103024562006c0a116010006009800d00320424005808f0226046400081a5003a0de40104019801a0064084800b011e044c000886905ad008604681ca80330064000800d02320424005808f022604e4041803d07da0de42ce810d008e1a040ea8067224a04dc9b2803d0252219200cc18d00020424005800d011e044c43480fb031a04640b2808f00160354084841723721de41e0868f009a) (q (ReplayFast.packedGroup 3 0x464003801113862f9c17d9341023a4e443e287bb07c20552008c3bf000a04644e1800717ce047c00881052721004600280110232270c0038be727f6303400d8c0f0f8222c49058ba7000a034c00882a914ba002646f8022800f001408c89c302ce04145f7853d000e30343a280f7093200240b880130f821fec0ed9341107e303c1df811d023e0abc2ac84c6801300140038c0d0232270c04d80a1037619d45664007800a04644e1810500122974008874d0752007c016864103724cac0094005800a0aac00340018002011200ac00118d900460008c06801f000457d400d80022742005c0011871001e00080051426) (ReplayFast.packedGroup 2 0x50232001c00082ab001900060098001000a034c9a081db077e008c03788df0005000600380010556005a000c001000e0014155801527460a7c0074001800e0dfc00980010556002a000c00501a6001c15584010002002409340078026001408c8105000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30784 : (runProg 6 (evenMask 217) (s30784,get4 s30784 0) p30784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h94 h96 h99 h103 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s30784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7799,(R u1 Z3 1)⟩,⟨Z993,(R (R Z5274 u60 60) u124 124),Z993,Z993⟩,⟨Z1857,(R (R (R Z5744 u60 60) u96 96) u124 124),Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R Z6817 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3816,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1195 u88 88),Z5410,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u8 Z2050 8),Z5976,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2786,Z7009,Z2786,Z2786⟩⟩,⟨⟨Z465,(R Z4343 u106 106),Z465,Z465⟩,⟨Z1394,(R (R Z5506 u60 60) u124 124),Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u124 124),Z6264,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2970 u60 60),Z7265,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4666 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2468 80),Z6632,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3311 u124 124),(R Z7556 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7826 u64 64),Z35⟩,⟨Z1009,Z5317,Z1009,Z1009⟩,⟨Z1924,Z5779,Z1924,Z1924⟩,⟨Z2666,Z6858,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z261 8),Z3866,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1216 24),(R (R Z5428 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u109 Z2128 109),(R Z6028 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2829 103),Z7046,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4414,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1416 12),(R Z5532 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),Z6378,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3021 u60 60),Z7345,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4723 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5657 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),Z6692,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3337,Z7614,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),Z5342,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,(R Z5838 u106 106),Z1957,Z1957⟩,⟨Z2734,Z6887,Z2734,Z2734⟩⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,⟨Z1307,(R (R Z5451 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2196,(R Z6100 u64 64),Z2196,Z2196⟩,⟨Z2867,Z7100,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z568 12),(R Z4518 u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1472 29),Z5557,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),Z6444,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7383,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z924,(R Z5144 u96 96),Z924,Z924⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2523 49),Z6734,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3451,Z7708,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5373,Z1140,Z1140⟩,⟨(R u103 (R u99 Z2009 99) 103),(R (R Z5860 u60 60) u124 124),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2770,Z6951,Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4239,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1354 u94 94),(R (R Z5478 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u99 Z2233 99),Z6172,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2928 113),(R Z7169 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4563 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5587 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6544,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3208 u94 94),Z7523,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z962,(R (R Z5232 u60 60) u124 124),Z962,Z962⟩,⟨Z1837,(R Z5719 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6771,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,Z7745,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7803,(R u1 Z18 1)⟩,⟨Z997,(R Z5294 u106 106),Z997,Z997⟩,⟨Z1862,(R Z5748 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),(R (R Z5415 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2059 103),Z5989,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2805,(R Z7015 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z476,Z4351,Z476,Z476⟩,⟨Z1401,Z5511,Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z6280,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7271 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4682 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),Z5638,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2476 80),Z6648,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7580,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,Z7835,(R u1 Z39 1)⟩,⟨Z1023,Z5322,Z1023,Z1023⟩,⟨Z1936,(R (R Z5786 u60 60) u124 124),Z1936,Z1936⟩,⟨(R Z2675 u124 124),Z6863,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5434,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2148,Z6052,Z2148,Z2148⟩,⟨(R u103 Z2833 103),(R Z7067 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z538,(R Z4442 u106 106),Z538,Z538⟩,⟨(R u12 Z1425 12),(R Z5537 u96 96),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2325 109),Z6392,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,Z7351,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4731,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z5661 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2506 113),(R Z6708 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨(R u93 Z1077 93),Z5350,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,(R Z5846 u106 106),Z1967,Z1967⟩,⟨Z2748,(R Z6900 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z341 103),(R Z4162 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1327,(R Z5459 u96 96),Z1327,Z1327⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,⟨Z2877,Z7126,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z575 12),(R Z4531 u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1483 29),(R Z5570 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6508,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7490,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z928,(R (R Z5162 u60 60) u124 124),Z928,Z928⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5698,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2527 49),Z6741,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3456,Z7712,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3771,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1146 u94 94),Z5380,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5867 u60 60) u124 124),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2774,Z6964,Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4247,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R Z1359 u94 94),(R Z5492 u106 106),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2243,Z6193,Z2243,Z2243⟩,⟨Z2942,Z7181,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4583,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z5597,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6560,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3229,Z7539,Z3229,Z3229⟩⟩,⟨⟨Z970,(R Z5247 u96 96),Z970,Z970⟩,⟨(R u99 Z1845 99),(R Z5723 u96 96),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2574,Z6795,Z2574,Z2574⟩,⟨Z3501,Z7749,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7810,(R u65 Z22 65)⟩,⟨(R u24 Z1001 24),(R (R Z5300 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z1879 45),(R Z5752 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2649 u60 60),(R Z6838 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),Z5419,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2067,Z6004,Z2067,Z2067⟩,⟨Z2817,(R Z7021 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z502,(R (R Z4358 u60 60) u124 124),Z502,Z502⟩,⟨Z1407,Z5517,Z1407,Z1407⟩,⟨(R u45 Z2306 45),(R Z6292 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2997 u106 106),Z7285,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4699 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1592 93),Z5648,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2480 80),Z6664,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3319,(R Z7587 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R Z7847 u64 64),(R u1 Z44 1)⟩,⟨Z1030,(R Z5329 u96 96),Z1030,Z1030⟩,⟨Z1943,(R Z5800 u106 106),Z1943,Z1943⟩,⟨(R Z2680 u124 124),Z6869,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨(R u29 Z1267 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2153,Z6064,Z2153,Z2153⟩,⟨Z2843,Z7087,Z2843,Z2843⟩⟩,⟨⟨Z556,(R (R Z4458 u60 60) u124 124),Z556,Z556⟩,⟨Z1441,Z5542,Z1441,Z1441⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3046 u124 124),Z7356,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z904,(R Z5081 u106 106),Z904,Z904⟩,⟨Z1750,(R (R Z5669 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2511 113),Z6715,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3403,Z7689,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z5361,Z1095,Z1095⟩,⟨Z1972,(R (R (R Z5851 u60 60) u106 106) u124 124),Z1972,Z1972⟩,⟨Z2755,Z6910,Z2755,Z2755⟩⟩,⟨⟨(R u103 Z345 103),Z4194,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1335,(R Z5463 u96 96),Z1335,Z1335⟩,⟨(R u99 Z2220 99),Z6140,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z2888 u88 88),Z7146,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4539 u96 96),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1492 93),Z5575,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z6524,Z2382,Z2382⟩,⟨(R Z3179 u64 64),Z7496,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z932,(R (R Z5187 u60 60) u124 124),Z932,Z932⟩,⟨Z1829,(R (R Z5705 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z6748,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3463,(R Z7717 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3794,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u24 Z1154 24),(R (R Z5387 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2027 103),(R (R Z5872 u60 60) u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2778,Z6985,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),Z4277,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5497,Z1370,Z1370⟩,⟨Z2253,Z6216,Z2253,Z2253⟩,⟨Z2956,Z7238,Z2956,Z2956⟩⟩,⟨⟨(R Z693 u16 16),Z4603,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5604 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2424 109),Z6604,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,Z7543,Z3258,Z3258⟩⟩,⟨⟨Z984,(R (R Z5255 u60 60) u124 124),Z984,Z984⟩,⟨(R u99 Z1849 99),(R (R Z5736 u96 96) u106 106),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3566,Z7756,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7818,(R u65 Z28 65)⟩,⟨Z1005,(R (R Z5311 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u109 Z1905 109),(R (R Z5758 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2653 u60 60),Z6843,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5424 u106 106),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2083,Z6016,Z2083,Z2083⟩,⟨Z2822,Z7037,Z2822,Z2822⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4386,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1411,Z5522,Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z6364,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,Z7312,Z3012,Z3012⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R Z4711 u60 60) u124 124),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u24 Z1617 24),Z5652,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2491 49),Z6680,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,Z7606,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z5336,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1948,(R (R Z5811 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R Z6877 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3885,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),Z5444,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,Z6080,Z2159,Z2159⟩,⟨(R u24 Z2850 24),Z7092,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4502 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R Z5552 u106 106),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2334 45),Z6428,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3050 u124 124),Z7374,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z920,Z5106,Z920,Z920⟩,⟨(R Z1761 u97 97),(R (R Z5677 u60 60) u124 124),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2517 113),Z6726,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,(R Z7696 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,(R Z5368 u96 96),Z1114,Z1114⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨Z2763,Z6925,Z2763,Z2763⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4218,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1347,Z5469,Z1347,Z1347⟩,⟨Z2225,Z6156,Z2225,Z2225⟩,⟨(R Z2892 u88 88),Z7154,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4547 u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6537,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3198,Z7515,Z3198,Z3198⟩⟩,⟨⟨Z957,Z5207,Z957,Z957⟩,⟨Z1833,(R Z5712 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6759,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3488,Z7741,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z183,Z3808,Z183,Z183⟩,⟨Z1167,Z5404,Z1167,Z1167⟩,⟨(R u8 Z2045 8),Z5960,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2782,Z6993,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),(R Z4326 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,Z5502,Z1384,Z1384⟩,⟨Z2273,Z6244,Z2273,Z2273⟩,⟨Z2966,(R Z7247 u64 64),Z2966,Z2966⟩⟩,⟨⟨(R u80 Z710 80),(R Z4655 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1554 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6620,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3292,Z7547,Z3292,Z3292⟩⟩,⟨⟨Z989,(R Z5263 u96 96),Z989,Z989⟩,⟨(R u99 Z1853 99),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2602 113),Z6810,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3578,(R Z7762 u64 64),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7800,(R u1 Z6 1)⟩,⟨(R u24 Z994 24),Z5279,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1858,(R Z5745 u96 96),Z1858,Z1858⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6829,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3818,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1196 u88 88),(R (R Z5412 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2051 u39 39),Z5978,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2787,Z7010,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z471 12),Z4346,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1395,(R (R Z5507 u60 60) u124 124),Z1395,Z1395⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6268,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z2972 u60 60),Z7266,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4675,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5623,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2471 80),Z6636,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7559,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R Z7829 u64 64),(R u1 Z36 1)⟩,⟨Z1017,Z5318,Z1017,Z1017⟩,⟨Z1925,(R (R Z5780 u60 60) u124 124),Z1925,Z1925⟩,⟨Z2667,Z6859,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z262 8),Z3868,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5431,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6036,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u103 Z2830 103),Z7054,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z519 12),Z4418,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1419 12),(R Z5533 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2320 109),Z6380,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3023 u60 60),Z7346,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4726 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5658 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2500 49),Z6696,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3339,(R Z7617 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R Z5345 u106 106),Z1042,Z1042⟩,⟨Z1960,(R Z5839 u106 106),Z1960,Z1960⟩,⟨Z2736,Z6890,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z308 8),Z4139,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1321,(R Z5455 u96 96),Z1321,Z1321⟩,⟨Z2199,Z6104,Z2199,Z2199⟩,⟨Z2868,(R Z7106 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z569 12),(R Z4519 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1473 29),Z5558,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R Z6448 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7387 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z925,(R (R (R Z5145 u60 60) u96 96) u124 124),Z925,Z925⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5691 u106 106),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2524 49),Z6735,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7709,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3765,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5375 u106 106),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u103 (R u99 Z2010 99) 103),(R (R Z5861 u60 60) u124 124),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2771,Z6952,Z2771,Z2771⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4242 u60 60) u124 124),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1355 u94 94),(R Z5489 u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u99 Z2235 99),Z6180,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2933 113),(R Z7172 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4575,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6548,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3209 u94 94),Z7524,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z967,Z5242,Z967,Z967⟩,⟨Z1838,(R Z5720 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z6772,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,Z7746,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7805,(R u65 Z19 65)⟩,⟨Z998,(R (R (R Z5295 u60 60) u106 106) u124 124),Z998,Z998⟩,⟨Z1863,(R Z5749 u96 96),Z1863,Z1863⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6834,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3825,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1200,(R (R Z5416 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u103 Z2061 103),Z5992,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2808 u39 39),Z7016,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z478,Z4353,Z478,Z478⟩,⟨Z1403,Z5512,Z1403,Z1403⟩,⟨(R u45 Z2300 45),Z6284,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2994 u124 124),(R Z7277 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4683 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),Z5639,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2477 80),(R Z6652 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7581,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,Z7844,(R u1 Z41 1)⟩,⟨Z1024,Z5323,Z1024,Z1024⟩,⟨Z1937,(R (R Z5787 u60 60) u124 124),Z1937,Z1937⟩,⟨(R Z2676 u124 124),Z6864,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z282,Z3876,Z282,Z282⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5437,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2150,Z6057,Z2150,Z2150⟩,⟨Z2835,Z7082,Z2835,Z2835⟩⟩,⟨⟨Z550,Z4446,Z550,Z550⟩,⟨(R u12 Z1427 12),(R Z5538 u96 96),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2326 109),Z6396,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,(R Z7352 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5075,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5666,Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R Z6712 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R Z7626 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨(R u93 Z1082 93),Z5353,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R (R (R Z5847 u60 60) u106 106) u124 124),Z1968,Z1968⟩,⟨Z2749,Z6901,Z2749,Z2749⟩⟩,⟨⟨(R u103 Z342 103),(R Z4163 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1328,(R Z5460 u96 96),Z1328,Z1328⟩,⟨(R u99 Z2217 99),Z6120,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2878,Z7129,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z579 12),(R Z4534 u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1489 93),(R Z5571 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6512,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7493,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z929,(R (R (R Z5175 u60 60) u106 106) u124 124),Z929,Z929⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5699 u60 60) u124 124),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2528 49),Z6743,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3458,Z7713,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R (R Z1147 u88 88) u94 94),Z5381,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u103 Z2019 103),(R (R Z5869 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,(R Z6970 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4253,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1360,Z5494,Z1360,Z1360⟩,⟨(R u12 Z2246 12),Z6204,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2946,(R Z7187 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4593 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5598 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6564,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),Z7540,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z979,Z5248,Z979,Z979⟩,⟨(R u99 Z1846 99),(R (R Z5733 u96 96) u106 106),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2575,Z6798,Z2575,Z2575⟩,⟨Z3503,Z7751,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7811 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),(R (R Z5307 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1880 45),(R Z5754 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2650 u60 60),Z6840,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5420 u96 96),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2068,Z6006,Z2068,Z2068⟩,⟨(R u103 Z2819 103),(R Z7026 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4359 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1408,(R (R Z5518 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z6350,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7291 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4703,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1593 93),Z5649,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2481 80),Z6668,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3320,Z7589,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R Z7850 u64 64),(R u1 Z45 1)⟩,⟨Z1031,Z5330,Z1031,Z1031⟩,⟨Z1945,Z5803,Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R Z6873 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u93 Z1281 93),Z5441,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,Z6072,Z2156,Z2156⟩,⟨(R u24 Z2844 24),Z7088,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z557,(R (R Z4459 u60 60) u124 124),Z557,Z557⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5544 u106 106),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2331 45),Z6420,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3047 u124 124),(R Z7361 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z906,Z5084,Z906,Z906⟩,⟨Z1751,Z5670,Z1751,Z1751⟩,⟨(R u113 Z2512 113),Z6720,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3405,Z7690,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),(R Z5363 u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1973,(R Z5852 u106 106),Z1973,Z1973⟩,⟨Z2756,(R Z6916 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u103 Z346 103),Z4198,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1341,Z5464,Z1341,Z1341⟩,⟨Z2222,Z6144,Z2222,Z2222⟩,⟨(R Z2889 u88 88),Z7148,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R (R Z4542 u60 60) u96 96) u124 124),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5577,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6528,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),Z7499,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z933,(R (R Z5190 u60 60) u124 124),Z933,Z933⟩,⟨Z1830,(R (R Z5706 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6753,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3464,Z7725,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3797,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u24 Z1155 24),(R Z5399 u106 106),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2030,Z5902,Z2030,Z2030⟩,⟨Z2779,Z6987,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z4297,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5499,Z1380,Z1380⟩,⟨(R u12 Z2255 12),Z6224,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2963,Z7240,Z2963,Z2963⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4611 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2435,Z6608,Z2435,Z2435⟩,⟨Z3260,Z7544,Z3260,Z3260⟩⟩,⟨⟨Z985,Z5257,Z985,Z985⟩,⟨(R u99 Z1850 99),(R (R Z5737 u96 96) u106 106),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2586 49),Z6804,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3572,Z7757,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3635,Z7820,(R u65 Z29 65)⟩,⟨(R u24 Z1006 24),Z5313,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1906 109),(R Z5770 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2654 u60 60),(R Z6847 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨(R u24 Z1212 24),Z5425,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u45 Z2084 45),Z6020,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),Z7039,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4403,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1412,Z5523,Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6370,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3016,Z7313,Z3016,Z3016⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4719,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5653 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z6682,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,Z7608,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),(R (R Z5337 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,Z5812,Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z6880 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3886,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),Z5445,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z6084,Z2161,Z2161⟩,⟨(R u24 Z2853 24),Z7093,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4503 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),Z5553,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z6432,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,(R Z7376 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z921,(R Z5108 u106 106),Z921,Z921⟩,⟨(R (R Z1762 u97 97) u106 106),Z5678,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2519 113),(R Z6730 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3434,Z7705,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R Z5369 u96 96),Z1127,Z1127⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5857 u60 60) u124 124),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2764,(R Z6931 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z357 8),(R Z4227 u106 106),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1348,(R (R Z5470 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u99 Z2229 99),Z6160,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u49 Z2895 49),(R Z7157 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4550 u96 96),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6540,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3205,Z7516,Z3205,Z3205⟩⟩,⟨⟨Z958,(R Z5215 u106 106),Z958,Z958⟩,⟨Z1834,(R (R (R Z5714 u60 60) u96 96) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2552 113),(R Z6763 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z7742,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3810,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1186,(R (R Z5405 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u8 Z2046 8),Z5964,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2783,Z6994,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z452 65),(R Z4327 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1385,(R (R Z5503 u60 60) u124 124),Z1385,Z1385⟩,⟨(R (R Z2290 u76 76) u106 106),Z6252,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z2967 u60 60),Z7249,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4659 u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1555 29),(R Z5618 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6624,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3293,Z7548,Z3293,Z3293⟩⟩,⟨⟨(R u24 Z990 24),(R Z5264 u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u99 Z1854 99),(R Z5741 u96 96),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2603 113),Z6811,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3579,(R Z7765 u64 64),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,Z7801,(R u1 Z9 1)⟩,⟨(R u24 Z995 24),(R (R Z5282 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1859,(R Z5746 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2614 113),Z6831,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3820,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1197 u88 88),Z5413,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2057 103),Z5980,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2796,Z7011,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z472 12),Z4347,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1396,Z5508,Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z6272,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,Z7267,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z755 80),Z4678,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R Z5634 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2472,Z6640,Z2472,Z2472⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7560 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R Z7831 u64 64),(R u1 Z37 1)⟩,⟨Z1018,(R Z5320 u106 106),Z1018,Z1018⟩,⟨Z1930,(R (R Z5783 u60 60) u124 124),Z1930,Z1930⟩,⟨Z2670,Z6860,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z263 8),Z3873,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5432 u96 96),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2139,Z6040,Z2139,Z2139⟩,⟨Z2831,Z7057,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z522 12),Z4422,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1421 12),(R (R Z5535 u96 96) u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2322 109),Z6384,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z7347,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4727 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5659 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2502 49),(R Z6698 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3361,Z7618,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z5348,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,(R (R (R Z5840 u60 60) u106 106) u124 124),Z1962,Z1962⟩,⟨Z2742,Z6893,Z2742,Z2742⟩⟩,⟨⟨(R Z326 u39 39),(R Z4146 u96 96),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1322,(R (R Z5457 u96 96) u106 106),Z1322,Z1322⟩,⟨(R Z2210 u35 35),Z6108,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2871,Z7120,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4527 u96 96) u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1475 29),(R Z5568 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2357 109),Z6496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7390,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,(R (R Z5154 u60 60) u124 124),Z926,Z926⟩,⟨(R u99 Z1799 99),Z5694,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2525 49),Z6737,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3454,Z7710,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5378,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u103 Z2013 103),(R (R Z5863 u60 60) u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2772,Z6953,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4243 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1356 u94 94),(R Z5490 u106 106),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z7177,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4578 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z6552,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩,⟨⟨Z968,(R (R Z5244 u60 60) u124 124),Z968,Z968⟩,⟨(R Z1840 u35 35),(R Z5721 u96 96),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2557 113),(R Z6778 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,(R Z7747 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7806,(R u65 Z20 65)⟩,⟨Z999,(R Z5296 u106 106),Z999,Z999⟩,⟨Z1864,(R (R (R Z5750 u60 60) u96 96) u124 124),Z1864,Z1864⟩,⟨Z2628,Z6836,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1203 24),Z5417,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2062 103),Z6000,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2810 u39 39),Z7017,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z484,Z4354,Z484,Z484⟩,⟨Z1404,(R Z5514 u106 106),Z1404,Z1404⟩,⟨(R u45 Z2301 45),Z6288,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7278,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z767,Z4687,Z767,Z767⟩,⟨(R u93 Z1590 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2478,Z6656,Z2478,Z2478⟩,⟨Z3317,Z7582,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R Z7845 u64 64),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5324 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1940,(R Z5798 u106 106),Z1940,Z1940⟩,⟨(R Z2678 u124 124),Z6866,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨Z2151,Z6059,Z2151,Z2151⟩,⟨Z2840,Z7084,Z2840,Z2840⟩⟩,⟨⟨Z551,Z4451,Z551,Z551⟩,⟨(R u12 Z1430 12),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2328 109),(R Z6400 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3043,Z7354,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5077 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5667,Z1736,Z1736⟩,⟨(R u113 Z2508 113),Z6713,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R Z7629 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),Z5357,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z5848 u106 106),Z1969,Z1969⟩,⟨Z2750,Z6906,Z2750,Z2750⟩⟩,⟨⟨Z343,(R (R Z4178 u60 60) u124 124),Z343,Z343⟩,⟨Z1329,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1329,Z1329⟩,⟨Z2218,Z6128,Z2218,Z2218⟩,⟨Z2880,(R Z7136 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u12 Z580 12),(R Z4535 u96 96),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1490 93),Z5573,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6516,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z7494,Z3158,Z3158⟩⟩,⟨⟨Z930,Z5179,Z930,Z930⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5701,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u49 Z2529 49),Z6744,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3460,Z7715,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3774,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1148,(R Z5383 u106 106),Z1148,Z1148⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5870 u60 60) u124 124),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2776,Z6982,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z408 1),Z4258,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5495,Z1368,Z1368⟩,⟨(R u12 Z2249 12),Z6208,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2952,Z7207,Z2952,Z2952⟩⟩,⟨⟨Z671,(R Z4595 u106 106),Z671,Z671⟩,⟨(R u29 Z1507 29),(R (R Z5601 u96 96) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6568 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3235 u64 64),Z7541,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z980,Z5249,Z980,Z980⟩,⟨(R u99 Z1847 99),(R (R Z5734 u96 96) u106 106),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2576 49),Z6799,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3506,(R Z7753 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7814 u64 64),(R u65 Z25 65)⟩,⟨Z1003,Z5309,Z1003,Z1003⟩,⟨(R Z1894 u39 39),Z5756,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2651,Z6841,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z227 65),Z3850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5421,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2070,Z6008,Z2070,Z2070⟩,⟨Z2820,Z7029,Z2820,Z2820⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4373,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1409,Z5519,Z1409,Z1409⟩,⟨(R u109 Z2313 109),Z6352,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z7307,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4707,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2482,(R Z6672 u64 64),Z2482,Z2482⟩,⟨Z3325,(R Z7596 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R Z7851 u64 64),(R u65 Z62 65)⟩,⟨Z1035,Z5334,Z1035,Z1035⟩,⟨Z1946,(R (R Z5804 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u49 Z2700 49),Z6875,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨(R u93 Z1286 93),Z5442,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,Z6074,Z2157,Z2157⟩,⟨Z2846,Z7089,Z2846,Z2846⟩⟩,⟨⟨(R Z559 u76 76),Z4463,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),Z5547,(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2332 45),Z6424,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3048 u124 124),Z7370,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z907,Z5089,Z907,Z907⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5673 u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2514 113),Z6723,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,Z7691,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),(R (R Z5366 u96 96) u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1974,Z5853,Z1974,Z1974⟩,⟨Z2757,Z6921,Z2757,Z2757⟩⟩,⟨⟨(R Z347 u72 72),Z4206,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1342,(R Z5466 u106 106),Z1342,Z1342⟩,⟨(R u99 Z2223 99),Z6148,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z2890 u88 88),Z7150,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R (R Z4543 u60 60) u96 96) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6530 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3182 u64 64),(R Z7500 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z934,(R (R Z5191 u60 60) u124 124),Z934,Z934⟩,⟨Z1831,Z5707,Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z6756,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,(R Z7726 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3799,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1158 24),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u8 Z2043 8),Z5922,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2780,Z6990,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4303 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5500 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u12 Z2257 12),(R Z6232 u64 64),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2964,Z7241,Z2964,Z2964⟩⟩,⟨⟨(R Z695 u16 16),Z4618,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1526,(R Z5606 u96 96),Z1526,Z1526⟩,⟨(R Z2456 u64 64),Z6612,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,(R Z7545 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z986,(R Z5259 u96 96),Z986,Z986⟩,⟨(R u99 Z1851 99),(R Z5738 u96 96),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,(R Z7758 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7822 u64 64),(R u65 Z31 65)⟩,⟨(R u24 Z1007 24),Z5314,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2660,Z6856,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z249 8),Z3857,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5426,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u109 Z2121 109),Z6024,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2827 103),Z7042,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z512,Z4406,Z512,Z512⟩,⟨Z1413,Z5526,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6372,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3017,Z7314,Z3017,Z3017⟩⟩,⟨⟨Z830,(R (R Z4721 u60 60) u124 124),Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5654 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6684,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3331,(R Z7611 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1039,Z5339,Z1039,Z1039⟩,⟨Z1954,(R (R Z5814 u60 60) u124 124),Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R Z6882 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3963 u60 60) u124 124),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),Z5448,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z6088,Z2189,Z2189⟩,⟨(R u24 Z2856 24),(R Z7094 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z563 u76 76),Z4506,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1469 29),Z5555,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),Z6436,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,Z7380,Z3105,Z3105⟩⟩,⟨⟨Z922,(R (R Z5112 u60 60) u124 124),Z922,Z922⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z5688 u106 106),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6731,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3437,Z7706,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3762,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1128,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1128,Z1128⟩,⟨(R u103 Z2006 103),Z5858,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2768,Z6946,Z2768,Z2768⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4235,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1349,(R Z5474 u106 106),Z1349,Z1349⟩,⟨(R u99 Z2230 99),Z6164,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4551 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6541,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3206 u94 94),Z7517,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z959,Z5217,Z959,Z959⟩,⟨Z1835,(R Z5715 u96 96),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6765,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7743,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3811,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1191,Z5408,Z1191,Z1191⟩,⟨(R u8 Z2048 8),Z5968,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2784,Z6995,Z2784,Z2784⟩⟩,⟨⟨Z455,Z4330,Z455,Z455⟩,⟨Z1388,Z5504,Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6253,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z2968 u60 60),Z7251,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4662 u60 60) u106 106) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1556 29),Z5619,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6626 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3298,(R Z7551 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z991,(R (R (R Z5265 u60 60) u96 96) u124 124),Z991,Z991⟩,⟨Z1855,(R Z5742 u96 96),Z1855,Z1855⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6812,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3585,Z7797,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3602,(R Z7802 u64 64),(R u1 Z11 1)⟩,⟨(R u24 Z996 24),Z5283,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1860,(R (R (R Z5747 u60 60) u96 96) u124 124),Z1860,Z1860⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6832,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z194,Z3821,Z194,Z194⟩,⟨(R Z1198 u88 88),Z5414,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2058 103),Z5988,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2802,Z7013,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z475 12),Z4350,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1400,(R Z5510 u96 96),Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z6276,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,Z7269,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z756 80),Z4679,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5635 u60 60) u106 106) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2474 80),Z6644,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3314 u96 96),(R Z7563 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3660,(R Z7832 u64 64),(R u1 Z38 1)⟩,⟨Z1019,Z5321,Z1019,Z1019⟩,⟨Z1935,Z5784,Z1935,Z1935⟩,⟨Z2673,(R Z6862 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u24 Z1219 24),Z5433,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2144,Z6048,Z2144,Z2144⟩,⟨(R u103 Z2832 103),Z7061,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z531,(R Z4426 u96 96),Z531,Z531⟩,⟨Z1424,(R Z5536 u96 96),Z1424,Z1424⟩,⟨(R u109 Z2323 109),Z6388,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z7348,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4730,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1725,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1725,Z1725⟩,⟨(R u49 Z2505 49),(R Z6700 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3368,(R Z7622 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,(R (R (R Z5844 u60 60) u106 106) u124 124),Z1963,Z1963⟩,⟨Z2743,Z6894,Z2743,Z2743⟩⟩,⟨⟨Z340,Z4151,Z340,Z340⟩,⟨Z1323,(R Z5458 u96 96),Z1323,Z1323⟩,⟨(R Z2211 u35 35),Z6114,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2874,Z7121,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z574 12),(R Z4530 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1476 29),(R (R (R Z5569 u60 60) u106 106) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2358 109),Z6504,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7394 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,(R Z5158 u106 106),Z927,Z927⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5695 u60 60) u124 124),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2526 49),Z6740,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3455,(R Z7711 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3769,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5379 u60 60) u124 124),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5866 u60 60) u124 124),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2773,Z6955,Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4246,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1358 u94 94),(R (R (R Z5491 u60 60) u106 106) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,Z6192,Z2242,Z2242⟩,⟨(R u113 Z2939 113),Z7180,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4579 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),Z5596,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6556,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3228,(R Z7530 u64 64),Z3228,Z3228⟩⟩,⟨⟨Z969,Z5246,Z969,Z969⟩,⟨(R Z1843 u35 35),(R (R (R Z5722 u60 60) u96 96) u124 124),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,Z7748,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7807 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1000 24),Z5299,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1870,(R (R (R Z5751 u60 60) u96 96) u124 124),Z1870,Z1870⟩,⟨Z2647,Z6837,Z2647,Z2647⟩⟩,⟨⟨Z218,Z3843,Z218,Z218⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5418,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u103 Z2064 103),Z6001,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2816 103),Z7018,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z491,(R (R Z4357 u60 60) u124 124),Z491,Z491⟩,⟨Z1406,Z5516,Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R Z6290 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7282 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z776,Z4695,Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2479 80),Z6660,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3318,Z7586,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z7846,(R u1 Z43 1)⟩,⟨Z1029,Z5328,Z1029,Z1029⟩,⟨Z1941,(R (R (R Z5799 u60 60) u106 106) u124 124),Z1941,Z1941⟩,⟨(R Z2679 u124 124),(R Z6868 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨(R u29 Z1255 29),Z5439,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z6060,Z2152,Z2152⟩,⟨Z2841,Z7085,Z2841,Z2841⟩⟩,⟨⟨Z555,(R (R Z4457 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1435 u60 60),(R Z5540 u96 96),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2329,Z6408,Z2329,Z2329⟩,⟨Z3044,Z7355,Z3044,Z3044⟩⟩,⟨⟨Z883,Z5078,Z883,Z883⟩,⟨Z1737,Z5668,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6714,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3401,(R Z7631 u64 64),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z5360 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1971,(R (R (R Z5850 u60 60) u106 106) u124 124),Z1971,Z1971⟩,⟨Z2754,Z6909,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4179 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1330,(R Z5462 u96 96),Z1330,Z1330⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨Z2883,Z7145,Z2883,Z2883⟩⟩,⟨⟨(R u12 Z581 12),(R Z4538 u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1491 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6520,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3176,Z7495,Z3176,Z3176⟩⟩,⟨⟨Z931,Z5183,Z931,Z931⟩,⟨Z1818,(R (R Z5702 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2530 49),(R Z6747 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3462,Z7716,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3793,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u24 Z1149 24),Z5386,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5871,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2777,Z6984,Z2777,Z2777⟩⟩,⟨⟨Z429,(R Z4270 u96 96),Z429,Z429⟩,⟨Z1369,(R (R Z5496 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u12 Z2251 12),Z6212,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2953,(R Z7226 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z692 u16 16),Z4599,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5603 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6602,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3242,Z7542,Z3242,Z3242⟩⟩,⟨⟨Z981,Z5254,Z981,Z981⟩,⟨(R u99 Z1848 99),(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2577 49),Z6800,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3564,Z7754,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7816 u64 64),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z5310 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5757,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2652 u60 60),Z6842,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3853,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1210 24),Z5422,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2082 u72 72),Z6012,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2821 103),(R Z7033 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4378 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,(R Z5521 u96 96),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,Z7309,Z3011,Z3011⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z4710 u60 60) u124 124),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1595 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6676,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z7605,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z5335,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1947,Z5807,Z1947,Z1947⟩,⟨Z2705,Z6876,Z2705,Z2705⟩⟩,⟨⟨(R Z294 u72 72),Z3883,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5443 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,Z6076,Z2158,Z2158⟩,⟨(R u24 Z2847 24),Z7091,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4470 u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z5548 u60 60) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2333 45),Z6426,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3049 u124 124),Z7372,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z908,(R (R Z5099 u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1760 u97 97) u106 106),Z5674,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2515 113),Z6724,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,Z7692,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),(R Z5367 u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1975,(R (R Z5854 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2762,Z6924,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z354 8),(R Z4210 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1343,Z5468,Z1343,Z1343⟩,⟨(R u99 Z2224 99),Z6152,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z2891 u88 88),(R Z7151 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4546 u96 96),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5579,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6532 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3195,Z7514,Z3195,Z3195⟩⟩,⟨⟨Z936,(R (R Z5205 u60 60) u124 124),Z936,Z936⟩,⟨Z1832,(R (R Z5710 u96 96) u106 106),Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z6757,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3467,(R Z7729 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z177,Z3800,Z177,Z177⟩,⟨Z1161,(R Z5401 u106 106),Z1161,Z1161⟩,⟨Z2044,Z5956,Z2044,Z2044⟩,⟨Z2781,(R Z6991 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5501,Z1383,Z1383⟩,⟨(R u12 Z2260 12),Z6240,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2965,Z7246,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z708 80),(R Z4651 u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1553,(R Z5607 u96 96),Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z6616,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3263,Z7546,Z3263,Z3263⟩⟩,⟨⟨Z988,(R Z5262 u96 96),Z988,Z988⟩,⟨(R u99 Z1852 99),(R Z5739 u96 96),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2590 49),Z6807,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3575,Z7761,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3639,Z7825,(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1008 24),(R Z5316 u96 96),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5776 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2661,Z6857,Z2661,Z2661⟩⟩,⟨⟨Z256,Z3861,Z256,Z256⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5427,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u109 Z2122 109),(R Z6026 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2828,Z7045,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4411 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1414,(R (R Z5529 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6376,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,Z7343,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4722 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5656 u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R Z6688 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3333,Z7612,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),Z5340,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R (R Z5815 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2731,(R Z6883 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),Z4131,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1304,Z5449,Z1304,Z1304⟩,⟨Z2193,Z6092,Z2193,Z2193⟩,⟨(R u24 Z2859 24),Z7099,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4514 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1471 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z6440,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7382 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z923,(R (R Z5124 u60 60) u124 124),Z923,Z923⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5689 u106 106),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2522,Z6732,Z2522,Z2522⟩,⟨Z3439,Z7707,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R Z5372 u96 96),Z1131,Z1131⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5859,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2769,Z6949,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z360 8),Z4238,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1353,Z5477,Z1353,Z1353⟩,⟨(R u99 Z2232 99),(R Z6168 u64 64),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u113 Z2927 113),(R Z7166 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4554,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5586,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2409 109),Z6543,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3207 u94 94),(R Z7521 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z960,(R (R Z5219 u60 60) u124 124),Z960,Z960⟩,⟨Z1836,(R (R Z5718 u96 96) u106 106),Z1836,Z1836⟩,⟨(R u113 Z2554 113),Z6768,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,Z7744,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3813,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R (R Z5409 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u8 Z2049 8),Z5974,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2785,(R Z7000 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z459,Z4334,Z459,Z459⟩,⟨Z1389,Z5505,Z1389,Z1389⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6256,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R Z2969 u60 60),(R Z7256 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z724,(R (R (R Z4663 u60 60) u106 106) u124 124),Z724,Z724⟩,⟨(R u29 Z1557 29),Z5621,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6628 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3304,Z7552,Z3304,Z3304⟩⟩,⟨⟨Z992,(R Z5266 u96 96),Z992,Z992⟩,⟨Z1856,(R Z5743 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6813,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,Z7798,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30784 ok30784)
