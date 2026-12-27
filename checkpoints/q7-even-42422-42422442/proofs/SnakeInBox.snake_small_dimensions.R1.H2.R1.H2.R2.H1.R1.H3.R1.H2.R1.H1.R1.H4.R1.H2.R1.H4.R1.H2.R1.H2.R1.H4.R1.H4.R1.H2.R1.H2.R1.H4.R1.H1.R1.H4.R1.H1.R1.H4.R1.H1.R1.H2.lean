import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s23383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720896249823248) (lf 57349) (lf 57349)) (node (lf 11745411214) (lf 8560226073697495678984) (lf 11745411214) (lf 11745411214)) (node (lf 1108004270019068054) (lf 140753326932038) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3514795)) (node (node (lf 79791760605864921497911300) (lf 138548935098396) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105565532897448) (lf 7969732108252646506510) (lf 105565532897448) (lf 105565532897448)) (lf 12986944728738600517712) (lf 3342663)) (node (node (lf 2080563219) (lf 98967723868206) (lf 2080563219) (lf 2080563219)) (node (lf 57730333745223) (lf 8560226081394077073430) (lf 57730333745223) (lf 57730333745223)) (lf 7047274567) (lf 109955994902544)) (node (node (lf 1351843) (lf 139652339056726) (lf 1351843) (lf 1351843)) (node (lf 130856783577290) (lf 1153055656032239652) (lf 130856783577290) (lf 130856783577290)) (lf 140204310421719) (lf 1008905279020490804))) (node (node (node (lf 1335435) (lf 900818886352863248) (lf 1335435) (lf 1335435)) (node (lf 31339638464533) (lf 6789041407241773760524) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509769) (lf 1153056758496673872) (lf 123709622509769) (lf 123709622509769)) (lf 3424537)) (node (node (lf 42334217707533) (lf 9298059819944828796958) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362592311) (lf 1153040261392826382) (lf 4362592311) (lf 4362592311)) (lf 15101272273) (lf 3375457)) (node (node (lf 963870386419851410) (lf 7527136372163099492404) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 114912455598217) (lf 8560036937906308562980) (lf 114912455598217) (lf 114912455598217)) (lf 128108608430249) (lf 783712101566103580)) (node (node (lf 8486285992611741450374) (lf 7969633025762309292040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206733) (lf 140749836959800) (lf 15101206733) (lf 15101206733)) (lf 7986683961) (lf 1135012667535679552))) (node (node (node (lf 9463472261) (lf 13690830864) (lf 9463472261) (lf 9463472261)) (node (lf 93694038668630720082395158) (lf 9002749775282748817420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 1153056760375722092) (lf 6510321693) (lf 6510321693)) (lf 3326245)) (node (node (lf 81604190059559036492267526) (lf 7896107275837910876200) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 614467) (lf 1153022669609173012) (lf 614467) (lf 614467)) (lf 1876163) (lf 3342703)) (node (node (lf 1261056277933621256) (lf 105565330604086) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1925323) (lf 8560172045895129923620) (lf 1925323) (lf 1925323)) (lf 1135037413930598572) (lf 900827138461597726)) (node (node (lf 7046897705) (lf 7969669054559328321544) (lf 7046897705) (lf 7046897705)) (node (lf 14832836757) (lf 972885277557702724) (lf 14832836757) (lf 14832836757)) (lf 141304224719069) (lf 13691805772))) (node (node (node (lf 2617368583) (lf 7527055294175667142684) (lf 2617368583) (lf 2617368583)) (node (lf 3825655861) (lf 9002947933666353479692) (lf 3825655861) (lf 3825655861)) (lf 8523620447) (lf 3375425)) (node (node (lf 44531361882121) (lf 100067101294636) (lf 44531361882121) (lf 44531361882121)) (node (lf 15369609413) (lf 7231862349700968775702) (lf 15369609413) (lf 15369609413)) (lf 7315693637) (lf 3473789)) (node (node (lf 14966579351) (lf 139650862661696) (lf 14966579351) (lf 14966579351)) (node (lf 130306155323533) (lf 8781587017975575740452) (lf 130306155323533) (lf 130306155323533)) (lf 16577880275) (lf 963877534184423468)) (node (node (lf 1044936279962452104) (lf 1153022668803866632) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 65426781003847) (lf 1153051260133146692) (lf 65426781003847) (lf 65426781003847)) (lf 141304359002305) (lf 16912449603)))) (node (node (node (node (lf 90119) (lf 900814488306286608) (lf 90119) (lf 90119)) (node (lf 130853629116558) (lf 1153035862943596552) (lf 130853629116558) (lf 130853629116558)) (node (lf 53332287348809) (lf 8707836094666878156880) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 900812293645844612) (lf 92369580261406) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1007679) (lf 9002749776382260445198) (lf 1007679) (lf 1007679)) (lf 1585320401457315920) (lf 3178833)) (node (node (lf 5838921751) (lf 9298023799943902789678) (lf 5838921751) (lf 5838921751)) (node (lf 57729796874309) (lf 9076770944255903072278) (lf 57729796874309) (lf 57729796874309)) (lf 7986798663) (lf 117653516083216)) (node (node (lf 88255274414894044026257412) (lf 1044925280483049499) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130856783577230) (lf 972868784883286054) (lf 130856783577230) (lf 130856783577230)) (lf 140204310192311) (lf 1144013269854871604))) (node (node (node (lf 7158066364012550996100) (lf 12214255632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716797751741530132) (lf 8707529812508821061644) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 761939) (lf 9076861052532334362712) (lf 761939) (lf 761939)) (lf 3440925)) (node (node (lf 81000834017446539126980612) (lf 117658348077086) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309023) (lf 1153056754067488782) (lf 4228309023) (lf 4228309023)) (lf 843877) (lf 3490145)) (node (node (lf 3825393685) (lf 7896107282434980642868) (lf 3825393685) (lf 3825393685)) (node (lf 119311039013001) (lf 7231952429390097743908) (lf 119311039013001) (lf 119311039013001)) (lf 1049465172316979368) (lf 918820090991370268)) (node (node (lf 2751782949) (lf 5534689829625983565832) (lf 2751782949) (lf 2751782949)) (node (lf 1728595) (lf 8560262128882793775160) (lf 1728595) (lf 1728595)) (lf 7047159865) (lf 963880277192015907))) (node (node (node (lf 10000375941) (lf 16912449552) (lf 10000375941) (lf 10000375941)) (node (lf 101717107859607) (lf 1153012773467504652) (lf 101717107859607) (lf 101717107859607)) (lf 1843421) (lf 3309863)) (node (node (lf 9961448981879765196806) (lf 8265105207707556298792) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1728707) (lf 972858889278636052) (lf 1728707) (lf 1728707)) (lf 1990891) (lf 3309943)) (node (node (lf 1279038238836817932) (lf 117659958689846) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 51132727140421) (lf 1153029267752779812) (lf 51132727140421) (lf 51132727140421)) (lf 1957999) (lf 13087522846)) (node (node (lf 128104447402149) (lf 7674584199774221926408) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443482309) (lf 7969930296323065118788) (lf 16443482309) (lf 16443482309)) (lf 14093884496544902529118) (lf 1144026468625399884))) (node (node (node (lf 4765048839) (lf 7896026204447548293148) (lf 4765048839) (lf 4765048839)) (node (lf 4362543157) (lf 9076861010750892507148) (lf 4362543157) (lf 4362543157)) (lf 8523603999) (lf 3522881)) (node (node (lf 1543675923) (lf 9371810775139363586092) (lf 1543675923) (lf 1543675923)) (node (lf 12027664485213765386246) (lf 8560027923010472411158) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 6778560549) (lf 3383707)) (node (node (lf 15100797085) (lf 117661166649416) (lf 15100797085) (lf 15100797085)) (node (lf 8707854109071898132676) (lf 8560262117887677497380) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980549875) (lf 13087637548)) (node (node (lf 7315234829) (lf 8560172030501967134728) (lf 7315234829) (lf 7315234829)) (node (lf 103366625961301253300994070) (lf 1062963868517138502) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304291885248) (lf 1144052856904466556)))) (node (node (node (node (lf 1204357) (lf 819750793317302288) (lf 1204357) (lf 1204357)) (node (lf 4362461201) (lf 1153040260990173192) (lf 4362461201) (lf 4362461201)) (node (lf 5973401673) (lf 1153040265822011472) (lf 5973401673) (lf 5973401673)) (lf 3195149)) (node (node (lf 1138699) (lf 7379508364282998194206) (lf 1138699) (lf 1138699)) (node (lf 1581213) (lf 7674674275065304383502) (lf 1581213) (lf 1581213)) (lf 15101321425) (lf 3408215)) (node (node (lf 118208171532435) (lf 112161863598126) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259970569) (lf 1153052356557783062) (lf 57729259970569) (lf 57729259970569)) (lf 16577798375) (lf 548880)) (node (node (lf 8412526037914533249156) (lf 7674476113383164837896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388905489) (lf 1153040263003439142) (lf 44535388905489) (lf 44535388905489)) (lf 1144050111280234678) (lf 900827140743299136))) (node (node (node (lf 2483101701) (lf 1135012667535654928) (lf 2483101701) (lf 2483101701)) (node (lf 134702591025301) (lf 6789140486433576091660) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 1153056759033544792) (lf 1810643) (lf 1810643)) (lf 3359007)) (node (node (lf 774704907278172292) (lf 139648580960286) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8523341855) (lf 1153003977911222292) (lf 8523341855) (lf 8523341855)) (lf 827427) (lf 3178857)) (node (node (lf 5973155863) (lf 7896125296833490157620) (lf 5973155863) (lf 5973155863)) (node (lf 972891882211803272) (lf 8560118002699601379364) (lf 972891882211803272) (lf 972891882211803272)) (lf 1925227) (lf 10469531676)) (node (node (lf 2751782921) (lf 666607516339306504) (lf 2751782921) (lf 2751782921)) (node (lf 14430134419) (lf 9003056044246666379320) (lf 14430134419) (lf 14430134419)) (lf 1024123) (lf 1135017070347386952))) (node (node (node (lf 13221666949) (lf 86871887822876) (lf 13221666949) (lf 13221666949)) (node (lf 101167352037526) (lf 7969876222341210996748) (lf 101167352037526) (lf 101167352037526)) (lf 1810637) (lf 3309873)) (node (node (lf 783713206178758790) (lf 95669054717996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11953832472922519257092) (lf 9002947938064399990804) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1990819) (lf 3449251)) (node (node (lf 1286285) (lf 109964048269376) (lf 1286285) (lf 1286285)) (node (lf 59928551661581) (lf 1062939679261245476) (lf 59928551661581) (lf 59928551661581)) (lf 17114718443) (lf 1144021518340046878)) (node (node (lf 101716168319113) (lf 1153011673687425032) (lf 101716168319113) (lf 101716168319113)) (node (lf 990910679371776148) (lf 9002947964452679057476) (lf 990910679371776148) (lf 990910679371776148)) (lf 115457101795695841518534718) (lf 1135024762163740739))) (node (node (node (lf 10134610055) (lf 105563585773596) (lf 10134610055) (lf 10134610055)) (node (lf 532537) (lf 1153002877996924942) (lf 532537) (lf 532537)) (lf 15101321375) (lf 3227973)) (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 1646665) (lf 882787995034877974) (lf 1646665) (lf 1646665)) (lf 15638241445) (lf 3539327)) (node (node (lf 15033680028) (lf 139651399532616) (lf 15033680028) (lf 15033680028)) (node (lf 8707854109071898083468) (lf 1153040262869221412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1135041812513980596) (lf 900827139535339566)) (node (node (lf 3154468879) (lf 972852292208869384) (lf 3154468879) (lf 3154468879)) (node (lf 135804653084887) (lf 140751447654470) (lf 135804653084887) (lf 135804653084887)) (lf 3195139) (lf 10469212176)))) (node (node (node (node (lf 1204359) (lf 1135002771930857488) (lf 1204359) (lf 1204359)) (node (lf 1369119578441187344) (lf 1153051256106614792) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 794713) (lf 9003074071839315427408) (lf 794713) (lf 794713)) (lf 3211535)) (node (node (lf 111060205011083) (lf 100066161770526) (lf 111060205011083) (lf 111060205011083)) (node (lf 2072757) (lf 972855590743752718) (lf 2072757) (lf 2072757)) (lf 15101305049) (lf 3359067)) (node (node (lf 118209782210711) (lf 138550143057966) (lf 118209782210711) (lf 118209782210711)) (node (lf 57730333745161) (lf 7231871364596804927524) (lf 57730333745161) (lf 57730333745161)) (lf 16577781927) (lf 138551552344080)) (node (node (lf 88859811120682653817520134) (lf 5460875831733246869512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513254010118275088) (lf 7674728341350577111096) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 7986913369) (lf 12886237248))) (node (node (node (lf 4630618117) (lf 1008916274136809488) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 7969732107153134878732) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 9076870070726705397868) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 7527046286980775231620) (lf 95668786282536) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2105537) (lf 7674584206371291693076) (lf 2105537) (lf 2105537)) (lf 106994141370981130044981282) (lf 3309933)) (node (node (lf 5973155849) (lf 123157382692916) (lf 5973155849) (lf 5973155849)) (node (lf 8560262142083443753096) (lf 1153022670682914852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1941613) (lf 1144021518205829148)) (node (node (lf 3825541157) (lf 8781316786604770230280) (lf 3825541157) (lf 3825541157)) (node (lf 16443400389) (lf 1153052358839484472) (lf 16443400389) (lf 16443400389)) (lf 1711436586065756252) (lf 963882483530252364))) (node (node (node (lf 1543577607) (lf 7379472334386467536924) (lf 1543577607) (lf 1543577607)) (node (lf 135252212498582) (lf 7969930265536739541004) (lf 135252212498582) (lf 135252212498582)) (lf 14832738461) (lf 3424567)) (node (node (lf 1140973577) (lf 8264952087519248678956) (lf 1140973577) (lf 1140973577)) (node (lf 13758963909) (lf 9076861015148939018260) (lf 13758963909) (lf 13758963909)) (lf 7852597349) (lf 3375485)) (node (node (lf 10551960965571011592206) (lf 9371864829330008408128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130305886871749) (lf 140748494782500) (lf 130305886871749) (lf 130305886871749)) (lf 17114718383) (lf 1008913530189774888)) (node (node (lf 828755251310133384) (lf 9002758780282980319240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1098999269854576788) (lf 8707836088069808390212) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 140754603131102) (lf 15033172035))) (node (node (node (lf 1122313) (lf 112160655638556) (lf 1122313) (lf 1122313)) (node (lf 106115288719529) (lf 6789140487533087719438) (lf 106115288719529) (lf 106115288719529)) (lf 2089183) (lf 3211591)) (node (node (lf 12147990677) (lf 138550008840236) (lf 12147990677) (lf 12147990677)) (node (lf 40136939708425) (lf 936831191234428950) (lf 40136939708425) (lf 40136939708425)) (lf 16443547813) (lf 98966985670672)) (node (node (lf 303139) (lf 138552156323916) (lf 303139) (lf 303139)) (node (lf 14966988943) (lf 1153049058962374692) (lf 14966988943) (lf 14966988943)) (lf 8523800631) (lf 864790095440904244)) (node (node (lf 7449468943) (lf 1098953083654291464) (lf 7449468943) (lf 7449468943)) (node (lf 135804653068439) (lf 1108004263508508742) (lf 135804653068439) (lf 135804653068439)) (lf 3326211) (lf 900806791724777488))))) (node (node (node (node (node (lf 90117) (lf 810742494416699408) (lf 90117) (lf 90117)) (node (lf 15973343398) (lf 8707800026287440527368) (lf 15973343398) (lf 15973343398)) (node (lf 1108007568621101206) (lf 140753863868486) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3547567)) (node (node (lf 110512261111941) (lf 139648446742556) (lf 110512261111941) (lf 110512261111941)) (node (lf 105565532881064) (lf 8560027918612425900046) (lf 105565532881064) (lf 105565532881064)) (lf 12986944728738600517712) (lf 3457353)) (node (node (lf 2080563207) (lf 100067235512366) (lf 2080563207) (lf 2080563207)) (node (lf 48933166964745) (lf 8707800033984021921814) (lf 48933166964745) (lf 48933166964745)) (lf 7047274535) (lf 109964249595920)) (node (node (lf 1368227) (lf 138553498501216) (lf 1368227) (lf 1368227)) (node (lf 122059750981774) (lf 1153022670817132582) (lf 122059750981774) (lf 122059750981774)) (lf 140204310421687) (lf 1008913530995081268))) (node (node (node (lf 1597579) (lf 12080021520) (lf 1597579) (lf 1597579)) (node (lf 64325255864357) (lf 6051198665889813790732) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101272265) (lf 9003056061838852423768) (lf 15101272265) (lf 15101272265)) (lf 3522841)) (node (node (lf 24740957888517) (lf 7896125284738862252062) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362592303) (lf 1153049057485979662) (lf 4362592303) (lf 4362592303)) (lf 17248821465) (lf 3408225)) (node (node (lf 963870385950048390) (lf 8265006135112823734324) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128107668906181) (lf 9002758795676143108132) (lf 128107668906181) (lf 128107668906181)) (lf 128108474212521) (lf 864776894858919964)) (node (node (lf 8486322021408760414342) (lf 8781289765007005958152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101206729) (lf 7969930289725995352120) (lf 15101206729) (lf 15101206729)) (lf 7852597337) (lf 1144019866924638272))) (node (node (node (lf 10000343173) (lf 1144026463994478608) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123407855638) (lf 9076536751577721241612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369933) (lf 3162407)) (node (node (lf 9961376916589078724614) (lf 8265042157312772997160) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 680003) (lf 9002893894868871446548) (lf 680003) (lf 680003)) (lf 1876131) (lf 3482023)) (node (node (lf 237595) (lf 9298023804341949300790) (lf 237595) (lf 237595)) (node (lf 1663115) (lf 8781532974780047196196) (lf 1663115) (lf 1663115)) (lf 1067481769849749676) (lf 918841536971112478)) (node (node (lf 7046766601) (lf 1153003977105915912) (lf 7046766601) (lf 7046766601)) (node (lf 16443449541) (lf 1044942872669372484) (lf 16443449541) (lf 16443449541)) (lf 17249050861) (lf 1135019264605519939))) (node (node (node (lf 4764852231) (lf 95667980976156) (lf 4764852231) (lf 4764852231)) (node (lf 4362543159) (lf 1153035863212032012) (lf 4362543159) (lf 4362543159)) (lf 6510338079) (lf 3408193)) (node (node (lf 5435957261) (lf 9297978762848117375020) (lf 5435957261) (lf 5435957261)) (node (lf 13758931077) (lf 738672806958759958) (lf 13758931077) (lf 13758931077)) (lf 7315693605) (lf 3506557)) (node (node (lf 14966579343) (lf 9372081002112122585152) (lf 14966579343) (lf 14966579343)) (node (lf 130306960629957) (lf 9002947946860493013028) (lf 130306960629957) (lf 130306960629957)) (lf 2007157) (lf 1008900885470511148)) (node (node (lf 1417261) (lf 882780298453483528) (lf 1417261) (lf 1417261)) (node (lf 65427317907527) (lf 1153055658179723332) (lf 65427317907527) (lf 65427317907527)) (lf 141304358772929) (lf 16913031292)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362461229) (lf 8560262102494514708488) (lf 4362461229) (lf 4362461229)) (node (lf 6510288983) (lf 8781623070961850581072) (lf 6510288983) (lf 6510288983)) (lf 3293449)) (node (node (lf 900812293645844612) (lf 94568603549726) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11585104751532353863706) (lf 9076536752677232869390) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1585320401323098192) (lf 3211601)) (node (node (lf 47832447049751) (lf 8265042160611307880494) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535120437257) (lf 1153040261929697302) (lf 44535120437257) (lf 44535120437257)) (lf 7986798631) (lf 117660831105040)) (node (node (lf 99517413531813) (lf 1044925281758674980) (lf 99517413531813) (lf 99517413531813)) (node (lf 130856783528078) (lf 140748629000230) (lf 130856783528078) (lf 130856783528078)) (lf 135805189939383) (lf 864791188510081078))) (node (node (node (lf 1089541) (lf 900825483422728208) (lf 1089541) (lf 1089541)) (node (lf 12416622741) (lf 6051207673089068548108) (lf 12416622741) (lf 12416622741)) (node (lf 778315) (lf 1153051261475323992) (lf 778315) (lf 778315)) (lf 3473693)) (node (node (lf 112710479093899) (lf 9371909846634584522782) (lf 112710479093899) (lf 112710479093899)) (node (lf 8523341879) (lf 6789077440436839301140) (lf 8523341879) (lf 8523341879)) (lf 876645) (lf 3514795)) (node (node (lf 5972877333) (lf 8265042163909842763828) (lf 5972877333) (lf 5972877333)) (node (lf 128107132035209) (lf 828752496087728164) (lf 128107132035209) (lf 128107132035209)) (lf 1049465172316979368) (lf 918841536836894748)) (node (node (lf 31338833174565) (lf 6051198663690790535176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1761491) (lf 9002983986652628320312) (lf 1761491) (lf 1761491)) (lf 1693418338862694456) (lf 13422362691))) (node (node (node (lf 11074117765) (lf 17046683664) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669479) (lf 7674674273965792755724) (lf 135802102669479) (lf 135802102669479)) (lf 15101305037) (lf 3326247)) (node (node (lf 10671480971) (lf 117659019165736) (lf 10671480971) (lf 10671480971)) (node (lf 1613893) (lf 140747421040660) (lf 1613893) (lf 1613893)) (lf 1925315) (lf 3375481)) (node (node (lf 1279072873654468628) (lf 123157516910646) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 59928820162629) (lf 936838887815823396) (lf 59928820162629) (lf 59928820162629)) (lf 13503584176538450182190) (lf 1134993975838007326)) (node (node (lf 101716168335497) (lf 7969732104954111623176) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832672917) (lf 8560226106682844512324) (lf 14832672917) (lf 14832672917)) (lf 14093884496544902529086) (lf 1008923970718318659))) (node (node (node (lf 9597689991) (lf 8264961085922410414108) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 1153051256375050252) (lf 4362543157) (lf 4362543157)) (lf 15101321431) (lf 3547567)) (node (node (lf 10134659219) (lf 7527172396562072010796) (lf 10134659219) (lf 10134659219)) (node (lf 12027736542807803314182) (lf 1153011674626949142) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15906709733) (lf 3408255)) (node (node (lf 15101075615) (lf 9298122893429356281928) (lf 15101075615) (lf 15101075615)) (node (lf 8117504253868195217548) (lf 8781623046772594769956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980549861) (lf 1135001675037114412)) (node (node (lf 59926403915789) (lf 9002893888271801679880) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215151126) (lf 1071971067906097222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304291655872) (lf 819740897712504848)))) (node (node (node (node (lf 1335429) (lf 864786790262095888) (lf 1335429) (lf 1335429)) (node (lf 3020234769) (lf 1153049057083326472) (lf 3020234769) (lf 3020234769)) (node (lf 729175) (lf 8707908152260916215888) (lf 729175) (lf 729175)) (lf 3244301)) (node (node (lf 1006739467) (lf 7527082316872943042590) (lf 1006739467) (lf 1006739467)) (node (lf 2072769) (lf 1153022669206519822) (lf 2072769) (lf 2072769)) (lf 17248821471) (lf 3424599)) (node (node (lf 118209782145171) (lf 9298077843139431333934) (lf 118209782145171) (lf 118209782145171)) (node (lf 57730333810761) (lf 1153055655092715542) (lf 57730333810761) (lf 57730333810761)) (lf 15638257831) (lf 1597456)) (node (node (lf 1368103) (lf 7969624018563054534664) (lf 1368103) (lf 1368103)) (node (lf 53331750395921) (lf 1153049059096592422) (lf 53331750395921) (lf 53331750395921)) (lf 1112522164304265398) (lf 918839882200670272))) (node (node (node (lf 4630585349) (lf 1144019866924613648) (lf 4630585349) (lf 4630585349)) (node (lf 12148056213) (lf 7231862344203410636812) (lf 12148056213) (lf 12148056213)) (node (lf 1810635) (lf 9076861061328427384936) (lf 1810635) (lf 1810635)) (lf 3408159)) (node (node (lf 918820095354028164) (lf 7379472340983537303592) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1581121) (lf 6125057704176870785044) (lf 1581121) (lf 1581121)) (lf 843843) (lf 3211625)) (node (node (lf 3825377289) (lf 112162266251316) (lf 3825377289) (lf 3825377289)) (node (lf 1044949476249731208) (lf 8781478931584518651940) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7449976939) (lf 13087506460)) (node (node (lf 7046766631) (lf 7674512142180183867400) (lf 7046766631) (lf 7046766631)) (node (lf 14564352197) (lf 9076843020541638803512) (lf 14564352197) (lf 14564352197)) (lf 1040507) (lf 1144024264971190339))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (node (lf 135252279746726) (lf 8707745985290935238668) (lf 135252279746726) (lf 135252279746726)) (lf 2072797) (lf 3391797)) (node (node (lf 9346855575561) (lf 9297942734051098345516) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681079912863791333380) (lf 1153035863748902932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8929278100447367282850) (lf 3539321)) (node (node (lf 121506572181645) (lf 7896125303430559924288) (lf 121506572181645) (lf 121506572181645)) (node (lf 100344237589254090412032012) (lf 1071946878650204196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943791) (lf 774711505823563816)) (node (node (lf 128105521160357) (lf 747672309632122888) (lf 128105521160357) (lf 128105521160357)) (node (lf 1098999269854691476) (lf 9076734940747651481668) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 141304358953199) (lf 1144031961552699459))) (node (node (node (lf 11208351879) (lf 7527172387765978988572) (lf 11208351879) (lf 11208351879)) (node (lf 466985) (lf 6051207674188580175886) (lf 466985) (lf 466985)) (lf 1827031) (lf 3293509)) (node (node (lf 3557007381) (lf 9371864818334892130348) (lf 3557007381) (lf 3557007381)) (node (lf 44535120453701) (lf 7674728322658879438870) (lf 44535120453701) (lf 44535120453701)) (lf 16443613413) (lf 89620666875920)) (node (node (lf 123158188507292) (lf 9372081006510169096264) (lf 123158188507292) (lf 123158188507292)) (node (lf 16040730827) (lf 8781695104366632828964) (lf 16040730827) (lf 16040730827)) (lf 2023543) (lf 963865983540813870)) (node (node (lf 3154436111) (lf 1044909887320539144) (lf 3154436111) (lf 3154436111)) (node (lf 122610110881943) (lf 1044953867785797702) (lf 122610110881943) (lf 122610110881943)) (lf 3219847) (lf 1134992876326060048)))) (node (node (node (node (lf 1335431) (lf 1144009971319816208) (lf 1335431) (lf 1335431)) (node (lf 1369129474180055056) (lf 9003083039456151584776) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 729161) (lf 9076861048134287851600) (lf 729161) (lf 729161)) (lf 3244303)) (node (node (lf 1155085) (lf 9371765731446508404766) (lf 1155085) (lf 1155085)) (node (lf 1417373) (lf 140747018387470) (lf 1417373) (lf 1417373)) (lf 15101305041) (lf 3391835)) (node (node (lf 118209782145159) (lf 139649654702126) (lf 118209782145159) (lf 118209782145159)) (node (lf 99135164195684672269221896) (lf 747687702794911780) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1908841) (lf 139646432993296)) (node (node (lf 88859811120685952352403462) (lf 6051171642093026263048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513262256791060496) (lf 1153029269094957112) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 7986913337) (lf 12885450816))) (node (node (node (lf 2483200005) (lf 13422362640) (lf 2483200005) (lf 2483200005)) (node (lf 31339772698647) (lf 8560027917512914272268) (lf 31339772698647) (lf 31339772698647)) (node (lf 122060556353738) (lf 1153052362329145452) (lf 122060556353738) (lf 122060556353738)) (lf 3178789)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 17248559289) (lf 8560027921910960783380) (lf 17248559289) (lf 17248559289)) (lf 1892581) (lf 3162479)) (node (node (lf 1261056275651919880) (lf 138550545711156) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1679563) (lf 882795691616272420) (lf 1679563) (lf 1679563)) (lf 68726792233005) (lf 878296495940796446)) (node (node (lf 2751766537) (lf 1153002877594271752) (lf 2751766537) (lf 2751766537)) (node (lf 14161584277) (lf 9076897063737167347768) (lf 14161584277) (lf 14161584277)) (lf 1711436586065690716) (lf 1008918473160097859))) (node (node (node (lf 2617319431) (lf 8264916049926136627228) (lf 2617319431) (lf 2617319431)) (node (lf 1515577) (lf 8560226075896518934540) (lf 1515577) (lf 1515577)) (lf 16980353181) (lf 3359035)) (node (node (lf 44531361898505) (lf 98967589650476) (lf 44531361898505) (lf 44531361898505)) (node (lf 15369576645) (lf 1153055654958497812) (lf 15369576645) (lf 15369576645)) (lf 7047258181) (lf 3391869)) (node (node (lf 10551960982613777399830) (lf 117660629778496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713566560397) (lf 7969930278730879074340) (lf 112713566560397) (lf 112713566560397)) (lf 1144045712696983726) (lf 1134999476013858856)) (node (node (lf 1044936279962468516) (lf 1153012773199069192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1761367) (lf 1153040265016705092) (lf 1761367) (lf 1761367)) (lf 140754603065566) (lf 15033983072))) (node (node (node (lf 2751602697) (lf 9298077833243826683932) (lf 2751602697) (lf 2751602697)) (node (lf 106115288703145) (lf 7231862345302922264590) (lf 106115288703145) (lf 106115288703145)) (lf 1826975) (lf 3227975)) (node (node (lf 12147925125) (lf 139649520484396) (lf 12147925125) (lf 12147925125)) (node (lf 48933703852103) (lf 1044917583901933590) (lf 48933703852103) (lf 48933703852103)) (lf 15369543845) (lf 107214463729680)) (node (node (lf 319523) (lf 139651667968076) (lf 319523) (lf 319523)) (node (lf 16040730767) (lf 9076861023945032040484) (lf 16040730767) (lf 16040730767)) (lf 7986667575) (lf 864790088998453300)) (node (node (lf 25841409253391) (lf 1107960283043250184) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568621101266) (lf 140751984590918) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3350935) (lf 963857187447488528))))) (node (node (node (node (node (lf 286725) (lf 819749693805658128) (lf 286725) (lf 286725)) (node (lf 15973343374) (lf 9002947931467330224136) (lf 15973343374) (lf 15973343374)) (node (lf 1108007568553951382) (lf 140753998102598) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3383707)) (node (node (lf 92368171745412) (lf 6641584558137745408030) (lf 92368171745412) (lf 92368171745412)) (node (lf 516147) (lf 8707601871202370748430) (lf 516147) (lf 516147)) (lf 1585320401457348696) (lf 3490121)) (node (node (lf 3691241495) (lf 7379562416274619760686) (lf 3691241495) (lf 3691241495)) (node (lf 57729259986953) (lf 9076734915458884042774) (lf 57729259986953) (lf 57729259986953)) (lf 7449927751) (lf 112155286855696)) (node (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130855844003982) (lf 7674728331454972461094) (lf 130855844003982) (lf 130855844003982)) (lf 140204310323415) (lf 12080930868))) (node (node (node (lf 1335443) (lf 1135006070465789968) (lf 1335443) (lf 1335443)) (node (lf 64325255864341) (lf 6789068428839538032652) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687688) (lf 9076843038133824847960) (lf 123159866687688) (lf 123159866687688)) (lf 3375389)) (node (node (lf 42334217805837) (lf 112160789856286) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362592287) (lf 9076861011850404134926) (lf 4362592287) (lf 4362592287)) (lf 17248821457) (lf 3440993)) (node (node (lf 963870386419851398) (lf 105565196386356) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 119310502109321) (lf 9076545771971115532324) (lf 119310502109321) (lf 119310502109321)) (lf 128108541542600) (lf 900805692213452828)) (node (node (lf 8486322024707295297670) (lf 9002650693891923230728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085556937) (lf 8707800052675719594040) (lf 123709085556937) (lf 123709085556937)) (lf 7852597305) (lf 918844280247222339))) (node (node (node (lf 11074084997) (lf 14362001424) (lf 11074084997) (lf 11074084997)) (node (lf 93696104703966975552176150) (lf 1153011673955860492) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6241755165) (lf 3211559)) (node (node (lf 9961448974183116652550) (lf 109962437656616) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1614019) (lf 1153029266679037972) (lf 1614019) (lf 1614019)) (lf 1990887) (lf 3252619)) (node (node (lf 253979) (lf 109963377180726) (lf 253979) (lf 253979)) (node (lf 1679437) (lf 9002893903664964468772) (lf 1679437) (lf 1679437)) (lf 1135037413930401964) (lf 963857187447791646)) (node (node (lf 101716168335525) (lf 6125057697579801018376) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564237461) (lf 1098986069003124804) (lf 14564237461) (lf 14564237461)) (lf 1153060609204256988) (lf 1135019269370642508))) (node (node (node (lf 2617434119) (lf 7527082315773431414812) (lf 2617434119) (lf 2617434119)) (node (lf 4362543159) (lf 8707836057283482812428) (lf 4362543159) (lf 4362543159)) (lf 8523604055) (lf 3440961)) (node (node (lf 5435957257) (lf 7379562415175108132908) (lf 5435957257) (lf 5435957257)) (node (lf 8412634141899923931268) (lf 7674584207470803320854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564549) (lf 3539325)) (node (node (lf 122056462221454) (lf 112163608428616) (lf 122056462221454) (lf 122056462221454)) (node (lf 121509793800333) (lf 9076734923155465437220) (lf 121509793800333) (lf 121509793800333)) (lf 8389566579) (lf 1008913530458210348)) (node (node (lf 3020201997) (lf 7674728314962298044424) (lf 3020201997) (lf 3020201997)) (node (lf 65426780905495) (lf 972891874627551302) (lf 65426780905495) (lf 65426780905495)) (lf 141304224555201) (lf 17046683715)))) (node (node (node (node (lf 1106053) (lf 11543085072) (lf 1106053) (lf 1106053)) (node (lf 3154485265) (lf 8707836055084459556872) (lf 3154485265) (lf 3154485265)) (node (lf 6510288983) (lf 9002983999846767853648) (lf 6510288983) (lf 6510288983)) (lf 3326217)) (node (node (lf 109962438189190) (lf 95668115193886) (lf 109962438189190) (lf 109962438189190)) (node (lf 1581237) (lf 1153011674090078222) (lf 1581237) (lf 1581237)) (lf 141302345490649) (lf 3244369)) (node (node (lf 84023517546408279781031942) (lf 109962840309806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57730333745221) (lf 1153049058022850582) (lf 57730333745221) (lf 57730333745221)) (lf 6912794663) (lf 123158389325840)) (node (node (lf 6641602578041397330052) (lf 5460866824533992112136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 8707800042780114944038) (lf 1712209) (lf 1712209)) (lf 1144050111280365782) (lf 12215148598))) (node (node (node (lf 872488965) (lf 918839882200645648) (lf 872488965) (lf 872488965)) (node (lf 101716973625493) (lf 9076473701182937939980) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 9076897081329353392216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490077)) (node (node (lf 112710479093893) (lf 123155906297886) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243487) (lf 7674521155976508391444) (lf 4228243487) (lf 4228243487)) (lf 942181) (lf 3539297)) (node (node (lf 3825393673) (lf 109963242962996) (lf 3825393673) (lf 3825393673)) (node (lf 128107668906121) (lf 7674674287159932289060) (lf 128107668906121) (lf 128107668906121)) (lf 128108541313192) (lf 963856087936163868)) (node (node (lf 22542605918217) (lf 6124985639985762959368) (lf 22542605918217) (lf 22542605918217)) (node (lf 1990867) (lf 9076770962947600744504) (lf 1990867) (lf 1990867)) (lf 1693418338057388088) (lf 13423370312))) (node (node (node (lf 13221601413) (lf 1144052852273938448) (lf 13221601413) (lf 13221601413)) (node (lf 135802102669463) (lf 7969822179145682452492) (lf 135802102669463) (lf 135802102669463)) (lf 16980386013) (lf 3178801)) (node (node (lf 10671480967) (lf 123156577386536) (lf 10671480967) (lf 10671480967)) (node (lf 42336097181701) (lf 7969930269934786052116) (lf 42336097181701) (lf 42336097181701)) (lf 1925283) (lf 3408249)) (node (node (lf 1279072873654468620) (lf 138550679928886) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 44535388872717) (lf 972867685371658276) (lf 44535388872717) (lf 44535388872717)) (lf 1648378493627318318) (lf 1135014319085289502)) (node (node (lf 128105521160359) (lf 8781388844198808289288) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443285653) (lf 8707800059272789360708) (lf 16443285653) (lf 16443285653)) (lf 14093884496544902398014) (lf 14362001475))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (node (lf 3825639465) (lf 1153052355886694412) (lf 3825639465) (lf 3825639465)) (lf 1843423) (lf 3178821)) (node (node (lf 14161191059) (lf 8265042159511796252716) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821732469624815622) (lf 7969822184643240591382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443580645) (lf 3441023)) (node (node (lf 15101075613) (lf 123158724870216) (lf 15101075613) (lf 15101075613)) (node (lf 8707854109071898132620) (lf 9002983975657512042532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549813) (lf 1144021519279570988)) (node (node (lf 129753983254668) (lf 1153029265873731592) (lf 129753983254668) (lf 129753983254668)) (node (lf 103367511432038389123694614) (lf 1098992666072973382) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304157438144) (lf 864776894657298448)))) (node (node (node (node (lf 1597573) (lf 918829986595848208) (lf 1597573) (lf 1597573)) (node (lf 4362444817) (lf 9003074032256896827400) (lf 4362444817) (lf 4362444817)) (node (lf 6510288969) (lf 1153049061915164752) (lf 6510288969) (lf 6510288969)) (lf 3293453)) (node (node (lf 9597722763) (lf 98966650126366) (lf 9597722763) (lf 9597722763)) (node (lf 1482925) (lf 7674728318260832927758) (lf 1482925) (lf 1482925)) (lf 123709890961617) (lf 3490135)) (node (node (lf 100615985488007) (lf 117659421818926) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933703852041) (lf 1153056754604359702) (lf 48933703852041) (lf 48933703852041)) (lf 16577847527) (lf 138549404860432)) (node (node (lf 88858040197222780681601030) (lf 8707493781512778776584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750363153) (lf 9076861025044543668262) (lf 53331750363153) (lf 53331750363153)) (lf 1144050110474928310) (lf 963875879145463872))) (node (node (node (lf 1409392645) (lf 918844280247222288) (lf 1409392645) (lf 1409392645)) (node (lf 134702322458773) (lf 738667309400621068) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 9076897090125446414440) (lf 1827027) (lf 1827027)) (lf 3440927)) (node (node (lf 918828891447050372) (lf 7527046293573482151976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 175926223028280) (lf 7231862348601457147924) (lf 175926223028280) (lf 175926223028280)) (lf 843811) (lf 3260777)) (node (node (lf 5972860937) (lf 9298077846437966217268) (lf 5972860937) (lf 5972860937)) (node (lf 1044953874296242312) (lf 9002839860469435924516) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040960235) (lf 1134992876326379548)) (node (node (lf 31338833174537) (lf 7969660047360073564168) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443449555) (lf 9076861034940148318264) (lf 16443449555) (lf 16443449555)) (lf 2072701) (lf 1144024269602144328))) (node (node (node (lf 1105927) (lf 6641602571436743295004) (lf 1105927) (lf 1105927)) (node (lf 135252279746710) (lf 936825693676290060) (lf 135252279746710) (lf 135252279746710)) (lf 1810589) (lf 3424565)) (node (node (lf 1140973581) (lf 9371729710346070769708) (lf 1140973581) (lf 1140973581)) (node (lf 11953940559313576148996) (lf 1153040261795479572) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1876069) (lf 3187075)) (node (node (lf 1302559) (lf 112163071557696) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947084) (lf 1098968476817080356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114718439) (lf 810740302842593320)) (node (node (lf 128104447385737) (lf 7674593206973476683784) (lf 128104447385737) (lf 128104447385737)) (node (lf 1098997070428668052) (lf 1153035866970128452) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 141304358953183) (lf 1144031966183538774))) (node (node (node (lf 11208417415) (lf 109961632350236) (lf 11208417415) (lf 11208417415)) (node (lf 106115288719541) (lf 9076473702282449567758) (lf 106115288719541) (lf 106115288719541)) (lf 17114587351) (lf 3342661)) (node (node (lf 10537312403) (lf 117659287601196) (lf 10537312403) (lf 10537312403)) (node (lf 48933166964805) (lf 8560172038198548529174) (lf 48933166964805) (lf 48933166964805)) (lf 15906676933) (lf 85766403489808)) (node (node (lf 15033958558) (lf 117661435084876) (lf 15033958558) (lf 15033958558)) (node (lf 14027415695) (lf 9003056033251550101540) (lf 14027415695) (lf 14027415695)) (lf 8523800679) (lf 11677491246)) (node (node (lf 7449468967) (lf 1062924286098456584) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415255) (lf 1062968266563715142) (lf 135804250415255) (lf 135804250415255)) (lf 3227907) (lf 1144000075715018768)))) (node (node (node (node (lf 1597575) (lf 819754091852234768) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 1153056753664835592) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 1153051260938453072) (lf 15101272279) (lf 15101272279)) (lf 3277079)) (node (node (lf 24740957921293) (lf 105563719991326) (lf 24740957921293) (lf 24740957921293)) (node (lf 2072749) (lf 7969930266636251168782) (lf 2072749) (lf 2072749)) (lf 17248821469) (lf 3539291)) (node (node (lf 819742003734659206) (lf 100067638165556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 119311039013061) (lf 7674593222366639472676) (lf 119311039013061) (lf 119311039013061)) (lf 7047028777) (lf 756694358065217564)) (node (node (lf 100617059377319) (lf 6789041405042750504968) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513262256791027728) (lf 936849882932101176) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 7986815065) (lf 13087801408))) (node (node (node (lf 4630683653) (lf 1135017065582231568) (lf 4630683653) (lf 4630683653)) (node (lf 65424767508519) (lf 8707601870102859120652) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321741) (lf 9076897092324469669996) (lf 6510321741) (lf 6510321741)) (lf 3195173)) (node (node (lf 1171471) (lf 100066832859176) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 1153012774004375572) (lf 565315) (lf 565315)) (lf 1925349) (lf 3244399)) (node (node (lf 1261056277933637652) (lf 139650057355316) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 15772262603) (lf 7674728330355460833316) (lf 15772262603) (lf 15772262603)) (lf 13429720636300764741676) (lf 878307491057238046)) (node (node (lf 7046766629) (lf 6789077433839769534472) (lf 7046766629) (lf 7046766629)) (node (lf 14832836805) (lf 1153055657374416952) (lf 14832836805) (lf 14832836805)) (lf 14020088513050675347548) (lf 1008918479804039244))) (node (node (node (lf 4764803079) (lf 94568469331996) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558581) (lf 8707800028486463782924) (lf 35737953558581) (lf 35737953558581)) (lf 1826911) (lf 3391803)) (node (node (lf 5435957263) (lf 9297969755648862617644) (lf 5435957263) (lf 5435957263)) (node (lf 13490495621) (lf 6125057705276382412822) (lf 13490495621) (lf 13490495621)) (lf 7047258149) (lf 3416479)) (node (node (lf 10551960982613777399822) (lf 123158187999296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306155323589) (lf 8560226089090658467876) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691) (lf 810742501865848876)) (node (node (lf 1044928033423917192) (lf 7674674271766769500168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 65426915254343) (lf 1153049061109858372) (lf 65426915254343) (lf 65426915254343)) (lf 140204243271902) (lf 1135030259721961539))) (node (node (node (lf 4899086345) (lf 117658213859356) (lf 4899086345) (lf 4899086345)) (node (lf 105565532897460) (lf 738668408912248846) (lf 105565532897460) (lf 105565532897460)) (lf 17114587295) (lf 3260743)) (node (node (lf 810733704834072708) (lf 7084360467899201519662) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57729796874311) (lf 140747555258390) (lf 57729796874311) (lf 57729796874311)) (lf 1892455) (lf 100060054863888)) (node (node (lf 352291) (lf 123159664394326) (lf 352291) (lf 352291)) (node (lf 16040681615) (lf 1153051257985663012) (lf 16040681615) (lf 16040681615)) (lf 69826975031351) (lf 918841538447507508)) (node (node (lf 61026049777679) (lf 140746615734280) (lf 61026049777679) (lf 61026049777679)) (node (lf 999917878962176150) (lf 140753058463814) (lf 999917878962176150) (lf 999917878962176150)) (lf 3416479) (lf 10603446288))))) (node (node (node (node (node (lf 548869) (lf 864785690750451728) (lf 548869) (lf 548869)) (node (lf 130853629116558) (lf 9076734907762302648328) (lf 130853629116558) (lf 130853629116558)) (node (lf 1777753) (lf 8560262142076933308496) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 109960357789828) (lf 7895963155152276619294) (lf 109960357789828) (lf 109960357789828)) (node (lf 516123) (lf 8781388847497343172622) (lf 516123) (lf 516123)) (lf 1585320401457348688) (lf 3457357)) (node (node (lf 5838725143) (lf 105564793733166) (lf 5838725143) (lf 5838725143)) (node (lf 48933703852101) (lf 1153035863883120662) (lf 48933703852101) (lf 48933703852101)) (lf 7449927719) (lf 112163272884240)) (node (node (lf 88255274414891845003001860) (lf 139654889193596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071978771065159822) (lf 1153029267886997542) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 140204310323383) (lf 12080144436))) (node (node (node (lf 1597587) (lf 900819985864507408) (lf 1597587) (lf 1597587)) (node (lf 64324987297813) (lf 7674512144379207122956) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 1153049062452035672) (lf 778333) (lf 778333)) (lf 3391773)) (node (node (lf 81000833945388945089052676) (lf 9298077834343338311710) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8523358271) (lf 1153051256509267982) (lf 8523358271) (lf 8523358271)) (lf 9445746397716005191888) (lf 3473761)) (node (node (lf 1543675913) (lf 7527172400960118521908) (lf 1543675913) (lf 1543675913)) (node (lf 128106595131529) (lf 1153012775078117412) (lf 128106595131529) (lf 128106595131529)) (lf 128108541542568) (lf 900827138327379996)) (node (node (lf 1384489) (lf 1152999579059339272) (lf 1384489) (lf 1384489)) (node (lf 123159329734856) (lf 1153035866164822072) (lf 123159329734856) (lf 123159329734856)) (lf 7852466233) (lf 918844288233209928))) (node (node (node (lf 13221568645) (lf 15033171984) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407757334) (lf 7674593209172499939340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8389369885) (lf 3227943)) (node (node (lf 9961448981879765196810) (lf 112161460944936) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1663171) (lf 936830091722801172) (lf 1663171) (lf 1663171)) (lf 1892547) (lf 3277175)) (node (node (lf 1286173) (lf 112162400469046) (lf 1286173) (lf 1286173)) (node (lf 44535388921925) (lf 9076680879959936892964) (lf 44535388921925) (lf 44535388921925)) (lf 1135037413527748780) (lf 10603749406)) (node (node (lf 92919941079177) (lf 738665110377365512) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443449493) (lf 140750642266180) (lf 16443449493) (lf 16443449493)) (lf 2089087) (lf 1144026463994478659))) (node (node (node (lf 4764917767) (lf 98966515908636) (lf 4764917767) (lf 4764917767)) (node (lf 466999) (lf 1153040261258608652) (lf 466999) (lf 466999)) (lf 6376054815) (lf 3506497)) (node (node (lf 1204243) (lf 105564659515436) (lf 1204243) (lf 1204243)) (node (lf 56630687899719) (lf 7969732112650693017622) (lf 56630687899719) (lf 56630687899719)) (lf 7852564517) (lf 3359103)) (node (node (lf 12953313437) (lf 9298077857433082495048) (lf 12953313437) (lf 12953313437)) (node (lf 130305886822541) (lf 1153035864822644772) (lf 130305886822541) (lf 130305886822541)) (lf 8389566517) (lf 11544059948)) (node (node (lf 7315234853) (lf 7969876220142187741192) (lf 7315234853) (lf 7315234853)) (node (lf 103367511432038939215151174) (lf 1044949469739221062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304291885280) (lf 17047249022)))) (node (node (node (node (lf 1138821) (lf 1144008871808172048) (lf 1138821) (lf 1138821)) (node (lf 3154452497) (lf 8781623031379431981064) (lf 3154452497) (lf 3154452497)) (node (lf 5973401673) (lf 9076770976141740277840) (lf 5973401673) (lf 5973401673)) (lf 3178765)) (node (node (lf 109962438189188) (lf 6715425577628246376478) (lf 109962438189188) (lf 109962438189188)) (node (lf 1581229) (lf 1153012773601722382) (lf 1581229) (lf 1581229)) (lf 15101321433) (lf 3359063)) (node (node (lf 100615985488019) (lf 7896125293534955274286) (lf 100615985488019) (lf 100615985488019)) (node (lf 48933166948361) (lf 9076861016248450646038) (lf 48933166948361) (lf 48933166948361)) (lf 16040927463) (lf 1335312)) (node (node (lf 8412490009117514285188) (lf 6789032397843495747592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 53331750395977) (lf 1153035864956862502) (lf 53331750395977) (lf 53331750395977)) (lf 1144050111280365750) (lf 900825483422752832))) (node (node (node (lf 1409359877) (lf 12885426192) (lf 1409359877) (lf 1409359877)) (node (lf 134702591025317) (lf 6125057699778824273932) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1153055659521900632) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 112711552966797) (lf 138549069316126) (lf 112711552966797) (lf 112711552966797)) (node (lf 8523341871) (lf 7969669061156398088212) (lf 8523341871) (lf 8523341871)) (lf 827459) (lf 3309923)) (node (node (lf 5972877321) (lf 9298059832039456702516) (lf 5972877321) (lf 5972877321)) (node (lf 1044953874766045380) (lf 7969822192339821985828) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 128108407095464) (lf 10940022812)) (node (node (lf 3825541159) (lf 6789068426640514777096) (lf 3825541159) (lf 3825541159)) (node (lf 1728659) (lf 1153040264211398712) (lf 1728659) (lf 1728659)) (lf 1693417238545760312) (lf 1135017065582231619))) (node (node (node (lf 11074183301) (lf 7526983236581629083676) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 8707691942095406694412) (lf 135801968320663) (lf 135801968320663)) (lf 15101304989) (lf 3244337)) (node (node (lf 11745353871) (lf 138549740404776) (lf 11745353871) (lf 11745353871)) (node (lf 11953940561512800755778) (lf 8707800032884510294036) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1990851) (lf 3424633)) (node (node (lf 10537312397) (lf 139650191573046) (lf 10537312397) (lf 10537312397)) (node (lf 59928820162573) (lf 1044925280483328036) (lf 59928820162573) (lf 59928820162573)) (lf 1648386740300070958) (lf 1144001175226966046)) (node (node (lf 128104447402121) (lf 9002749773083725561864) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098999269854691524) (lf 8781587035567761784900) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 14093884496544365527102) (lf 14362894422))) (node (node (node (lf 11208302727) (lf 7527136358968959959068) (lf 11208302727) (lf 11208302727)) (node (lf 466997) (lf 6051198666989325418510) (lf 466997) (lf 466997)) (lf 17114603743) (lf 3195205)) (node (node (lf 115458788458643) (lf 109962706092076) (lf 115458788458643) (lf 115458788458643)) (node (lf 12027736550504384708614) (lf 1153022669743390742) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638241477) (lf 3506559)) (node (node (lf 12886196380) (lf 138551887888456) (lf 12886196380) (lf 12886196380)) (node (lf 8707854107422429315212) (lf 9076770951952484466724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443547829) (lf 864786790463569966)) (node (node (lf 1433647) (lf 936823494653034504) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 1107999865461932102) (lf 119311441748119) (lf 119311441748119)) (lf 3162371) (lf 900805692213133328)))) (node (node (node (node (lf 1138823) (lf 11677319184) (lf 1138823) (lf 1138823)) (node (lf 4362412049) (lf 9076861008551869251592) (lf 4362412049) (lf 4362412049)) (node (lf 6510288969) (lf 8781713142954398154832) (lf 6510288969) (lf 6510288969)) (lf 3162383)) (node (node (lf 13624254603) (lf 7896026205547059920926) (lf 13624254603) (lf 13624254603)) (node (lf 1482909) (lf 1153029266276384782) (lf 1482909) (lf 1482909)) (lf 141302345474265) (lf 3539287)) (node (node (lf 118208171532423) (lf 123156980039726) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729796874249) (lf 6789149506826970382372) (lf 57729796874249) (lf 57729796874249)) (lf 16040911015) (lf 138546787147792)) (node (node (lf 88859811084653856798556166) (lf 1152998479547695112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396644407632368042000) (lf 1153051258119880742) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986913385) (lf 1008911876090257472))) (node (node (node (lf 2483134469) (lf 963880277192015888) (lf 2483134469) (lf 2483134469)) (node (lf 1098979476296204436) (lf 7674584201973245181964) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827019) (lf 1153055660595642472) (lf 1827019) (lf 1827019)) (lf 3490079)) (node (node (lf 918828892453707914) (lf 94569274638376) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1581241) (lf 738671707447132180) (lf 1581241) (lf 1581241)) (lf 942147) (lf 3309929)) (node (node (lf 5973155861) (lf 117659824472116) (lf 5973155861) (lf 5973155861)) (node (lf 1044953874766045320) (lf 9076626836764408348708) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 16040943819) (lf 1144000075715338268)) (node (node (lf 57727112241161) (lf 8707529810309797806088) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564352149) (lf 1153051259327840312) (lf 14564352149) (lf 14564352149)) (lf 1711436586065756268) (lf 963882476215304259))) (node (node (node (lf 1006706695) (lf 6715389547731715719196) (lf 1006706695) (lf 1006706695)) (node (lf 1107986675685179542) (lf 140746884169740) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16980353229) (lf 3359031)) (node (node (lf 44531361898509) (lf 7896017206044386557996) (lf 44531361898509) (lf 44531361898509)) (node (lf 11953940561512599404548) (lf 1153049057888632852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7315726437) (lf 3219847)) (node (node (lf 10551816850382935736334) (lf 9298077853035035983936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 114912724082829) (lf 1107975676206039076) (lf 114912724082829) (lf 114912724082829)) (lf 16040911023) (lf 918841537642201128)) (node (node (lf 128105521160329) (lf 7969741112153366380552) (lf 128105521160329) (lf 128105521160329)) (node (lf 1098999269451923604) (lf 8560262135479863541828) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1153061708850118878) (lf 15033720928))) (node (node (node (lf 747680011046158471) (lf 7896125283639350624284) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 101717107974313) (lf 6125057700878335901710) (lf 101717107974313) (lf 101717107974313)) (lf 14967038111) (lf 3162439)) (node (node (lf 10537312389) (lf 123156845821996) (lf 10537312389) (lf 10537312389)) (node (lf 57729259987013) (lf 1153029266813255702) (lf 57729259987013) (lf 57729259987013)) (lf 16443547845) (lf 86865915133968)) (node (node (lf 15033958556) (lf 123158993305676) (lf 15033958556) (lf 15033958556)) (node (lf 16040845521) (lf 9076843009546522525732) (lf 16040845521) (lf 16040845521)) (lf 8523800663) (lf 1135002771931029550)) (node (node (lf 4228243471) (lf 1071931485487415304) (lf 4228243471) (lf 4228243471)) (node (lf 135804116164759) (lf 1071975465952673862) (lf 135804116164759) (lf 135804116164759)) (lf 3293443) (lf 810734797835190288)))) (node (node (node (node (lf 1204363) (lf 864790088797028368) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 6051171644292049518604) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1153055658985029712) (lf 14564384969) (lf 14564384969)) (lf 3375385)) (node (node (lf 42333143965709) (lf 109961766567966) (lf 42333143965709) (lf 42333143965709)) (node (lf 2072733) (lf 1153035863346249742) (lf 2072733) (lf 2072733)) (lf 141302345441489) (lf 3318163)) (node (node (lf 963857191810515078) (lf 7379562419573154644020) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 128107132035269) (lf 7969741127546529169444) (lf 128107132035269) (lf 128107132035269)) (lf 13282128667113555558440) (lf 774708756574732316)) (node (node (lf 6715398561535624495238) (lf 639585918575034376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027432137) (lf 972878680487936056) (lf 14027432137) (lf 14027432137)) (lf 7986815033) (lf 1135012670153392192))) (node (node (node (lf 4630814725) (lf 963882476215304208) (lf 4630814725) (lf 4630814725)) (node (lf 65424633159703) (lf 8781388846397831544844) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389402717) (lf 1153055660864077932) (lf 8389402717) (lf 8389402717)) (lf 3309861)) (node (node (lf 25840603766799) (lf 105564391079976) (lf 25840603766799) (lf 25840603766799)) (node (lf 581699) (lf 7969822183543728963604) (lf 581699) (lf 581699)) (lf 1990885) (lf 3285391)) (node (node (lf 1261056277933637640) (lf 7527136373262611120182) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 13758980235) (lf 7969876235535350530084) (lf 13758980235) (lf 13758980235)) (lf 139104127393965) (lf 900806791725080606)) (node (node (lf 3825541129) (lf 7674521149379438624776) (lf 3825541129) (lf 3825541129)) (node (lf 16443482329) (lf 936856480001867844) (lf 16443482329) (lf 16443482329)) (lf 141304224719085) (lf 13690830915))) (node (node (node (lf 1543626759) (lf 9371720694350722990108) (lf 1543626759) (lf 1543626759)) (node (lf 3825655861) (lf 8781587004781436207116) (lf 3825655861) (lf 3825655861)) (lf 6510338135) (lf 3350935)) (node (node (lf 1140957193) (lf 7084369473998944649260) (lf 1140957193) (lf 1140957193)) (node (lf 125907571875973) (lf 6789140491931134230550) (lf 125907571875973) (lf 125907571875973)) (lf 7852630117) (lf 3441021)) (node (node (lf 10671546511) (lf 138551351017536) (lf 10671546511) (lf 10671546511)) (node (lf 114912724033677) (lf 8707800041680603316260) (lf 114912724033677) (lf 114912724033677)) (lf 16443662547) (lf 918841537910636588)) (node (node (lf 1044936279962468488) (lf 7969822176946659196936) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48934106488855) (lf 9076861041537218084932) (lf 48934106488855) (lf 48934106488855)) (lf 141304359002337) (lf 16912769148))) (node (node (node (lf 4899282953) (lf 123155772080156) (lf 4899282953) (lf 4899282953)) (node (lf 101717040857256) (lf 7674584203072756809742) (lf 101717040857256) (lf 101717040857256)) (lf 1843297) (lf 3293511)) (node (node (lf 1237015) (lf 7527082325669036064814) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 7969930271034297679894) (lf 44535120453641) (lf 44535120453641)) (lf 7449944167) (lf 105557613084688)) (node (node (lf 417827) (lf 138552827412566) (lf 417827) (lf 417827)) (node (lf 16040845455) (lf 9076870031144286797860) (lf 16040845455) (lf 16040845455)) (lf 113039213249465437307715638) (lf 963869282075697204)) (node (node (lf 131403384938639) (lf 7969930263337716285448) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571222) (lf 1108015258624950342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251) (lf 963862685005709328))))))
set_option maxRecDepth 524288 in
private def p23383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x48a667cb5d0a260ba42758ccf1aba2cb2667cd3316ba144c1748b4b00ba0afc2758d6b0102182436b866f199d35e62868c2c9abb07342934ccf999e35726b1c593049e2b92092c125167935666ac8b2c85d32d7c5ae8b4b1ac60ba45ae4d7782f614340cc4d758a26329a6b9cce316c10ba66b582e916ca14246164d6d878a357616a8b3c85d3357458e805d1ad60204306865f0d821a046b68ae505d2092c6b8c12d165935be6b58c2c85d3144c0c182bf034a07bc5b38d6f0a0a2d842e9859107b60ba26b7c2bf05da0f6c2c885c70ba62d84299854a9adb144c0c1824f07ea06942c881ef0b8e2d9c2e98b610a6614142a54d5d80ba35ac6ae80809ad700cc0178ab91ad30f1459e4d67805e30b26b2c15f14fd358e5ad8139165a358c58e85131ab1358e5ad8b4b02c2355c09c8b2d049a14340bd805d057e04d42098ab905da323c33f815f0d3e29fc3248d6183e6065a6afc2bf02f614340cc82ed077708e41ed859282c32d2c286817b16b601745b28d510cfe19dc34f86d50c92181c0cc8081047208fc09a803315ca2ae459e80eb191e048c0b083bb07f535763068d5b8cbe1a045dd4d59994e355e0978ae49aab2d6c6a9c1391659354615f850907ba0bb26a7c4a3084935365b2859707862d8a6a5c3c5157135261fa84c989921092320c64116c5351e09a8ab89a8b04241764d4398fe19e2696c6d71a5935060968ae49a7f16442c98515196d34f634f86489a4f33b433644c989462d9a1f7c17b0332349c0cb823916ca07bc28a85d319ce13242ad400787e60fbc21d400585d6332c358400180ea2c745a5850d00e229fc0018001000a001c0f98d15032e0554325865f0d020bb41ed83dd024234861268b6487f300bc55c8033167a3494015814f07760f2c16c80b3012e10ec1fc8d209a7707d40cb4d39857a139416a4d378c1a34d632f868105d534ce09c8b5a99c7174c5b34403857e0ba20b9c0d914fe338c0ff8cf706b60e04147846d02e510062008435080534c61d583fe9a5f157427b84d285a7016401982d301020d1409380d901be2ae453f8d29146d34b633782d49a570124694c14f19c5349e11f8d0a9a4b00c40168a369a4714241f282ec9a4305846784d1f8d3e182a68ec06d0115165602085949a3713b42954d1980be024c0054d0b82f6342a68bc1230022021a68ac17b03e6065c0608d138c8e3446362861a9a1f0044006811c9a1b003408f4d0b8a0601940cc4d0983ae341e196808e9a0b05142d9846105621734623815a9a0711cc1fd4d01863e049627785248243049400c81208a8f0cec1c1454581d603f225ec547097a151267fc3a508960dc267ec677177533ee127824d03b533e61dd843a99ef02540584cf58aba15c2679c55d09ee15c2678c0eb023d33be27a8c7499db1b5433b82ea830b05e401b81eb030933ae04a80d08b2b025405a45918b2213142ca4ce984861bb432cc6d10cb1339e28a85d30b1d33962c7858d049e0ff2671c095016533862e9855a985b017466a423d847a06625ddc50d05d70afc1754bad977616942d18bac97772eec2d48c2c99bf016c03489f89753166c2cc8ba899bb11b41c14cdb8396145c03781a08c9f1b143274cd98a3e065c33486b08c9b1b543264cd799961a2266ac2bf05d6020433b86d50c0d334e2ac80d10705334615f817b0c8619dc0cc857b05d9333e19185248db7143c29345fd8db617f435184848d9f1b7c2d585ff8bfe1b3a666c2bd05a5332e36a8676999305e40c245b78b6216da663c06d010d331615e84db06120b4a05dc47d0bb502de05b800f0175330e22882d906d5330623a85890bb132fe0a282a9020a056a65ec56b0ad2134a2e4c5b30aee172265dc53b0b7532e635486ab0ccd32de23785e30bb532d61f58cb38d2618d2658c181008a13e411781d10321023e047800d011932be036808c8be7002c2f985f086af025c1ab80b4995b121c2e78cab8dce1a82654c6a50c431b443104ca7830609240e681a2879313740c243b987720f2421d4ca589da149a651c15f01a2007c08f4ca181d6048a64fc3ab08753276228843a99371ac435dc6d50d75326627d805305c919ce34f8672992f057c08e801f01a118f636b863c8c8315742c945fb8bf6190264ac09f01422172646c44b06760e841b54631991a18c2649c5490409181631886050d42121a648c5190345323e075811c991315646444c8d8dd21a82645c0f701ea00a2644c0cf0409321e22883d0990b11e42ac85da990705a44524c818ce2184e362861298ff1b5c337468f8dd21a3a63ec6270d4531ee62686a28d2b1aac34a46938bfe1a4a63cc6730d3e18fa63bc66f0dae1aca63ac5350a8131ce32a86d10dbd14be28885248a5b14b425d852e98e318043714c6f8a2a163a636c6e70db131ae19f843a98ab16c462a4c698b62111c633c5670b71315e1508c5698cb316c15a4c638cc6189e36e86268ca71b743294c61858e0b2421d4c5f81e2158c1e94c5d8286111c0a54c5b989a198a62cc6050d1e0faa62bc21d0485315622385b898a718ec334c6d50c85180e301866898a303ac0144c4f87560f4a626c6dd0db5312e3308c498dd218c2623c6ef0c6f1aac31b46e78dd21b9a316c6e70dd21982300c6010c5931160a184410295122e0a28463054a056a244c48b084e1222621c3410701) (q (ReplayFast.packedGroup 6 0x7345a580551ad6049c55c822b057e092c5b286c91a4508ae115827e8d931b2433c4173969605cc64744ad834e023a0b9cb2d00da2b94256806f163a01ac53f806d15ca2cb415f8055001a005c19681291572023c0d38d211ab633f45b286d501aa19b451b8d81029e2cf40598173068a0b3a690c06f163a2cb40368ae5047633ae1288826991f2cb45a589c91a662cb402a8d4100ea2c746b582bf02662ae467e86d50cda0fe2364c6d70cde0fe60b98d6c82c312a4175408d847635da007c3f902c227245ae8b4b011a075c04286c91aea003c58e46c982c227245ae83f9011a075c0428043157234245ad812b15c902365a58b2d1b462cb40468ae5057e069c0e78b1d02f601a4286800f010e0cb43648ceb05da19fc34f86491aee065c11c81f31aca323a675c3db163a01a40758ceb02451b265968d2116b5003e286806902f6003c0088041146e035453f815f01a204745dd81ef047234f433f408d9b521b240464da980ce0afc0d381cf163a143411d8d770c96197c34082ed07be2d6c1968d9d9b3a021a6d3c043010d36860458d9d808604a455c43d9878e2d8a1eac3d508620f626c9c0931b39348609b8ab88d930cb4256c13116b50fe65a582bf02c227245ae8d9303ae36845728d75163a01a42868da5065a0c9c5ad8b3d010a004401580411a4228dc17686790cfe19ec36b869f0d8a19bc364861b1a720b545b184ad09c22d7c1fc8d0f02aa057c53f809303e603021fcc239049a2d942bf85c716ce0aec1fc4da183ae36941968b5b0256368268ccd190cf536960eb808e9a430f6c1ee8d2102453466362861b018117c6286806902f60afc04981f31a3217e42fb85f10cbe1a7c36b86810c921864176819b021603026c9cb4b165a364c6d1c08f065a2d6c09b8da19572367e02180849b3b36646a84d93965a069c0e78b1d1b260cb45ad850d00d20afc13384131aee35641764d93965a09c41378d929b370bac6ccc0c51b2f344433d4d3d9a7a066a6cac439086e0fea6c9c821051a20aa6c3c041010919360cb821b0c9a190a6bfc50d00d234d26abc041010d355628981cf02c70c9c6c3416196ba058c0b04ca7858a01346ab416382c62d2a13dcb1d1a6a35da0b9c3c5078e355459e416381b2037c53f8a3702c62d6c09c8135025e2cb455c8ae50092053c0af8545191e09d40b7416384f6037c51b80d914fe01ec0b18d7f165a36345b28173163a144c6538ae5024e2ae46c8c2b704560a0a13dc0df146e036453f8d9116b604e409a812f165a2ae45728049029e057c2a2827b02dd364606f8a3701b229fc03d81631afe2cb40e68b1d02e62d946c6cd81167a13945b183c71572049c572815f07ea09340904d7f825a04cc5728ab902be053c075811f083a05c26bec24d050108f60bd823c8a7b14cc29e4d79829e02ca0b1c07b02c50b4e0a7816e82c72d2c0b182d31639356e15f823f1a4635dc6accd3d0cfd0b4e169817316c933ae11c8d5b1aed05ce0bd850900ba036453f8d790cfe1a7c3248d77032e08e411f81ef192e2b920b1c2d316ca060c02e80d901be29fc51b80951af219e436b866f1ab200ac019802f167a2ae41628d29029e00a41b2835b01da10ec0b1817319d5356628982bf1ab2144c6be8b2d194e35fc5724d798a120baa169c2d31695355e1b382e485a735e458e82d31aad35e628881831af2036453f8d33025a2b9412783f51b19363e1b2835b087536360af81209aaf2d6c06c80df14fe355c51b4d8588e610ea169cd6b0a1a0afc02d817b01b2037c1698a7f146e2cb46c28d77032e08ec0f78ae502be33aa6c2c6450dae19bc6bec1331af9355e286805b02f6355c0f781971ab7356c3254d5799d6057c6ab42d381be28dc06c8a7f0a1a016c0bd8d6b1b022cf46c28d2d032e07bc5dd86770daa181c1694d2d857e34b432242d3857e016c64b8ae51776049c33c8ab90dae012433782d29b0b0afc02d8239049a35dc57286450c861b5c36a866f0c0e0b4c09380491571360616284ef06460134172836506b60ecc21d83f11adf123c2124d5f857a0b526a0cd411659357628282ea9a53012406c8d2914fd0ba60a78049016505865ae82e902c235746c24d359a6a192a6aec161034e135428985269aab13945b143f98b7e17a20b0c4a916960fe42898511163a35bc0b043f9969636041fc8d8d02c22c746ae8d5487f32d2c6c08d8d16b6357c59e82c500ba13546c78081025e00ac6928ae506ce0fe41724d8f895234da6afc05d006613940408d5f16c536362548d6e9b032d7c2708b3d09be2d8c5a58d810a26144458e83c302c1360602e8b5f09c22cf426f8b6307862d6c6b1860d0cbe1a046a88b651abf15746af4d63810204e40978135005634945968ae51572053c11885449abf12bc254860d0c16197c34f86810c920bb46af83db07be358c58e42e996ba36041744d8b8a120afc69183e50cfe15fc34f86c89b13060c0d14d5996b604e46ac4d8789de14aa6c0cb4b034e06fc5968d811b0b06c458e4d8180ba0afc0c18513194e068c572824b16ca348c33c86d70cde36046c1c12f16b5360615f8d6b1aff049c6becd6d157135762758d5c847b142c11e4d79965a0734667c24b03450ba61748b5d199e2c745a584eb1af200ac0198d251ad62cf45ad8161058a0d9c172812f07f22b926bdc3db0472) (ReplayFast.packedGroup 6 0x53c07e41e1879a2d8a0eec00113920164203851b066e07840fe81dd0002070c18c84131181086e22484a683fb351c0978ae500ea092465041e19392354c02c417382f634ea0a8cb650002165c5b18b6704620aec14140c196b600042d283d880b301645ad407781be020202cc9c91696017400083050a020afc02c81c301822c740a88b2d00ee0f6c176867f0d3e19241158d7680ef0544596800100b2146c0b98ae509920ccc6a680771af903065a589c900ba00041828501057e01640e1851b0306054459680c107b60bb433f86770d3e1b54328860703c22b9403a824906e2190c140819f06662ae415981ef06ca086a0f0cb4b13920174060812703fa2ae20d2c519199d03060a88b2d16962724000851b02e62b941b880c1066505ce4e480010a36049c55c8437099105465a5800113920c1402c81c30a3623140b9833280b3000428d81e100b22b940ee89c916960dc4199841f01830dc402e8001060a092403a81830246048400f801101d6055455c86430c1a181c0af865f0daa29fc340861701b235745b08517034a07bc0608093056e28dc13e8151052a0b6405c437180ba00041828501057e092403a81830c360f6c17686770daa181c3218ab901d60fcc02e83c1000e31841b8802b1a4a025c014464380ba000418281c3005e020406c80df14fe28dc0af8151056e05ba30dc12102be29fc06c8837104e15ec1dbcd4916c901664e4812715720164000851b076e10de1e2833286cb0144162818301b2037c53f8a3700e60254694802906ca0d6c0768d84876f13240fec3b700022d2c28082bf060a07f21dbc0331ad10dc60008501057e0c1426481fd87b61b2417641a38ab217720b1c3b7087504962308cac8003068c02a8b4b057e2d7409289c900da01bc0358ae5163a29fc0bd850d0002143c2888b6116ca07f41f2823f086d00060008b5d024a27241b881d71696058c59e82f51a122d6a1b8cb4b034604944e4806f163a14340368ae500aa0afc5ae8b2d035e0234325865f0d020dc4288865a89fb05540a382b302dd0dc60d18125139201bc58e806d15ca2cb45a5850d00aa0afc0d7808d0c96197c340865b034601545a58125139201b4572806f163a06bc046864b0cbe1b04340806b14fe07cc2868b5d06e213ac5af84fd16c2338c25f82bf1a42163227ec5330a990dc600082f10a4a2d72092c1a300aa003400e8b4b00020bc45ae830305f22d6c59e84ef078a0b9455c84510766049427e85130a1e2c745b0817b036207d4093819715ca191c03886c514fe186c06c80c5012628dc1ad8370824b04945a544378c86066a1c4c33b08750e161c28437071119360aa811e83472d2c00082f116ba068c3268b5b06060bd44e48b3d03ae011c0454cfd818a1af636a86168cdf1b1435e464d96ba3424326453d83d213841a8853c8c9b27245ae800105f22cf41e28ab90cde144c58e81b1024e2b9427e805d02f6143c5b081f5032e191c362861b09de0bc4326804d146e037c67e815502be29fc04980c099fb000417889c905f22cf45ae84ef0cde144c58e850f16c20f1455c81b1024e2b94326801109fa01740bd81f5032e192c32f86811a5919be4e4812596ba000417882f90249193616282e508a20ecc19d8371800e35bc21d41a39696068c1b846438c96197c34082ee8c170bc4043437180020bc45ad82f5167a0c0c1b889c884ff05ec32641a39696068c58e850d00d205ec59682bf00020bc45ae81af04fe272467e8d330982130c27784eb167a2d7c6a08a7f03e6190c0cb86450c8e1b5c362866f0c36182c6a28ab901d6010c0148091812203126a2c4ef167a135401e82d68c170d443054d4184fe272400082f11b4e2d7469984ed16c613bc67e8b2d00020bc46a0859b16c935061fa842508920f5c1d78d3d82be047a699c1a304fe272458e8b2d035e1434034817b00020bc46998a7f03e6065c32386c50c36190c06280930c1534ce0d1827f139233f458e8b2d035e01a400082f116ba14bc5b2823d0c96197c34080870022057c28680691a5b0afc08f8d2187b60bba67ec27f13922cb400082f11b3a2b9232dcb6507ca0bba321c0d50c17355c51b4371808e021a13fc00105f22cf40b98b2c834709fc0d18b5a84ff00045ae830305ea27246aa8b3c83472cb45ae837103462d9413f84ed0b362d8a1b8cae516ba2cb400082f11ae227240e78da084ff2d742898b2d00020bc413f852a859f1ba432d828a83472d7428981830002093c0d1827f839e272417c8b3d02e704cc6a5400f88a20dc2000c00f16ba2d2c0b9800100de2c740358a7f03e601540368ae50a1a05ec0eb82bf001a005c6848b5b07be0bb433c867f0dae1a7c3378649033608e411f827f16ca14440b18b3d02562ae41188b631a72139401c82cf146e0d146bc422b84720a0403bc2bb16cd00065ae800f169608ac58e850d139205cc03b807114fe01540d880d907f2190c36a8607010235ac0008b5a87f305ec0d88d6080ef08ac58e805515ca2d2c4e4860b00f6356c5b2812f16b635ac0938ab900ee14340b982bf01be28dc6c683c5167a0fe43368d2d0daa35dc33b8d448c172724572812f16b635ac1158b4b163a01540d880810a1a0afc306860b0cbe1a7c340864905da04246bb4c8f88da129a125c55d0b1908ae4e4807515ca360c03a8ae502e6))) (q (ReplayFast.packedGroup 6 0x69c3d481f1150629f450f8a7b0a0232620f8c00100da331c02380410022047c0aa81230f52010c65080dd08f6151c0d3806d04721ea45b18063106a328c12781f10a020bac33d8ccb1a221ac40618093188628ca651ca2f069a2c62650c02b169e28d459d8ab701ae024c1a68b5f0ce2184c05380f3104209dc595828d04e220aa64ccb5f18ef31dc6214c9796520d3451847a98f522d3c1848b3a9923198415a4c679886136c01e86b316cf31fc6af41dd83ba29f453b8b670c2d07761ce86890cd2332c0ee8b4f0c2e2c820eecc57163603040ee4c5780c207cc28181969887136c28f4bbb96620bf45954ba995060bf453e4b6799ae0e725b2c06103e6065c68980c896c7185c6ac867c96c307cc049850d16592d7e1a68cc48f530bf41798b408bf303045408b3d163d0a2e0318b3c83ef2b9430b41f1857e03fc541898913162ddc51d8abb00c61424049803505d619ec3408d11018a030c0f881f702aa047c07385f902fe1ea41f1815b051618ca5aec5a10b522dda5adc43508720e0a0bdca7d16362adc51a817b03e6018401a8093018a18646888647032a065c11c84b30246039c2f94b4b83822d3a59ec6170a1a07cc5724b2d818a344c0cb46d58daa2d3417e8b68963b185c28681f3035e2b96340864b032d2ae628b81a094ff29fc5a682f3167d29fe18382fb16751b4621786d0946f11fc21246e988da151a36ec23902411b5e55d82fd156d1b5618982fb169d1b462198382845701a411545f181aa17c2363c51919c91b160308d148d8701c468b41fd809207f20a8c50302a11afe0338d8a8d5f01c464b4059858a01621fcc05b07f11aae1628d2e8d5301a46ad469f857e348a046c06901190f262cb8ba882f305e41e4469d8b6232ea2e4c4650b91052e0a1814a82af05140ab415d828a05722dec5b10b7906260bc8188830f05e40c3414d828605320a4c14302910b4615e82d085af0af416b469b84ba315a0adc14502b505660a28158833705ec0cd419582f60652176c2bf05d9065e0bd81968b9716cc2e545d18b6617422e6c5b30b9919ae2d88c668b7316c42dc42ef857e0bba2ddc5b10b75173e2d985ce84f70c3413d46398cd618e2317c66b0c5d188e33586228d0b1aac354465f8d561a122fcc65f0bf117de34f85f68cff1a7c33f46158d3e1852343c6c30d0d1a0e36186828cab1b4432a45f58dba17d2145c6dd05151976374865c8caf1ba432b46998d7e1b1a346c6c50d19184636b86108bdf1b542f744b98d5e12e2216c69d0859197634c842c8beb1a6c216428b8cba0a2a005c5f5001517be2f7800a8bef17dc00545f98bf2002a4e4c0631ab91b060368d868cfb01a46bb465b8306336a0c2c4e30309185e0348bba8343060c0d04191830206420c7c181031d067e0c1819e831b06040c642e5858a0b92306c0750c19068e23c81a287df01d46ba410d858a3262060c06300d229da02cc35f05c9000602c83ef00da030404280010cb6185c02c851b008e107c19740c1969603040348b1d07de01640e5810d1659185e5a580c100c629fc02c83ef00da19f40af8617010919f65a580c100d22c740318a7f00b20fbc036815f19460674090465b969603040348b1d00b20fbc0868b2d039632ba30ec3ab07f5185e008811e8a97055406443ef81822b940338b4a87b30c3416a43b78126031213dc03d05a907f60a780fd03c3007c05841518366196a060c001169603040a882f106020bdc5ad8b3d07862d8c2cb83b682a303045a580590002054459681e116b616742d18b6516c62d9c0d2824d0aba152c58e41e187b200045a5850103c22d940fe8b1d0366334436a86b10d8107f60608151165a01645b381cb0492186a0f0c3d902a22cb406080011696140402c81a507ea093458e85910366196c6b94151818200045a5850104e6099c13d810d800216a40fe8b5a818300045a5805915ca030455c812902562cb45ad810d05e20bdc59e804707862d8c2cb8b6516ce128c15d842507e2021c0ba806b02c9043657280c1157204ac5ad83d902522cb40748b4b00b2054458e8617034a072c33e8b650d7e0f9430e8b6709460aec1408239021a05540ba40c196960004060830105ee35a45ad40c195ca00040608b1d03c205465a583ef16cd030606081511659030600085a90181054602c81cb034a05420f0c4d909b60782460c4f5194d190602380848c2f01640d28b65039601bc0008b4b0a020afc1768d2307b62b94124861687b30f6400041a580de072c0d243ef800214040d9865b16c219041f7464b8cbe192a413c5d30b211b060d9851e83fb167c5b2851907ea093c0fe454b8002339c5b0822b82f6140415f81b303ea196c0cb84ab0c96197c34086c105da152c1ed822a8d930cec1b6467780d6021a1b8c51506e1196e0bd81f519b1194602383251a39190e29a8c428c8300042808d348c370aec140461780b2048c00880848c1b060c1278c908993001428f4437887210121f9c33b070106960c181a485ab0af426d82d483c3078459e43cb879633e20ccc17b03310f6626c8b6309b60f0c59e43718ba616321b2c0d3010108ae2e3859083fb00042d2864083bb14041754059939201640ee83db1696000418c81c3057e140402e82ed0cee1b5409c812f026a181c5968ae5157203ac2d18b630462358c06f8a370092) (q (ReplayFast.packedGroup 6 0x3240ee810515be0a0415d8aea95c711fc0ba46dd8dba032213fc27f16352ade2708093007207a40548c81199909fe000812303ba09fc1938b3b065a2d341788ba9146a01043608d8715c6005c00c8cd102562adc0a78d7901fa11441188b5b079d2ea60f980dd00c22eea13fc1f301ba01841788b4f1932328462b827f0cd20acc358851f188613646568b551a2616741418281175208c41268ab7025634525ddc093069a031435e868907311b760aa86dd03352ad628784eb0a4d2a262cf85a515162a2451b8a8c956710641cb812b068a35e4559421984322aca2f9cc7f00c60afc55a8a3301d2024c5dd85f2962f2c8458b8b1e9a272d3c2d48b2a998b33141cc4d0b8d76153a58bc5a9162d33ee2288ceb86760da2668cae302622caa061c0c9020a066a053c0c3014e0e5c0aa8147194f11fc0b84bbb950a00d455a4b6580da0212543c44d0b8919363688c8e8bdf189c622428b828e05da073c2bd01ae024c1a680e70cda0b42073c6bd0bde030c073864c83bb048c17881a703ba0cb429081d705162c5c58f85a70b422c8c5928827164d0a2e1458a79150229f42d385a115122a2c2ae8b650b250a2e030828b167a2d32145c28b1656169c2d08b5517762ea2354c13714dd077609181a705e207745418b2105162d3a2fcc56106e108ae22483d083bb048c0d382f103ba17e453b80650a0629f43548a8b194e2a041928a7b09b6310c0a886b1150e19a41158d0a994f168c5448827151917e6000812303ba069c178805f194e2c6c06e850105d619ec665868d0d6217e41ce4ca78246069c1788503194e315c32486690cfe1ac430b8c43195b2d341928b3a994f0bc42ce85a31752315c324867f0c2e2d545ddcb59104f28dc1c2422b8472209c54641dd83b6048c0d382f103ba29cc53b8a7d0a0603041158a81064a29ec5afc005188508ae2ce85a315162a24546824d146e08ac54341dd8002048c0d382f11a2a2d7c58d80dd00c6140417581dd19961ac42fccc4316320c9420c85f896bf00041788b5f00c2140c0d38ca704722eea653c50305e206645b18669169a1ac41928c4316752d7e28181a70b3a2d7c5ddc12102aa1b525d4c061167a2d5a5afc1a7047233ec5b18b56969328dc5a448c18d621ea66658616843300f46af41238002048c10c87a900de23045398a7d00ce2d7c045802b008e01040218a7b143e29bc1a68ba91506144c0948d1b14f22a240d284e515160b5c6a1869e9753019c6684b5f80de29f403381a7039e072c5418a790a022cb435986b118fe332c17683df1502355c50f8a8514f604a41e28a6e965b147c62184d90b5229ec54483c3150123063d486d711812c7663f82d695d32b8c5708a2b00c6024c1a6817b82f60312573ccd707312306000812304321ea459688c0950b00e45af4a378aba0dc2460c06f1182022c0238041199d23065748ae30a02018c175867b0d1a072c57380dd146e0e723d4c8c10f5229f453b812314e6086404781a703ae2eea460c7a90432048c000808f034e075c4608adf05162c5c09885f91a9e2c9a460c1d716391ea65d4812314ee0864541800114fa06cc28187a90c2e038c6658a1f0d62310c28f8a7b09ae230454247a98f5229ca5ddcd1314f12ea610c8123000203743d48d1496cb08e45b14b2d81ba1ea641b81070ff2186623d8164867f07cc0cb4219811e048c10c8a7300020cfc5d48ca7078a29bc0eb812914f1086610c86190daf073c0474619843201bc19f812300021ea430c80470116072c36b42198432023a005c00b0189193e023839b89de0b9210cc33f0002353c59380dd0432075c19f8d4f1672069c19f8d4f02462bac02f8d1716b1086604780011776048c30c81a700be07cc65081970c8e1a3432780dd0f52011c0438017195a024c596827f04320acc0f180b5068a2d940aa817508fe0e6a656cca101ba29fa650c5030a1a2d3a5ddcb1b05fa2c8236bc7a9078a2eec09486d6965b28ec17e8a3494ff07cc59646d581ba2d9219fc0010daa0cfc54082fb14f91b5653f804700de022c0e786d4867f000419f8da50da90cfe000812301ba32b419f805f194233ac17d8b1f1a2f14340468b650c9219fc08382ee99d704c45a64b1d96562b8c58d823b01ba33aa56fc06315be2c7456e4ae795ce2b7c2d48ae89a2b2b740308ae315d206cc59e4d1384762d8a04bc097016533e60e78ce580de0222077c18301de00a2005cd110015338e6a182ec99b70f4421c836a99b30cec1b54cd180722d7c2808d26999f28ac5748ae315c2140403180391a4e2d7a662c68d0ce12d7651583df14711b2627a86c8966f2d7459b859d166132b66508cad05f606bc58f4caf88fa0592650cb2b05f62cba19fcae705f62b8a04cc33f0131186657482fd15c5048e091808e83e3018c65081f10c1a144c0d081ef019218646888c7f0cf60bac2548509168e290c1a68ccc83e3018c5178b191946024c061817b8c32344463f867b02c30584666412383e2073c66381a700da00440918239023e32bc0218041008e00040bd8b6314ee03746518835197711ec2a3417b94fa28d406b817a995f331c023800114fe353c0008b5905e62d22656cb1b035e2caa653ca7d05e629ea0f8c1f1011d2d2e5a58b2a9943018c30b867b1a2207cc0644c99969e06cc58d41f1998e0104023802b0002) (ReplayFast.packedGroup 6 0x8b41cec4fb03210e6606a80bd185218642008b0f083620dc08387f88693075c5da4347810e010c16ac12b15b10b46194808e8503011c1908088843332c40fbc5a3187907c61e28bde833f039c619419b82622ed20bdc06b0c81058e24f8c40824700fc26e851f0d6631fc31e8ccd19920d140f1859481cf16a45da40c9807e357a063c50d00d203060fa81f6811b07fc55c400998ee2a12002c3c102c5000e0028003011a01bc00080c1010a01040718a1e800b000c046812314fa031c539800500122a04064812b1b2229ba064c003018e29cc0048a81026229e2004c00302460c9453d832d150600040468a7d018e00141788008800b29cc03382f1034e073c0e58a8314f214040028b2c818f000c046806f0246000406080c7150203241f78a791b3e1aa2064c003011a03040008123018e2a043068a8b0b3a2a0a063c2f1065a0c94541800914f50306001808d039e072c5418a7915120e12004c06f1b0e029c50f40038002037404680c1039e01bc6c38513034207bc0918327065a0bc400080c900c6002406380031472024c1a6803902f5000e03781cf0a2606840f78d87018e018c0738b5d1456100c33c867b18fe3444062812b0006288c69c8a41026228c4077c231056e0a0a073c063012600e40628ae91a220f7c33d8402818f018c06382811b2e100a004c0c900c6000404680c1039e01bc6c38513034207bc0918327065a0bc41f7860d001228e45b780930a12366a004c06301ce03bc6788155001207c468880390cf6354452140ef81de28c409b8a2281df018c5dd40e780c628cc6c98b46819302340608123064e2cec0e7806f1b0e28d4000834d01260bc41c28ab716a214d427581cf00de361c51a832716760bc40008039069a0b443388b590c26170c05481e30a81024603184030e1619ec5ad8d11012203ba063cb3f07be2b82060c08d00de048c17880010182018c06381cb034a361c0648b771476142406b809305d619ec68880c503de196c1c240c9818e023403781cb1b0e0304031800102460bc428082eb0cf231fc06480d7010a00ac02382d51465032600080c100c6048c178850105d619ec688867918fe031c046806f0396361c0cf80c9064a333c0cd80e70cb607bc14080c50006357a073c0630a020bac33c8c7f043228cc51f8d5f0006039a10cc0630a020bac33c8c7f01262a140738b42833701bc0e58d870962136426d8b45078e17ca064c06305e21404175867b1a2201bc0e58d87034a066c04980e7018a03240f7865a833728e42ce8a4281932dfc2ce8b6a818f03040318001011a01bc09182f101920c940cd8b4101ba0e6451d8041073a0d241a383850da22d6c0638b791316262420384a3108e0f5c10c8a3716ed0e7600082f100c60e6451d8161007a031c55d439980720d340b04219908a0f8c1f081dd890a17d4351416187321a2c3448c7f19960582063c39d018e123c1c1419b80c61404175867b19961a3433786b10336037410c83988337310c28f819b168612ac0ee4219834e07046c38c968337310c28f8b2909b2167c5a28b49168d039e03189c903f23662064c0c916d2048c19780470002023403782f1070a145c073808481930304091808d04320e1404685170002048c17880c881830234037812305e200041db8407195a03040cd81cb1b0e28d406b80a6896b053c11b419b82460edc20380c1195a136c04682f103350ede04683b7039601bc0918085008e0cba1dbcd1316990e760a780c702e211ec1c1428195c228cc02f83b681cf2cdc0648b310b4e03745ba8b79146e15745b9859303f2067440b40c9966e16a42d180dd16722cd40738419146e171c1ce8b330d1213fc0fc8d0a818f0cec1a18d788013032400480c6833f09240cf812103de152a13fcae705d50866031818305e20cbc5978b690b3e16942808b6f16da2dc417585190d5628dc33d853116d619bc0eec1f90a99066e28d8b4b1656167c2d28b5716aa2d6428c855d146e16345a985c709fe07e42a78c9b0a3d039e59b824b166903065a7832d1699029e542834d1989023609182f1014e29dc53e850d011a2a041968325150629ec0d988c11885023605381dd0002039c0718a1f0d8229cc53b812314fa143406082f107be0bb4340864b011a29e410c820f033608e414082bb151908660cc8239020a1064140888702d62322046c1af0119039e0538a770002048c0ee8a7d0a1a030417880e715020cb41928a8314f606cc62186b30d6231fc3348ccb150a06641768a1f0d82042453940e7814e29dc000812303ba29f417880e715060c9c53d86170cf61a341cc834d143e1b0410c884481cf0bc40d980e684330f7c53940e78a1a185c5b18ccb04721ac45468b2d0c3629e2053c1dd02460bc4000827f00c61b7406e80e7163e0cb41928b211632140426d82eb0cf219ec63f86111a221a3405383990082361c1a280171af20862073c0010dba037413f806303ba048c17880e715ba0f7c20186790cf61844688868d096a0c9c0538d87002e010455940a7963203745178ca3012600e405344b58dba2c84593859d0b462c944138b2281cf101c178806d0d82039c1938b21162e16745928b27057635f2073ca2f00c62c64651803901ce0b4425a8d268dbb09fc031812305e2000430b86810c9614340f9819b0472037433d8d110dba)))) (q (q (ReplayFast.packedGroup 6 0xbfc17c81a080c7002450b8065176a018c0d88b9480cb00240df8a1680c7069c0048a17038630cc27883ef03222c3c1168055824e2b62004c08900c6002402a81a7065a30cc0d98b9500de361a031c4ad00ab2ffc0048041011206645da80550a0214346198b95065a075c6724055811206645da80551a1230ca02ac009008202240cc8bb50432018c00b806f00d62e545528c570c8a19a431e86b102c2306c194808f03a22dec02a82f717be0d7c05a83c503c62b6401d817880ab022410c806300de2e540358aa518ae19a4358816118360ca4324867f00aa0bb41ed81630849018e0048041010e086404482f106520c9460d8bdf02c2018c1f186b0801300240d38199176a072c5ca80a7161e01940eb8c330a0607445bd8a69006e07940bc863b0cd20cfc552819703ea30e431e86b304322ffc24f816185fa147a004c08900120b4460d400994d202240b0819f035e022c1788325065a2ffc5ef8c330a0200220d7c16114d2011c0228bdf16f607b40f281ae833f038c02a806f00d62ffc5ca8b61154905860448161008e0c94045806f172a06cc2968c3282c329a407180a7161e2f7c01c834d011e0bc45ff806702c1029e5348089033e19445ef81c105e20ca41968c1b1866038c05341c194d2067c04741af871a0d3400788b4833f06645da81a703a2075c0e58b7b18662e5426e8503069218ec31e86690d66315c552819f1836147c17e8bfe833f0224194828117fd066604481c1065a06bc60d819914d2038c25581d5033e2dec0f68b0f03ca331c4048bff008e0bcc5ef419f81fe06bc60d819914d2038c0e0825b03aa073c5bd81ed172a095c0f2823b1009066604481c1065a01046638b0f03322f7c1e284b08333070402084ab03aa2dec01f84e901120cb467c8b95033e0f840cc86450c7a332416a818703c62b6410f81fc833f07040dc819f16f512ae0448d070381100e0308c53067d06be044816308062e540d7808903820cb41f084ab154a018419f86490cfe10941ed82ef17fd12c60948ad88957100c5ca81af0112070419683e106f62ffc61c806903ea065c324867f05de0f6c21244038112070419686d68383022461985a5187a0f0c5ef8bff05ee12ac5ca806f186602242018c1b0652169461e83c317be07041f08da718ce2b62255cc330112100c60d85a5187a0f0c5ef821903822ffc17b806902a230e41bd8b3d1549100e04485a5187a0f0c5ef81c107c20c2462186b117fe018c1f1c7a91729018e184800914d2010462186b1199601bc03182ea87c30f84619850117fd0f86044832d07c61b5c5ca4349806e079466442d5807a08840c3428180d201b4043802b008a01045bd8a6903ca332431d8669199619f411c86c307b60bba0ccc0650476066210cc08909b6048e26c8bdf078630f2031c063154a048c04281c716f506f61e38ad8833f075402283c083370eac6c240e7807e13a46af82210cea17ec0c34089985202245ff819b033e2dec073802b008e01045ef8a6905ea079414040e7811201b43058c2901122ffc0cf80e718662dec036821909d206f210cc0e718662dec0cd806d04320b545ef80eb007e2b646af86750bf6061c110834901090ede034850d02e50b560cd806d05aa191433c8085039e2e54034850d0cfa35ec17642d580da31fc06481bd837a2f7a10cc06d037b0c9c04340e796f608640de80e684f70f3461e42198056011c0208bdf012329a40f28090837b1374180850103362d940e58b951182147a0cfc089185201140cf8c330b522ed40e88b64833f011404481d516c9066e0d3819b16f601145b2419b837a06a40dc8c33172a030e1f78bb4812306f4186828081132ffc587819b154a086453480411852100404880c3172a01bc67c8089033e30ca061c3df00be01040f9850d018630cc13d86810c9612b419f427b87be0bb41db82f50343306c5ef84ef00b1030e286830103662b941764091961e0f7c552805f05e20244619850105da1a0432580c3172a06cc19f40c385e22c3c1ef8aa500be0244619850105da19e463f806f0186306c1908bdf04f62b646cf819f8396039a061cb0f07be2a9406e884481230bc458783df154a017c1958c1b01ba100c33d8681070a3444325850f01862e540e7806f0342367c0f780908187017c0f9850d0185066e10c8a69008201ac0428b0f18520f840cd8b950396073c0cf419b85e22ffc16a8b7b034e14340cd87a903ae1ac461984dd0a3d127e1bd8c1a87c3086453483d980d6355a1dbc3df05f60bb21a3c50f0a490b560e8819a84332c3c61482d5154a08640358346850313a46648c791abd08665ff8c29161e0b54552806b076e0a041ef84010ffe0f6410c8c3287b3026c193832b17be306c007834d107d08660e081bd176a08645bd428185e2038c60d828106562ffc5ef8c3300ce0f7c01c850119c60f621dbcc29034e0bc458784ab172a04c45da81d103ae2dec619803703ca13742818179073318f4359851e85ab2c3c614809301aa0e6417883b702aa0b541f08d9f034e127c5ca84ab8396066a24fc6c507c714345ff43e180be01bc5ff8b9507be14340f98d1905d90b5616a8b0e878313c40c88295031d0ede1cc82f101aa2c3c6148bff08020f7c09887fb176a04ac0808ad9076e17c45ca806f0396367a1dbc043006e00e45bd8bdf03a2) (q (ReplayFast.packedGroup 6 0x2e541e28c2917fe14341818c2d035a05845bd40558012285c56c807715b20154619802b172a002450b81b7005e2a9402b80d918ae192468f81f7010101560048a17005e00ac5ca8aa500ae014c287805516f606b45ff850d01b20cfc3248d1f01020bfc17c8c1b1a022f7a02ac1d309e2014c2878009142e00bc0158b95154a015c0d880d917fe14341fc852b0c920bc468f80808057002450b802b186602445da83ef161e01540158c3301222ed41f78009142e03bc5bd81bb00ca02245ef40ef809e0662044cb0f0012285c1e2812f185101960158c3301222ed40e6825b0012285c55280d900ae019431f8d1f01020bc4296406580a600ac6198091176a019461e84e704b6002450b8aa501b2015c1a48a6905da0222048c009142e06fc0488b7b00622a9402b80d90432182431e81cb187a04e409981bd185102460048a17005630cc0e483c1009e06ba032c4ed039a1b6a015c1d10012285c029851700562b64048806500ed02460048a170056067a032c07504923622015c1fd03a2002450b81c3154a0364029851700ae00ac03a8d8904922ed40328b7b00621374040860918fe18f406481cb04f62f7a032c04f0466063414d8544805707f40e88009142e2a9406c8057161e019404880ef005600c40198b7b073a2f7a077c009142e2a9402b80d903fa2c3c032809103860204304863d01de2dec0e28179050229a2077c1fd0012285c552805703860364040860918fe07445878065012230f426c804f032213ec6af8bde812330f426c8009142e070c10f81230c1218f40778187012103be00480ef142d048e0048a17010203be0188091814e2dea032cb0f0012285c048823100c9024655281d103f22dec09180ef0121048e0048a17038601240288a6917be0714188863f1a3e048a048c009142e00c407e83cd078e053c5ef8091185107e602784f9046a0642077c1d100a6145c00c8d8901de09520e8cbff0012285c0e18aa501b20c1428081d1185207e41168bde83f314040048a17060a070c55280d903f107460048a17060a1404552805701b234dc0e8422d8012285c1e28d6715b107460d38009142e0204018813903a22dea0e2c4dd069102260408b670c1101960968bb480b3002450b82f105f2022429440539872018c0328c3300b229a4116805316f6137427f83990691048e016805706c901de0998bb480a7014c614812300ed014e03b86070cd230e40318009142e014c5ca805b02e5014e03b8d1f0d6e08b461c8065186613fc0318c430a3e2f7c26a84d90b52014c61e8bb5045e07140c840778012285c03b827f80ba2ffa03bc22d0012285c02c8a69005a018c03b41239a3e1adc1168c3900ca30cc27f80630a3e310c091422d80ca30cc0fec00903ee285a02cc0651866002450b805903ef0c145ff41d1838a2ed202cc05917fd03ae00480e5142d03060a780eb045a03f202cc009142e017461c8065186613fc0318059009a2d7c5ef40598012285c61c8065186613fc03180c1154a016406c8c2c818b169461e4059870a01946198009142e00c4019802f16f62f7c56c84fb00b20c74061c3cd03ee30a2060c0950012285c02e8c3900ca30cc27f80c1006600bc5ef8ad91af20d141af8c1b01ca09fa060c0950012285c0608bdf018a306c1af80c31af230a409a8ad8818b002450b8c3900ca30cc27f806301ca30b2061c3bd07660dd41bc843a8183019461984db0012285c02e8c3909fe018c26440658012285c06280e51836037c53480c717be00cc5ff806500c603040258b7b09d2357c0258b7b00ca19b433a87a90bf6030c5ca40c18012285c06280e51836037c5348bff00ca30e4282805d00c607440608b9483a3002450b80c717be2ffc032805d03a22dec0618ced0c75030e2748009142e00cc0c38cc9043e078c0fe8ad9024e0b540618b0e818f13bc18f8058818b03140048a1717fe031c18182f905fe30a45ef8c1b078a2b640048a17024e2c3c0af84a104af05c41488174818f30e45ff806304ae031c5ca425784ae2f7c61c8bff0a0a002450b8063064a2dec0188c2c864b014c0e84059809a016212bcc3917fe14140048a1700c607e60198c2c83e3002450b8315061607c461441d183920f020b9c50702e5058e0a78cf6818b30e40048a17154a015c0fc80d902c6332c35e80c50126095c534416382c62ed412d8009142e036402b80631872181c307808105da29a404981d115b2049c5ff8b0f0a0a0fbc53f8b9483a30bb453482f10012285c19281d087c30be45ff432584b613bc028819905ca2dec1a281e501510bb60328bfe8503078c0fe425b8012285c0158031005e2dec56c819983a613c4116819082c7002450b8199006600bc5ef8ad9078a058a0ccc19914d2002450b80d91872015c03182190c0e332c12bcbff00ca27220e5c223039506660048a1701b230e40fc805700c600b404981990433002450b8081027204cc6148ad9078a07465ff82f917bd072e273818683830be417540658012285c03282f9009a2f7a0d7c13315b102262778bde80c7022403141a189e214aa044c0891866002450b81b1037e06ec5ca8bb516f60fbc027819f80aa2c3a0ccccfd0c0d058e09c8c2882c3069c1e040a78012285c0968127176a08b456c40898012070c50b40638012285c03181bb16f501960048a1705e2) (ReplayFast.packedGroup 6 0x52c6388c548c370b640f8461788aa31822cec4510b3918461528271063e0ef2307c45118c1182e06580288c13084448b4607821204f22f9c7630eca134a2f8c7d70fb6134a27cc45105b213e41e745878c4204fa2c1c5870b05175e22883688b8f12fc25d85928b870b1c1c045a98ac2134a2d1c4790bad167616c83688b2b085c46645838b06134a2a7c3ad079d152e1cf800e8a6f0a8463245358c060ad2298cc5501e2158c1ea4519854a0572281c627050914061cf8cc284cb099415a44ff84e20ad227dc10b08ce056a27cc43906d1139e22381ae824b16cc09243e386760f8a0c3c4e7030d0a061088280838301740e0415988ce056227ac0711a790cfe030833e893f11a424f4073855601ca1c3c46d070d0f1e23683c686db112c1b6405980d20162279c06d19e106ce0d98c5680cf019c34f44dd975a165c2cf859d17550fe623d83f889b30c9c32744c9856231243738469093e056c2b980ff07fd08be222822e8963110420c84ab890a31f40fc449f8562173221bc19d04a101ce2328072870f0cec1d08386850b111414243f9819e05921f7c46109090f8e364836a87c317b464243cd88be110424243cb823218621e3c44b0742129a1e0ccb502b50ef6233810702b50ed62428cab0b990e7623e85d88733111c0a6436d86760e841b64363829a18bc37285ba86b310742534285813e0532123c35906c610ea122c247050a09121bcc4510676066a0c3c227030d0d9616c833886bf0e7c2a3435d807e13a466442d589d20b521aac50d07f10d4e234815c864b111c2dd431f98960ad2032c46900ca311c65f431d8a1a0bba13dc4f5008e0c8413d40a5906a1fbc0528808812311a404842ed902e20bc140c20b10190546034815084ff01442a2427b86ba0b92130c40707a108d6324867f05dd06260c482350c7d096e4048859013e23aa06ac04700860f42054c09301aa02a2124c6b90ce633320dfc463037d08d633982d684670a9415a423183ce1da20acc10702b108be052814c845b0b241fe421989ea13cc1e742078cb219920fec537087507e6220808c83ef044408b802883e30eac20f83d083a70b14163836883a311840318cab0909072622081ae80c70aac03141c5888206bc63e8484838711040d78c7d090d06fe0ae81bd8c6212120ddc6e718920ac40bc815d0a9202f41c541b988e610dc1c541b5875611cc20f8d0307fa15cc07f8d04835f02740a641ad9796280417c8be683430674103419f88e60e2a0ccc559040d030621e80c10d39065e0ce82028323180c216418d887e19aa0bcc2b108d2173a077c26101dd058623c85da80c71184031415388861a72062c4650189048e15385cc80cb11a403240ef843a022604485b881db1b9c2e740eb8c061b4a063cc4d0b7103162bb85cc81870eac1fe40c18dc61a1424040a788161222048c2b10b9a311c0ae408d81e6052a044cc730451020663685b880ef0ed421d40738afa1732032c2ab00c715e42e6405786a61a1c31540558d2a1bba029c6e10d0e0d52027c19d040100be0dc8348805701c462840098056014c0048a1706fe0df40278033005e2f7c1e58ad8809f013c029802b17fe002450b837b18360bfc02b806300c9013e029802b17fe002450b837b18360bfc1be837f00ae013c02a80630c12181c63f863d1996185c1758b950952060c03981c9039a2dec5da83490062072c664818714d230f40f18221012a2b6402483cd17be33341a280b902a6318421d80ed00510196072808080b314340cb4057801209fc50b404f8012285c13f8bff0012285c027803317be00bc56c8c33078a030a027c009142e30cc18285011a6e018c0048a17010203940278c1a80ab2ffc0448055186601dc029802b005a2e54286805900c6015c358851e80ab014c03280590012285c02a8b7b0062143c18f8bdf00ae19b469c8ca5187902265ff8053005600b45ca850d00b2002450b805516f600c402d8063183603ac66a407780ca002450b805516f613a426e8bdf18660c7c60d80e500aa2dec029802b005a2e5428680590012285c018805b00c63352032c05900c6231202bc05700b3002450b8bff060a30cc029850f00b101560298009142e01541788bff060a30cc28781a080ab2ffc02a8c3309e21b6c029405780a600ac01683e280ab002450b8055176a04cc56c81f901890156029802b005a2e542868009142e016c0318055014e2c3c02b867d032e08e40f786ae80af014c015802d1afe2e5202ac28305763102027c05306f600aa016c073011900ae0048a1700562e5402a802d035a01940278b7a805b01dc0048a17154a015c0168bdf0066022404086070cd200ac5ca833f00ee002450b8aa500ae00b45ef8033011202043048c7f0952357a044caa50012036450b4077805a2f7c00483e1142d00b602a805100ca00b41e28c2880cb01540158b950012285c0d681b5036e2dec5da8199186500b60168a6900aa2a940048a1700ee30cc0638c1b01b607c403240778012285c552831901b20196032802d14d201540288009142e2a9402b8081025e04e40188b0f176a03045bd406580ee019461940778c0e332c0168a6900aa00ac5ca80c7183607c430b8bfe80cb01542d1827a805b01540168c33079a30f403285a3185101961e28054805b2a940048a1701a600b402a80510056))) (q (ReplayFast.packedGroup 6 0x319419246158a1a06a419f8c5306b9184e0f38cc88b37212429d884089530a9c21f859a83130cec64e40a989d2062201bc043198d00be01b81e50152184c30a84a90c7e00ba309c33f0152184c3234b2b9656284409b89ba965704e40998ad495b72cac5f88bc7060e2fea110c22104462b6a595cb2b17b60bcc6084b2b85f62caa596c0e5107514f609a8ac084930d4401c82490a792cae5ea82f517e129a62308a6902452ca622483ce964f118c2438cab093d10ce21c8433079d2c9607e83d4964711ac0614435886a129a1c7cb2310760e3c4204b23872a0e4c4b24b2188a20f3a58fc001183e088c5d34b1b8832122258cc105055206f258bc449083a313a2bec21d0af9166e1f783b50d461ab462686030b72166c15a46cf8d9e16e251ac2b5146a199a587c1791956122257fc4410fe12bae15880c495d31784660440b88be061e2058484807700ec0c34031806200020ddc469037503b623080ed09092b9e5428a7913ce0c245054ae58d660532570c6e700c528fe05f8a3e95bf31c40a94add854a0ef203ac07519e118c605f863090bf0a1442f4ad988e60ff254ec017001a02c2306c60d07f5290e5218a9d01ca268254eca4315392aee21c843307a529a653486ee81db03b43504ab988c2048a46ac21511a92ade1538124956701f409f4aa58e0e0e3c381458f8592133c263858f07f52a165428bd705f22fca545c9ff15fe049c5664a89950a279c17b89f0950b0c141888bc0950727fc06f8a589327038c4c9480b901620b226dc4db02a12a064c780e313b91fae0e887ea948310bc52043b588c20ed253fc45906d129f602382e490f710fc220843d10f501de1df807694f7031c3314a7997ca301c18289fe837b118c0de815a94ef11fc0bb480b902a082c40548a7887e10f44534a73887e16e2537c43f087a255a534c685090d290e06c80dd13fd29062198380947f0ab40df474d8e861cec0a9874c946b1a142444a27882e01f41ca831a8b27133c263859283f70ab40a281fa90b70ab41de47638ec619aa044c56701110906222808c83f7312432b82cf02ae07ec12046e1875613222cac847049b16543708291049917762758c7480e3099c09f4019803201c2126cc850bb90346126827c803f264452c8135144d006600f801901a116a663085a908751b860bb829314691a6e082885a8b2b1a6c2ca828f0d361b82413cc4907791a6e4c28827046e28fc52089391296262c2bc86610dce195c24f869b0d6222b2520c2b3009e033c0ba4a3f8c12209a51dc11907f128e622a819a8fb71f6c6ab4a378836050232cc6790c6a19642bc8243843a097c1214a1f8652369a364c2b10d9108a612f8228904f209c50f8a3702e9193e0ce82b108d210dc3278252946f0a444134a1f82ce2572122c26b143d081e443820704891776304895c8b0711e42c185510bb928d651a887e86b7114421d835b07ad28d64c18237118224e2303c4130c0d160e23c84d30b0615542ee4a33809203f212ec25d110d1d9615887648a6b0a9c29a49979466038c07289969467298c06f8a089463007c00880b2945f007c0594a2b819e013a50fcc6518d1285e13486b30119076e0c0818303b5209e413817693930df40cd457d821215f2413c28f104d262e153898984d60ad2475c6610dce0312413c82702ed23662ae858e904f0a4c4134203833a236431b86ef02f2152410148d986a602f4027485b8552195c624824102ae064c05e82008daf1b5c3144827930621fc42d84e70c5e1b94634882690b7216c11b88c111b115f6155857d19d201ca464c4f103d9230622387fb18d122d6223808c90b30eac42c488785420ad242cc57307fd20fe02180fc89f70aa427d4837897615c241ac6270295209e11b89388fff026c00747fb8dc618040464089888e022234ac4470d2a0e623f7c2c9058a0f3a361c6c30cc1034e52589dd01a62a423edc017001a02d23ebc023002a02c23d4c4690562056a1a9c2b106a503ee17180fb190d0dbe228836f08720f5a3b2c2b5189619e23b1c42907d502ae23e80cf0ab21a3204cc0ab013119be239866e8e17107c1d586f185b2321a29ac5350b9d08de14b82368d730d040cd45578d72173a2a9c5530aae134a08ac3ab083e114416c83ce821f045408780288a2f033c1fc851700ea080211bc28d02ed012e024804b046d1b86466821311ed145e10282010a2e362236ec451193d1b6e02a83e68daf188409e46d38ae61012364c0c50d8b1bbc31b83bc8d871b9c24f407180e20472026c04d19ed1b0662d8c548d7b09cc09f46b98c021bba34ac62f0d290386070899c8d6f11f4630468b8a1e1a2a359cc6305690f0623383c08b2b16544ae46b181fe0fe2327c57301fe193a355c54902f1161e2c386348c970ac4234864b02f11aa617b89ee8d030ac4340469f80fa106c09f468781361a1a1b1c44706c51a7609589ba8d2b1b942de46198c161862346c33b07151a2e28885dc8d1311cc1c042af855e0312343c601073117462b985d08d03080410180bd0a9219fe1a98c4702f1172e2b985490b9519ee08c825484870414121467988d232fa338c443069e16ea337cb5b07f9099615082648cb716242ee4651817a055a29ac5350de1193e24f864b988e056a324c43108720dba305c0cd0c15190629c85b68c630ab40ae462b888e) (q (ReplayFast.packedGroup 6 0x62c162859306621eb22c9c21b06de23ac23d8419003a00541628087010a0cbc0e781d70b2605dc386845b0fde17b4608459391d6131c265877d0ab6059c2c985e114831ccc04587e291d7086c475829102e1288e16382c508b202bc1b548eb843605d23bec2c708f6033c1c14593858e0b243be8479073a0e0c0af8ad904a2164a3ebc4cb09820b1c16287d706d6003c22b85408fdf086c3eac7b106dd1ef60998aae8f6b2b7462582328f631f041c987128f230e343bec479003a0b1c0118cd307011dc638983950f591d5e1628757035a0bdc3acc30513c91d5e1628bbf03da2f9a3a0c40d020e06f239cc4790c2d1cae65c82b48e4f0acc53b470d88b23182383c0f302791c0e220843d0e551afe0a086210cca0ad22deca251446088c0f385bc8d53316c119467f854e19fa34ac2c5059215b41ebc45307ad19fe475898a8ce317ac1264613858a0b2422983d088b7116c630460198c6052a2f9cbd506a2298a2f8c22f0bab31f42444493854e0ed2240c393090d09866558480843711b413083a30926086a2e1c08b0e71152e226846f0bbe129a298c7c902a61db227ac3a3065d09860c584f50f2205b43938ac308da112425385e504c113d6561818b058e11b418883830a9202f427a844f02d22cdc3a087b5054a19fa27ac18b058e11b41c18703056605bc0af83f904221dc2130c2610f61139e3d8808b0e4d138e3e0853b0ed1133e23583fc893b138c309449b83ce0d72248c1e70c29062e00a82f1003a021c162818b09ea123e542830306320c3c5e1441588ea10ea1f8c2f5060227a2054c03f01510dbe26584c70982133c2f8418b8982131c178818b058a2a242928a0a8317130426382f106de0bd4186818a86df130426382f1058a279c4f183010a4a27a2188c46d0b85022e130808b091e0b1c16282c909262b6c24d84910875074e1f8858c8117022c1308407082a1752045c26105e2131c260854b01160c2c1798309093a062e29289f28117152c1b7808b0316074c04d83990c5e1b9459241ed86221aa20e9c36f0116098426584c70982133c0e984e70c5e1b9419281530a720d442f98a5505f20bdc0f6899103aa296a273c36f0e1a074a0c5c1a7058a12243518627189a14c462e839918aa0c9401a809b09ca14e400782d70cea17ec0c28001116a1df40c5875f09ce1c1a2a5c36f04c20bc426384c1058a152c5df849713ca0c142928bca8a97098417882c50c02152c5e18317092e278a300c26105fa0bfc17882c50a96125c4f4454b84c213d61788495898e1304292408b84c20bc400e801501160dbc13084f5092914ae18382f513dd125617884c709820b1429589e513de0bdc24a452b85e2131c260854b05e60c2429589f28a970bc426384c1058a278c17e852b13d113d61b7826105e2131c26082c50a9613d4351860109120c2c17f83170a562f0a300c30f165d13d613082c50c4e313427a8399064a026c29c800f00fe1d5a2a5c26100fe1d6227ac26105e2131c26082c50ce214c45df8305092b14ac0d6436f86de125224ec2f1092d0dc656f822e86df0e34162849d06e21a8c3138c4d18ba0e6462a832501e2026c2b1836e86e312242038370893b098417883a68933015c1424497803a0054043448f891e126463042618f5a1ef41308495918212721b8c2c50592321c59d837084c3125c3d68261092a13d42448407073e1a5227ac261092a1eb416286a30c4e31341cc8325013614e42a5426184c213d435185318c4e31341cc8351064913d624b8b1a845b08b43ea4495892e2c6c22386a30c4e3134335877d0e0e139c14a875e80af027c02b437188a21fba130c4970c02125459a809b16521eb459f8261013e1c4a130c497058a2ca45df8bd50c0212543d68027099e2c6c13086a10d461b4452086e7189a14c42a48c55083e159427a87b906e22bcc2e48bd302121afa59fc2c719852ca659484970c02125459ac3991663189c3518b1a96531c4c04f809d0f5a0e7c24b8601092a1eb4162875f16361a8c298841f0f72117c25882950ef9098613080f118ba189c31786a30dca122462a84070ac61fba130c2c505922ca4371868504c21222594c2c505922cd462a46018c022b0e24d8b308c030b142498bd4892b12542eac4470b6a130426782c5093a08dc33585710dc60f5430080f118b9125624b85b50982133c24a849d046e159c2b88147004e005416280f301fa2b0a2c6c4c7099e17542c64495858a12542c7c4a317a9125e3d687bd0f06163c1c681d2891b125c2468c608b1f163c3c18423164a1b8c300870d850a1c32592c4470cd612723c1c58f080e111c59286710d461e0a592c58f088e2ca43518b249653189c626838d058a0e6404d83250a72003c3e04b25880e1e0e20f87828f7b108c2c741d38f7a11440e94783967e12123a8c2a70569163e16281470b6a13040138015099e2ca411b85711649127611b87828927124c24e8c60845b08b42c781190ea12cfe22f87ce967b106424246718c4e313433883988a63189c626853118b92ca616282c908922ca41e88b3b8ac603c43154b29858a0b245944b3788de318259ac56307ad125624a8b3086df14e41b741d3858e0b140e9836b0a722cce04d8362966312446304695858e0b141648451079e175c1b585630a72026c34a4b2f858a0c541818bbe8c8f) (ReplayFast.packedGroup 6 0xa5c48e40ed905205b44a581671132106436480ed08b62522076c2b101da06fc2a480bd017e08144814187898220a40b3889908c6061c58d86a10dce31243188903190a253c158835302f2127c1de815b017a15242b9894901fe06e20c3c16711321e341c688290726251c22c833b030e253c0b084790aaa32142ec8551120616a410683e3015e23820c3c33b0562118c1c6818702ba0ef405e894908e6151a0c3c463189218dc35086ef02f21524344894908ba061a260c16d1295125e2c2858103a50f3620683cc892b0a9c13880c50c5a1d42240c4630c61117621f894d08820a7c436445b887a0de44a3442f88de178c2ec43ef8c021d4213fc3d304fe0f3a1dfcc4909150dde153824486df0e8c64743698c4e313462e8c5f0b710d3e1d1854a8697159c13586ce862315542a881d285932d6c68141b1836205ca04ac09500920022163c46904e90b1631286d905890a2e2238ae50516191a162c399064a0a2e04d853906d909d61588c490dce0d4c2e780bd0a920e1a015c46b0c390026004802a821f002408742618012160a129c0090aa5092600486188463002430541f7801207da116c0091915086e0048cbc83a700242694029801200a20e4c5e70499071e21f846109c5058e0248162834b24ec46d853b1265063e131876482a30c5c596412584d21ed205cc3ab083a0f3a008c0111a19022e04580b914b20d2c52840b9869e0d445e4408b981229941a68bd880130024188836e80131064004879d01721ccc0a887e708fe022c3c884890d5a180c138812482a312a43f1845b08f611fc0048174819309c4064412584661d22064c44107de32e43a840b988fe002414540b58bde1a8a045c08b017600242f685eb08fa116a03bc27504a50026147800880cf10640c5403988c2120200ac26100c50026148873306220dbc01c844100ee1a8c31381f900121bec0a580f10d290026188836f0522110403b86a30c4e1a8462481af0012005423e8170802b1db4239847b0ec2007439d400986220dbc2208009071a01dc3518627035e00e40458067002a1db203bc31106de00e4004838d0116121c244845d080e086c033c5e10bb500e61488a40804f0ddc371402384ea095200ec2b10779005623084870d46189c0e487688013022c163838100120b14163842f06d2132c26082930a810026188836f00120b240048015045a1eb200ac4950013132c2608015058a008c17884e70a8600e419980090002063c0e380b5003a009c0338bcb0492296a013c08b14be07a4013406789ae005401180b50f821da438980a114aa0544523401d81160b145f48c17179a304c26d8b8c8013132c260854309ce007405c82310011009e04582c5179e0054011875f06a202d452f4009858a132c260854309ce2f3427480391826022c60b8be9003a0ccc19782f1034a30642e08c6105762e942cf81d3001100761628039065e0ccc26584c10a86139c17883110116009c00e82c7024a131c5f48c17179a304c27485e7034a30641df841f00ee032435b858d0cda047c0048ccb00ce2c0a0d2c5a50b2e2e9400481a502a22e3201cc4e706220dbc01c84cb0982150c1788015004602d420c84e0817300541628023053e307405c85f3092e298a01cc4e700720a4c263c4cb0982150c2984039802a008c05a832d080e132c260854309ce0bc404584c7058a149c0d38593024a2fa460b8bcd14ba280c282803901be30b22c9c015004602d4273831106de178424486a10d463124313871309ce0c441b787690392164c05087c08b27264439987e701b2059c1a987488a63049460e44e181160b145e48c0918162964124c4e10491139e18887d489c717f42dd449783d61d7a246c2fd062e278a188c08b15860c4222bc09f07af0a9c1bfc27115c90dde3428b1a85932a941c983950f4d08b624b875683ff079c522418b8baa07e2092c4e30fc5022e0928739024a11e4399808b0fc60b240c541258a92132c263855b06ee1df411681ff06fe288c092836f08da112c63041258e661d243f382b1088204921bfc1ff098e132c2ad83770efa1d243f3818b080e1524163837f070611b4587836e83ff132c2638377058e07fc1bf838308e61f3c2ad877d0e921f9c15885490d8a05e21bfc22d06ee132c26082c7058a0dfc3eb8a7f08b615020ffc4c70996156c1bb877d0e921f9c11683d703fe1a021ebca230e660b1c16286d107060da4236853f06de1f8c3c18770845b0ddc0c5822d08ae108c3d687c10e260e4424683d688af130426384230a4908b61168377098e132c2ad818b0a920dbc3be84070f621224298828f02e90f5e1628bd517e20bdc60a422d8996131c1eb846d06de11cc22e855b06ee1df40c58549080e0a4c116843d0f921d0c36487b8845b121435086e70fce03b40bc822c87af131c265855b06ee3184226845b0efa05c21bbc18b09420ddc1eb82f10c1e0e9a1ebc37707ae0e9c38684e708ae31821ebc3770b26170a164c2c7058a0b24002807707ad164e1cf836f0e9a0a442c987328b870ddc30b8176845b0a9c39e421b84360dbc230846308be08b22c9c08b0e060e342c987c508c2121c38c85038a061a8a0c5c5c30316009c00a8613053203f23a6c45318c1170e0c58a408b27170c3f4418b83160ddc30b45318d421a8c3738c4d0e9a05e429887e88317))))) (q (q (q (ReplayFast.packedGroup 6 0xf540b18cba80ab017c211834f00a9015e15e82c1050a111402b405580aa1f9213ac2710ea101562d98423074609d402a87cc80bf017c010427588d20ac40c3c187017a057404886370ae61bbc35583a31b2a1a2202fc7e108de017c23487e4824703e458b405f88de017c0b682b30b3e048c1544055857e104c02a85828247108c2cd86c901fe2c8c396405f88de048c2698275054a16f40a784a5028a16c41de858d088603fc0838271046619843738423089e138c02f43bd8cc6169213ac59f0e461e8c2d8814504ea31342c684430f260ef43648794877b0b6405c8563029e16dc29c8cfe84eb0ac41de412388de167c2d8814505860b0409187a3056209d42fa83bd8dd618cc24f815b077a15cc07f84010f2909d6391844f0846110c3c985ad0c361b644138794824711bc091842302aa16a413a816e8b530a942d8814505860b0432e85f50cc218cc11985c102b509d6221844f054a11bc09184230b5218dc0ad83bd01fe170411986610dce017c30d82750fa5170615f8131159116a633385a584e208ca091c5b10846051407881230b5216943198c4d0b1a110c2d682a50b7b09c418f45ad8f260e9416c86f107aa10e42b186410b3916a6091859f056605b4154859b8b6205143d4864b0c6615242c6844303e61ca2091c423025604a42cd82bb084604ac094810701fe03c409187a30f2a11ac58b83ab1a62158c26485730d9616aa091c5b10846051416182c104661984373865d0886017c15e82bf05b22f0202fc7c70f6e017c091459f8b62108c0a282c30582111c32e85f50c4a198436c863318ba02342dc80f10ac6167c2d28107025208cc58b87948b4b1ea40ad82a50f45167e2cf87a9051a1e222cfc12b02520aec2cdc2bf173d160e0a282c30582119c20985f50d22164a237c58308ce166c1d1846f08460a943e6827107560ad41fd83fd0cc2174c07f8c490ca20e122cdc5e30f35160e2f185830dfe11bc21182a504e2184418f870901fe041469885890df9160e2f184a50b06166c2cf863102b232fc3b7879508ba1e2a2cfc5b1028a18cc31a858d0d26110c3c983790f2a104c2c9459b817a02fc3b785978ab20e122c1c4230422165c05e86110b05165e152815d189209c46484583870a174c2ac82c90ee5130637a86310e42156426044cb8896132a216c14505860b0421686390c5e057406b814c85531c8c2f18736821715ec154810b078101562c1805515d5164e16182bf020e0fa2136c4770185050603d826d028100e622180388b1b0b0416185f48b0b0e8437445838852109c2bb83e68b0303cc3598148847b11443158c5501e21b8c3438cda835706ac11e4081854e12a421f82b50b42169c0408ab88afb10f401c44e18742151a1f9c237125507ce23683a107e506560f980610329004e00984e0821f004c087409580260252188c0130621125e00984968013004c0044571802616a2130c01304c1094e00982528493004c1244231802608c20fbc01303ed08b6009822c8437004c10d41d38026074a014c0130051155607f86d287ff0eac20e83fe80bf11ac42c400b80be024c0054553875a0622245c4a117e1116e22d81f8821f043c1fc414b8cc2198c6248627091604ac0a54551957e049c4ef4543807a0b5a0f6c30903d914de12f857c83b311240ec4021889200820d8c05b036100ae20e802a8173112405c453189da33d2295c0ed10d9149e154865889cf099c30342438552090a271c2d919b1138623a84970bb1136e1d584d1883e2b62058c72b0909009604f83628027009400984d101620a3c3cf829511821de2268c4d10025009600980b1004a134614d872e899b110c2dd44c3888a2b92200c4210801130623785da81630a4c14e80b0891f11140a5445b8c4e1a8c1e641818ac60602012c7df1182009414a878486b314dc2dc432984d61aa433542b798f6102a110c6c1056907fe20c81d083d3104c2bd85aa83b72844585812715a907662358358830710fc242418181e22c5a07ec09d0291004e00980b081d70ad407585ac81cf1b0c3a840b18f32009626d870e8043108c1b740138526004a00dc32106520f52009c2b700260a343b584c309a215c4260828d0eba0a4438f8181057218ac5de8b8101e20882009c2b90522006c009818103d207fa009c013004202c200dc01b05220a3437987150df2111c3fd832480370a441468013004a060401080b1003603f4073818308b61c743aa875b0ea60e6422380f30c5e1b9415b85bc8307006c0c18181056e0762073c025002603f40c181810426123c03d89ab035226b200dc0130036021407382b703b5039e2708291051a060407380e3000207942618013004a134407e848f0ae2130456840e783ae069c009802101621334261801b004a060404380fd05e20c9c2a08a53147a293c0738a2889c3004c00d82b703b60cac04344db842a1d9a26bc14702dd134e0aa816e89970e9425344c780fa28da260c75d0ace1daa247c75d01e61c7a22ec5890345116e3a9809d0e390fc62cd880c8167123c573852b07e2278a006c017001a02ca1afc47306bd0c7e18f815a87c7111404f8ae4840b0e5424441b99316132433040ed905203b44a0829b042a23820c3c66f070a03fc2a4864a81db059c44c816d1296118c0c380ed129e17844a68419087e12143518c4d0cd6) (q (ReplayFast.packedGroup 6 0x178c642431184ee193a161c6330dd6127c3d4857301fe008a160cd95033509b613880b08287125c1f4405580aa050c0a3848e82870c440a141dd873e08f20a1c2930fc20f0402a844105860b042d8814303ba117c3e6826d06f21efa136c71100aa0f04220839304d9004e23a8012869711d41d584530b8a15ac009c01303fa176a188c41907810afe19d8500857b0eac23e840485530b84171831107ce1a32144c5990b710a1e2f6824c832311e41a5405580aa06443ec416588ee07dc0b2426b873e167204ac3ab06be0cec378809519850886219836a83231064154873104d606441108289087e11842d982c3058212641de81dd050e0ed42b9843f090a1a9c34182bd057e0d3c0b38a270e7e0e761d5839c877b16cc21f828908c20b0c16081dd050e0ed42b984a9087e1bfc24286a70d060eac15e82bf144e0e743c74289887e11842d982970efe0a243a2816708221e52144c43f0931088615487cd0e620a7c398822102ce1d2c1de826b028a064423085b305860b0421e865d0d42120c1c98716844309ac0c8846104421e841bc87c3087a0a22110c29f0e6106461358731055201543e5822104de0642110c29107da015411082a700aa0a7c3ee82b50cc6313402a82370f0210b4335426b80aa09ac3ec439d883e340a135c26b087a1efc1bc839c87d311d41d581f708090ef61bc87c284d70aa4398826b0fc20a4c3cd87e504e20fa423187110e8e0844237439d85521f32135c7cd07820e741de874f02ce1c6c3d1826b052e1e221cec3c1077a1d1c0b3839d0b6a01542f6439d857e02ec1ce8caf08aa27221acc5890cf50d2e2f685d884d710fc25b84b3095e159c1a5826b0cd60d642bf86df0dc61a642ff86850d6a16bc2448217072a147a216c3790859126616182c1028a118c0ee43bd88c60ef2247c05502ed0e761ce83f517f5115e34986a5091110b602a843f08861eea1dec14505820b0c2d8843f0bea1a8c0c142a98e620f0415483bd085a0a5c3bd829f0f420ade21f82b70cd510b6216843f053e1f821f3c3e7031110b622f8289890a1ab430182c305820a240ee828709fd0a2614484fe882309a41f443ed80aa05d21f4c2c3058202c4143828903b90ef608381670e8d0aa61e0873105520ef43a381670f350ef61e082bf0586117c1f486930d4a122434b862307790f9e1d78230877b09c409f80e50e210aa615f82c308be0fa434b8639028a0aa40ad8289077a10fc1f3872305261cd21f3c291053e1e8207ac0f101ee03d409e80ff04910f0602a87d8869f059c37b422182ce1e5a0c8c781046e01560c880550f35015e2ef8c8480ab08840b687e502d61d1c21785730bc60a4c02b805505860d3c3e88411020e0f041568c850eed0d3e02b87cd085e15cc2f184670b62051416182bf0582041c1f686910d2e17d431c8447098108860c8879b044205ac209857708ca0b0c15f83e70d2e18e400e874684431f3402bc41d00ae06441bc87930442064402a841b0f1d08860c880550f1e0d3c1c886fe80af05b4110842d0e62015c388442d8442015438883910f5509b615e82c10931088602a826d078e08843d2426d88ae16cc2f287e100aa1eac0b5816d094a1d1c3888731083611a41588447085a09b222bc5e30fc90ef616182bf077907c63458524830331343138c5d030231520c8c0550f56115c0c881b903e21c420c8c1910f7d115e22b874687ff11ac1ff445783221efc19d844b08da106c154843b07561f32162c2c7058910463e884110f5d0d3e13684a5057e2fea136c2bf17c906e623680cf09c106461a7819103721c442528c8503e308443ba41b980aa1eac15f871108360e445f241918fca06441a78055054e09b43d5874703e21f341d582990f0e11ac0dc431b888a285a110c2bf08362fea0f8c40f09f106460f887e50e8e1f842d9846904e206420f8c055044205a418d805508361ecc0f8872484db01543d5816909c5088602a816904420c6c136848f0f650c6e29f87ae84db0a9c02a844308ae1c941388391063609b415a42218e361c5c37a81f1888609c411081f0891f123c39b453f8e2e123c39a434f80aa1eac1a784e38e621c44247c39100ad0c6e15e82bf00fa0c6a1a7c41d080e1f34154834e83e30a9c0f882710e5a0f8c384434f82d21d1a0c8c14505860b04221819104650aa6233859319662b72136c65f0ccd07c6209853e80ab0e8c154805502d21cc202ac2a900aa0d3c21184e308e2160c38b844d0a96129c38d841304ea1c2433183ab0c4e10ec0a487050686123c13680f103ee0b740f8458388e2108c1a78583089a152c253858d0fca1efc153827107c5052616c861b022a03c42df87ff0291160e27187e08a7f0a9c27c40558846138c1a780550b061bdc38b8471089a152c38d82a709f21c241d5853e8b07108c27185830fc2152c3f2458d85b2017a2c1c34f054e138c211844900aa09c427c83e30b061f443a287b708e20b64253805f99b2017c6754583869e108c0a382b302de0eac23584490a7f10ec15e82bf068609b45e082dd03ed13e616182bf08ca15dc36d80c489c7108c154834f0e2211c422484a70b6a0acc10885e908df32243ba423d85b208f42b184f9086614e45998cc284430a9c1f7818104410ef62c6869107d10d3e3cd816b055301543a341638bd2008202fc5bf0a7e) (ReplayFast.packedGroup 6 0x118424386ad0c0617bc03382150ea2098c41440678bde10f423084870d46189c1c18067050a21742e180ec80cf0e0c2f8401587060e3c0138015071a0e4c425882f08c2033c51d8167070a20a42ea85490556155a00ac015053e11fc050806702ee0e3c0138155018216f428a40c1887a11840e1821310a6170c060852a80cf11fc0bb838300cd030608c843680cf2174033828d11b502861c1843d0b82118424380538d46189c2ea4015871e10f4013801502ce03041df80a100a6258c2e18a3b12850efe41984610add03061c1843d14760efa00ac383071e10f40138015018202840298a3b129a170c4c340c18b82118420c80c0802b0e0c1c7802714762cc400a45f38d6204fa00ac01510be170200ac5f3083200522f9c43d0be3170c40245ef871e11ce51d8026886f09e421b440588c20a9c13643bf91d2170c46f438f88fe05d41df838f07060e4c44580a100a60a4c45743bf8ffa0e3e1c783bf0706009c21e84630726121c22e8472871f0efc23f817508c60e0c21e8b3d0d4631342398ae903a106d60da838e877f10142f983be880b0e0c3518405194e313414f85ee880b101465381bb08c60a7c1c983830aab23ec1af8986837706ec35044058d421554231838d080a212a2aac43d0aaa212a1dfc5f108c222c20a5c5f7029608cc3128131077d17de622814b026e08ca2fac08d045e2372239c6a10d4631243138cbf08e517ce23185f1887a2cf2077c56701dd176e29d89868a2b220c0b388b0804f009c488802710820e0c10688f088570a4c4bc415d91fe02344304027885610f428a8027071a0e4c2f881e31092205c0e883710db21b8c3f88c490d0a05740b387fc82bb118c156815d02b6121405e80ff0bb517c601383930be1009e28a85f30bea009c050891900a710f402940278bea17cc28a8027103117d62f9838311a117ce21585150be608342f983830bea059c21e819d111517d620c84890d46189c142885c8be717c44248027804e054a2f8c3831019074642481531019030624486a30c4e030201ccc4d0c4e0a140c68854802b10f400a803903a2238a00ac01510ad030611780c10fe517be45781531115176e203866e88e714ac11788e0887309bc38341bb8dce312423981bb0f5210e424f455588c2121c3508c4908e606ec59387a9087310e42aa45d9841a222a2eac7f1045e20322e0c7f5101e16f620c85f08aff083447d4515852610ae2e0857f0856145205ac1290169025620f80948b0309a42c0414b8882052a215c345085516be2d785bc8b6f08442db43bd8b6a0ef22a1c06b1b0d0c7e272854283d30a9418f41a984ce07a2017c1a9005d14562d7880a83fb0e140fe85150591174e15182a7103510ae215839307060bb22e8c43f04d9173e21f80b0880b0ac42398c490dce05740ad80bd01fe0e145ad85490ba210122e2c11909b51706215856b105d15be1c185c5105910ae57185d50bb60e0c21585ef0ade17042ec88d48b83200440a85d3103515be15e85db0b8215bc2e745ef90320854469442b8bb60a8c2e7405386be054c29d842b00a5176e2e0882e8bb30a9c2e745d5853e29da2e9c46106bd173e20c827114691716418835f100d170e20c801588c200522e0c3830b7a0e0c2d745bd920e16de10688e68b5f0a0410a88d0857b04642c482bc8b5b137461140858b26035404241fd88e60e143688b5b03f916a65698b07024e28222d2cca91565167e229819a8b3b13ac464447588ea196a06cca9101b22772290c41f0a41166e1d580d50b26021a2ccc3ab15b1164e03680c28a43086c290833487070a3c2bf411d88e60e141c18d9506821454670400d9a1e0034517811c8a7b2cac4f0853d175d13862708aee82e3057c0b8455b801a355a0fec1fd0ab508a610e80f3045115be15082a3102113e62b784f88b1b084410b88b88b070844431457f853629da2bcc29f0bd9046e0948bae8227046c08980288ad70e4c4aa453f8d6204f229ac521065d147e5698b0702522e9a0d6c1ad03da1d645df44ff84462dc227cc2e11641138e4478197110913860938ac08983115425cc29300a901360268cea896f0a7c0b744b3874a0b642118330895f02dc531449984ee1642237c3410435032620c80c888ab211422a829d00a9115622a88f480730a1463e803888ab08544ad442d8a721922154c47d0aa60aa21bfc46f09310d7e21f848718f6054a100c395038501d603a88aa833b118c302848080ab25fc42283bd08aa0ef414d82b302de0d7c21681b9077a0154422829b12ea21f44548443013e0a941bf405586be10b41de884502d232240678217040225d44c0887d1196067404f82a71292098c261400b80aa002a24cc055097111be02a85f6885b10b41dec46f077a256a0f0c1e1023d123e1d9818888df0d7c0b6895a8823128450843ed894a12845ed435f92fa104442283ed06be0e4c1ca897512d202bc22ac21511e90f06131853486bf10444bf83c104ae10b4067843f07c20d7c4c0442d908a084448a44118782256a057c0af057d0fb61e0817687d30a8c50b43c192fe095c0b383bd851a21f4460893685a310640e241bf975e27841688ba680ef02fc1568419037d01d62bc88968047008c03a8076876b0f9c65d426d883209b21b5c5fd0cd50d7e6498ab68307198435086d9056a060c2d38a72869f))) (q (ReplayFast.packedGroup 6 0x18840a0411f80da047a155c92504ca2472102c47b07cd05f622882c08293114c0a4405f88a6017a0a6c38d090e1a8c3138c4d040a0da20a2c379074d03a623182ab0909028e13988da80171a8462487a90d46189c2208c45029a028c0748c49028a16cc158817d00150b3e29c82588593115c1f5400f9986003c2df8432810315dc04042c1875e0742005c7a900160d4a15fc37909810aae41a86a28513304458383df17e10a0e17f8bf28437085445b421984360862140c2bf084909ce14b828d14ed03ee1d580fa84db1ef44e041d188f20e2200ac379002906fe0e88901051a07440df8906807300e4499426b898a20da0e8c38303a1096619d826a83a3074441181d1041a236a10dc4e1026604b455842199386278409489ba840f0a4c440420587320c9404d842c83a30a3414a811082870cf40a14095873e025426d41c385c2175a016c3cb08ea0d642c4811904b209dc01641bf837e240414a82b3022106fe0df82b3053a04420dfc1bf04222094151843f056600a413681bd88be06f2020c04119ed06fe14a8280837b0de422a41bb882e08120dac5670b561b2c366868f189a1d8a046ca0114f20c044f7407381e604f4039808c835f172c164407380e6187a0cfc33d043505fe2b6811482cb0d0c0b240a1875602820bec17d02fe0b3a0cbc41d018505d622483d282e311bc1dc415d8b120b0208bc58907fd03262b18122818303fc1ff408d82e20232039c42918b100a6014829700520a7c03940b191e2085442040738162009c01c801508fe115406480c10d5a180c1f08117126a01cc489411788be0adc2e882a311fd032649082b712ad02c60588167005102c60148297016103060da840a81632b8c14980290072005414880550162005401c802900aa0a4420586a11892065a058c43f114e29bc09289348053045c14c8117005200e400a829310f21104058840b0d46189c06440b18882254c4988271142e07e40798419054618a448786210a7d00a608b8299022e00e400a802910ee213c4328125052621ba014c039002a110401480b108161a843518c490c4e02340ba40b192a602c445140298882045c0138039002a17840cf840b0d46189c0608029190a05720cfc8a308c612c44984117822e29da0cbc8a515ba25520bac92115ba030208bc87b037503260468932804f00e44bd8027053e03240cb802700720a6408b844102ea21ba08bc40b080a31f408b40c9832e00e400a8953019221da0cbc197035e059c01c887908820f343518627033d06be0cb80390d922292013c039036a06bc01c8955004e25e20d7c1bd02ce06ba0dec0390376255406488788377005402a803908161a8c3138879033f0a3c0cf41af807206bc0dac43f12f106be01c819700c622920cbc0150981060e20c836a82eb19fc4324117822e21ba0b8c0f30dad02d62b1822880a708444244039816a0a7c01c82b300a611fc0b885ed190a04420b8c29b016904462d782ec816b1c9c01c40738546262201cc38300a601cc01c8a77053e11fc2f68c850b5d00e60888167052610f4039838302e210341c9845f09061a8c1468c4d0c4e0e4c21e80b511020d7c01c4171802a12e2088c07308fe05d4149801500aa0a3c21e840d0726117c24186a30c4e0a14148839302e2220203dc07b0d7901ce039882f002a2114149843d08be103424286a3189a074205ac5f5011a06941924073852a0a6c21e8015108a117c20684850d46189c03987ed011a207a039c293087a117c20684850d46189c41181f9056e1fca029c05300e6044405a814b842a23ea05ac29b01690446425807380a60acc21e801500e60e4c22a857714d101ce029843d002a211420685770925014e0298961016a0a5c05a829f002a014c22a81110afa1a843738073030617242a4894100a611fc2f58393002a1154206814b032e22fa0c1c2af11fa0abc15b89088297069c139807b050606fa088c053105d02d653b805380a6005405a84c11096044414f845f07261552088c29b016b212c1c18883072616f447d4053852202d421e8461081a121435086e700e60a3c02981110a56014c21e8461081a121423f885d04261a8437385c9055e1524429814b10c5014e21e8461081a014c242417186be21720a5c43702e20682088c43d08c210342818484816b118400a884507260e0c43e81c311e902062bd889a80c70ac43a04029855a1d02013c2a708c212a404081830cc61b9c62682891571005605a829f0296009c23f8029002a0e0c0318111083212a44bc41119086085447940638222005420c802708fe20b42b584890d421b9c0a581af127e018c0148958835f11cc0a5c47f022205d205ac11114ed02c62208463054a052c24280b1016a06f208bc08d1241044601380150222045c23f802912f5045e088801508c20e0c0b38116833f21040d788f0822300544528111002a009c4bd842b083210fc58c845d128d045e43c884105a223c2088c015114a10640da81bb09110306427808d112502862298219069500561c7802708fe0054014c47707f2068c2ac80cf070a067c088811707ea0fdc1d38341068600a424b80a10c1a0662050c2df0106148c19a406784c6081a00ac38f004e0054033838d0726212c0678a3b08c20e1441485490781019e00a80670142085442540a1870623ea033c015087a) (q (ReplayFast.packedGroup 6 0x1361d0844b009a0db20cec44b19d5064e0c9826d027204dc4d44193937a2bb409a8aaa832323ec2ed897a81eb041c0848898818f109c06340eb841a063206cc27104de08dc0ce40798322036444a807900cf208c033893b053a085446d406781b222540c8806700f305ac4924067839224dc20982b304e203d448e827d05560a84084857b0cca019c07586210326146c09f8079036e077c45d40f58472072449b8495127a03644118211042e03d448041c981b222540c8816b02d2249443381810cc609d415582bd127903a60c0866281b30364411819101d224f42f18c851202083414788da8017002c0e441ff80160fca0fcc00b0ce107be005859483a3002c1cb41c78016211a0e2c00b130506fe005886a837b002c45641bb801625720cec00b124506460058938831b002c47b418b801623320c4c00b1185061e00589168307002c4bb417d801621fa0b8c00b1295055e0058984829b002c4b6414b801620e2087c00b121503f600588ec81d303f40a586330c4e03a4149893a81d3002c087886712720a14074414b801624e422480f108da00743d48679126e03fc48e841d07560ffc58b83d10b1605c467940fd821e219c07e86251892052a07ecc5d12760a7407e88da8297002c49c801d0f5224dc07f813b883a1662087c00b127205b406c40c1856211a40c086eb0c66127c0ad8573018103a6162893281b3002c49282a51272208c06c893d04e2184411989370cc2199420e8449189218840ae891d020a055c34f80bd017e24b448083a30b2d036606c8925104608444808217040622ea06cc065123902b62348186814f108c1ea404f8536013c147809881470b7c4114099819e05ba039c26f00e5025604a85ad09ba2ec42d08c34812b158c1e484dd184a169c5d9407781b20374072899c80c7002c304405380a6206201cc00b049900a60058286804f11b421d4015854e0312005c2730052005403b846100c6002c1c1803911b60714100892d080e025200ac02912760a4c051400b814601dc2308063088200a400a80a7004e07fc20c881d090a0a3c00587f7021e28ec04c4077805201da031c02900c6219a04cc845038a235a005c029002a07bc0058802812b114422082d9029a08f2014c41901d2118404c80ad00c6029c09d8029004e052c57086a1037621d404a887c8297029c013806306f221a209dc06315fe1faa04cc0e908c202b404c410f88c2043a04cc0e900c600540148099147621f2014c02908c20264087c577002a0fe4067847b01fe32ec0c4838d07520b22074c015014e043c220802701e6062c074838d1162033c65d410f814e018c44140ad888212aa051c06314ed02666538063815a02641c18063042a028a056c06306a5026604c816700c609cc49240998132029c01382bf04e6018c36488948133018c1398077814e24f2031c0a7004e0de403184c10cfe018c053884b0536052a031c063030601da031c0a7004e0de4031816700ee1304364829f115d018e05785b5014e009c031840d0695018e053802700c60de44ad406380ee02bc00a80a7004e071c29c843f0a6e018c44e833b019e11ec04c81890aa60e2c12982e10c9202b40878940815f0a7c4af407780ee02bc053802702fa063421f80a7004e103420586a30d4a313431085b90b7614e40b388b1020e09644b8807d0582089409d418d86f20ef2057c0a7053e261a03bc0a712c100560c680a7004e0de448a8015031a06fc22d8862802b01dc0b38015053616ba00ac077014e059c0578461031a06fc40985d304d20054422840d0b9e0a7c40c40af815e063620c819d00ee06440b3818d08c21214220843f040d0676053802700ee0de40c88167031a06fc35086a30dce189c0fc82af10f9064623f8177014e009c0c8837908aa0a7c205843f031a06fc33f895e8323029c013818d0d421b9c1bc82af08a906360df833d00ee06340b380a7004e06fc1bc8981014e116c441418d831a029c4c3829d0b6d06360c680a7004e06fc3fa845b032106360c6816700ed06360df819d15fe06320cec0a7053e21320c6c0a70fea0fa44194183887e11840c1407780ee063444683830bb106363fe80778052063403b819d0d920e0c4688463122a0cec04a8335121a0804431419d80ee02be053891a80ef0674014818d090202bc03b8441017e02442b98c490d421064244839506760cd443e839d10e906760c684810c6e1bbc05782ad018901de03b818c815f06342408c490d4200a4053819d0882220c0dd8971015e15fa0cec0a7147e06741ca8971012a10344c0418d805206340c8c37910890636364817d9096029e053836906b206fa07acc890ab2138a053c2ed08fe05dc14f80a7087e10640c686e30d0a121401482ed0379029e0148379049209bc1af82ed08fe11540c88573005211640e883a908fa05f415480f5014e0e3466c80ad07690926176824908aa049415b424985da257a07ac45f083200a423f86a10d4a1a3c31085ff07d603d42d580ff0ac609241ea80ad05010da61768ae286bf0bb453b435384e6208a176c35305da0d66055802886a70a4465342b7856e22ba176c29305d90d2e1bc805485db06fc1c182ed067b00a415b82be866b28e426042ed91f22464106884885bf23043f842c1881a169416042d1953a355a160c45f072a102424141418c52) (ReplayFast.packedGroup 6 0x11ac31786e50c4a029443a841d01ce1b84634829312e5039e052887502d631a414988a0818f05ac45040ab946228ca033c06500cd0296049802b80562542049c16d0071019e1618944805700b40158211121900ae0158035842a00b2015c8ef020600ac44f829d054a0a544b78245125900ae6448971006a00ac4774035842a00d2015c29500ce00ac44f8093007100ae052802b12dd029601c82a702d2091443a4035805600e441e803506ee21d40638093854e262433086e704d20acc2348125093e03f40f44035904200ac41e8701012602943fc829704e200d443a40a5805620f401c807310ea03a413a40938566045a015c2b3012602944b2802b113d029604980391076227c0c78211128a24341638661042e262c462831100cd024e01c8169054e21d408780ab014a09c41eb84c3012502ae43a80ab052a039a08bc49508a9043e01c829d0372243410588ee81d701342c240c782d21fe2039c169007100ae039803901d6040433080c70056262c4a8402b822e02fc04885730aee00ac22a40c7821e031c482410f81d6043c08b811b123e0a54472411b842e019c18882951165045e40482951041043e01c81010cc2043c4c5882a821f00e407581010cc2262c4728039020218941428103853621d2080c4690562312437387a90b9a2bac07ec0ff0ae60ffc22a40eb81d607fc0a58527128a04040a581e3040603f2075c0eb0c6e1bbc23482b115d617342608573005503ae07580388203084c0c440eb8f5203fc00e813b0981039e1538445142e019a049c875088e259c14c8927053a02942c04035854e0ad433086e702f211a4624851903d2198c626862718ba0c9462a839909be159401a80e70206040404985750a660dfa064c43108690296052825a818f0acc0db408988ce041c209826f036901ce032894480c7104c1fc80ff00e500e601c8171018e06f408280eb021e097c10e81ef022e055c2f081c50b62018c0fd869b030d018e08781ef01d6045c0ab85e1038a02240be821f0db219ac0648062822f00e40b880c700ca06f2044c03902e2031c0de808900ca055a044c1ef01d6022408740c783de031c08780eb02ce05f4044c0f3007205c412f821d0bc202240e240398072095a031c443014100e60638039005a06ec03180cf819e031e0c08167018d04461378078818f07e40164039805a00e42f080c681d705dc01685790071032603c85ed005a059c0de85e704de07141bc805508ce041c20981b50ae6068c0c3829b01d5031e01680390bda08dc03c81c511820a440be408d811a0324063811713e1032e135824a817707142f18986804f112c19d8026814b078c08d80a5013a21ca005c00b01760444065823103ee0ec420e8ad8822302ec23b8165071502ee005802b029a157423b841d018604641d5816b02be0e1425280bb11b21b1c1048111052a0a74135414d8172014458b411b992a029206ac449033500a6585811b15a9002e005829f0016059c014802c801700b406a85b5029a0af4005414d82fa043c0a680d5116a18a432a85670451053606a810f118206fa06ac0d50676167c0e240d5830600b411b83450072066405b8c9502fa05dc15d818d045e18a431081c500f203cc13784c7144a053410984db03160eac2cf8453083e03542a2418d8332063206ac34104fe0354028852083330a740e24181805a00e415c8176821f08dc03c40fd81fa083408740cf87f2033c0d1824f0331045e06482fd1415032604680c706260bec4f940c7862e0c54141408d811a29e418c830317cd031606281ad03da1232062c1ad018a0c2c17989f2818b27a417f8bc2814302844aa828d0142255421580a112aa060c03c816d118221e2050c183015621e405089750c22320a050c0ab10f2060c050897b02d222940588911053e09c44bc82330cc2195c22e81a3128e15cc0828243018e032403c40b1842200b2050c0ab10f2060c641802d042201944888947042e080c4634013889a10741d580a1002502ae058829d12f2028e4608122805b071c08b87fd02d620bc13880a310960a9c15a86610dce031442283791082028c42581c7022e1ff4016884902d620bc153829902d201e418d87f08147071c016884905260a7402b8110805b077c41781170ffa071c0b487f10146080441480ab108a00b40c0884b0cc609d2055c1c7022e1ff40b487f103be20bc24a884b01460a5440683711082077c41781c7022e1ff413881690fe202ac14582a3102d08060e381170ffa077c41781690fe209c405182a104020a2c420420186e20a5440641df822e081c3fe4117822e080442281df024a20ba100c201105e077e08b81df1092071c0b682de844b178c6604201838e11ac0ef8849022e0a9413482251052262433083ab083a1324425858907fe03fc1004225822e077c4248269020a08062b380c683bf0a4c0aa84b6822f01e408b81de82470a5403c4117838e045c42586c9108a11ac13882330cc20eac20e84c8822f048c2b18079038e08043f8816d105e09c408b80c70ada2122063c23303d2031c3314117838e03fc08281071052045c4224201840201e2091c07903be01e40e384fd0fe218440918844840f05ac0e3420189fa077e146882e8393055426b41b7907624341088950828303cc0a08c5c815b10841d180ac82b711a4158858702b5)))) (q (q (ReplayFast.packedGroup 6 0xe400281d709de27b45e3852302ee13bc018800507d900f65ac849b1801001601881690a4600140ab801d006207340eb84f109d612fc0d3817917122d3424d863b0cd206c45fb8bfb06f62a640ca833f0472142c6738bf8800b00c40e681d709e213ac25f81a7000a271c4e989f5038a126a002c031039a075c291814b000a02ac4eb805b0289001601e803103ae13c431d8005139605a62508038800b00c40eb84eb0a4613540d3835d09360d240f18a0d132a00140a2c14508490016024846d06ae0012055c1a70a46075c018814b007a19a4286833f00d205cc665805907b602ac212846d02d2268c1ba800482d30dcc00240ab82d2268201ec031039a075c27884eb09da148c0d381d1007a02ac0fc89f913b2285424e849119be18ec4d2866902e60dec50d41d1936226b44d589b700d200fc24e84910c762664334817306f626e2055c0ab006207340eb84f109d612fc0d389c713a627d401d81c58c7619a435d818313ee0dec4cf8195067e08e428589fb19ce27f20c1c53303ea141c2a640ab807a00c40e681d709e213540d380ab05ae19b433a86690bf600ec4e280690a1a0cfc0b9899b06f62732055c523029600c41a283a7015600c40eb84f10942272a055c3450062148c1d3814b039a075c27884eb034e00ec31d866900b605e44eb81e700d205cc055816986f6283a02dc4a100610166034831c806307340eb81ed09e213bc2758523034e000401881c5093a18ec3348ccb00b608040d3852309de07b40eb81cd09e200040ff818309da05a401884eb038a127431d86691996016c31f867302ae2b1c02c831e80b727945c28bbf00b619f411c81e907b6171c2bd81d0840307fc0c184f103da075c00084eb09da280c50289b303ce089c054805980b200e20ffc1ed03ae13bc29181c7838e2f244f28177177d071e0e3801d02ae2f920e3c9ef029627fa0c1c03909e207b400081a703ae13bc018852309d6071424e863b0cd207340e389e5170a2efc0d8835503062a54236837d0009071e27881ed0002069c0eb84ef0062148c27581c5093a18fc33984d500b20b5a0e2c2011799060e0e28bce815726844eb89cb0c2a27c202cc4f103da00042918183068a07340eb84eb034e08041a881ff0156127405b863b053e19a41f8807d13de275402c816d0b6d02ae14d852303da075c278800109d60d14100835103fe13b42778169052a02ac0e38078840f01f401641c7838e089c0ab89b284032fa40ab8a0283ff26440ab8a5482f305e44fa814b141907ee2ef8a8683f32d540ab89ce83db148c0f6818d8142063401641ed89d613bc1c68cfa83d30bbc28689d502ae2e120e3cac7044e2fb20e2c15703122faa0ddc1bb027605ac4f641bb93fa06245e3416982d22fb4502815717a1065e50c8c0102ae2f820bcc01d02ae2fd2018c001006200fc4f2416982d22f140b589ea82d306240e3416382fa01f409f412b811a12940ef812b02ee05e461341419412055c5f8412b93fa2fc45fe84a102562fea08cc4510441040e50f83fc819f2e8c0718a4c8147028c10b81bb038a033c23880a303d2040c0a08119032d050614a845502fa085c0f6814100f1040e08180cf0b6a32240b140cf838a028c10b829d12bd028e05181c5053a233a051c10303d2033c0e281690146214a0f6c16910e107a60e281030536145c0b741e1913a085c44441df9422284c0b889fc83a32f4c5f78157140d071e4fc813b1409025e2368547012e3372081c58d020507160e282170426239a0e2c21b117d043e286810e837f11ac36e41bd8192133a0dbc14f0155066e66b819a836b1b2402a41ad80222a740f0407b882601ea0d1c11b1111040e45f81030059066e17881d083330bc4666419385e20baa00ec30f0039063e186801c831b0e4400e418b883600720c4c30b0039061e184801c83070b3400e4181862a00720bec40f003905e6182801c82ef0c0c00e4171860200720b5c2ff0039059e17e801c82cb0bec00e415785f200720a6c2f70039052e17a801c82770bcc00e412d85ce0072095c31900390496189801c8237147400e40e788a6039a074c0110a890386183801c81bf160c438407d80fa007206bc4490071034e06b80e8803f007c060c0c11501007e06980e501be007a069c0e1026e034a070c9b301c6263206bc0d70325034e4c98a82814b034c05280e11441040e10b8102821f01a411a4103841e241a07ec41304e204fa074c1930aa204ac09789ae81cf15a42a740db9516036c0958135137d036e5668aad025e26ca059c0b30672007206bc129026204b44da40c5889a00e2061c2a50d7d030607280df1495029606d80d7131d01fe03f801c811b0cdc046801c80570ccc062801d80560a4c00e80a510ea030445a896e81830a344964067878e00e200ec2930072031c03385e301ce227c00e897080cf031c44f80c100ce18946248c8500aa216c48640c18072019c65b844903b20eac1b9841480cf25c406380c301ce00741468890803b030c3128c490c4e00e40528875003a0304033892881cf25cc06380c30c4e24bc03388a0818f05ac01c40c3818618a431080e70526031a073c62f0dca02946348874818f00e4052887512d6104c21c8107018d030e01c86290caa039c4a2846b043e029443a82290ac6112420e83ab04fe030a073c039044a) (q (ReplayFast.packedGroup 6 0x4820ffc1ff17f5038604b80e0828305040b7418f83fe2fec0c78bc683ff08240ff8bda84433014610816b1439087e034816e83b30eb42ae8174829b07640a6421d9aae022a0c4c0ab1411061e5838187161902a60c480a8829b02ac0a64189843a062457841f983f22bf210ec18702762bea0c4c189015104ce0c0816d0265084e0ab838083b302ac109813b030e2ff20a6c1d9029a305210bc0ab042d086e4cb802c842f05a410b8179011e05461038a131412059c0a8421782f214b2109c1d9178e059c5ee414d829a2fc2108c12b026a33aa107cc530075082e1d9802682a32ff40a889fc83f730045f0814b185507e657b813b160d071e0ab81328313059c57a40e18302035c2cd403981c200e20b9c6770375012e0e3804b038e05cc4f3813b13e105ce0e3816b03122f02092c05b02e50386070812503f103860fd816501c22f0a0fdc1fb179508061008209031f063c5fe4209829a052c6134201978e07440ffc17117b907ee0a58be683f300e40b8818f177d07d60958c6a83e7060402283fa83e30eac0f7403980722f245e0816717ad00e601c8be5029a301a01cc13b030e2fca018c031007105ce0b98038837b06f401c41ef845600e20dfc1bf007107b6326803883d7104401c4101820200e2075c0eb007105d60ba803883d3132c01c40c9819200e206ac0d50071009e0138038809b013401c40ad815a00e20f3c2250071004e0098038814f029c01c41db858a00e202bc057007107662c7803883a30fb401c41cd869e00e20dcc1b90071072e1ff8038838b07cc01c41bb8b0a00e20dbc401007106c60ec80388043008401c41ab885e00e20d2c36f007106762a5803883372c5c01c4197870e00e20c9c36d0071060e69f8038830311ac01c4179884600e20b6c4210071055e2368038828b177c01c414188e200e209cc5e3007104de1d28038826b0e8401c4133894e00e2098c44f007104ae225803880c31414030410589ea00e206cc3a3007102e60ed80b90d3a270a05cc135025e2ac2055c4a3007102a65798af9029a2c0204bc41d0071022e646803880ff00e4046838d025501f62598038800b14b4002852480e31c2c0c540698bca00e2030c19b0325014e0298211123101666178c0302e230da025c18102ca03844f140458a5a0014297403783760502017cba1005e27f409c813300722fec56584a1078a06ec5f8402f9742012c01b8bfb005e2b2c0948afd00da331c6ab8045008e295c5ac8bc709d20b5431f8673007212845f8834d028900be5d0803717f6023c0218da7078a19dc00b806f178e2a6c1748b8b14ae2e8401c805909422ff45f881d5069a00bc5ac405980b200e40c3848a80b32e841658bfb015600de09b8131159600dc57e404b834e01fc04789fc809307c4002852c807b04140c58070806310841b7401d8a5a0d1c002c4eb006200f4024801d000a00e42508bb70b4e30aa018c03d009200742788005006200e41d0852300720a4c146828f094206940c584ff175d00f6024801d09da00e429184a1031630ba018c04b0a46012400e84f109de13ac27681a700622f8461f8b7d007e072c31d8669007a2a9c1bd8197180230ec0e783b7172d00f60d381971802073c5cb850d067d00c6024801d0096036429184ef006200f40458049003a012c06c84ed0a4613bc27881a7039e01a402c80610936124431d8669032a06ac11c8c050172171a034c179036101665ac814b00f900f60458049003a012c06c83a10a4613ac27881a701420d4401e863b0cd21aec02c837b00d2073c1ec8a49030629b2034c523003a0124277804b0062036201ec03d0936055c5468a4507b2274202cc01d09e2148c0d38a9b151a055c24d89a70c76073c6658a8f00d206ac02c8aa88117012c00e84ef09da2f8c02480390b4e0fb202cc4bb097e19f41dd805880fb12845b8404b8a46012400e800509e213bc2758b9b176e2ce40d3849b0c761aec02581cf13c2055c5d0404b9706060c5dc837b0389012600e800503da2e9c278800503da00742768b1f09de2f542758c1d00920674543800100fa07340d2804b096a298a03ec2950221012e0e684ae809307bc00ec039094600e4252801d007213b4275800503da13c427785230092012c0ce81fb07e22e9460c85a71811012e27684eb09de00e40ce844907aa0f3c5ad8d2b0b3901260ce80010096078c0f58ba31792303411183d50152022c0248d2b029e025a025c19d000202e4260807d02fa30245e489ff039a1f6c52c401d83ce012c00281ed09de13ac29184a5174a2f342518c09026204dc00e8b03159e00dc501404b8096128c0f3404b83ce12940f381d1000a07b427884ef09d613b429184d5034e00040ce81e90bd207ac5e48c0d007e072c31f867307aa05140b6808b036e012c695809683d705f405c84c083d313ac27781e7033a13c40f6800103a213b414f829d016e07a45e481cd14b107a605b81e9039a169c5e841e98b4e29820e8c1d103cf179c14985ea83a300140f684ef0a4612945cc8ba302962e720e6c35103d623c20a0c14117a907165d08b83167212445494031815600c20d8c4a1172105e60a58b8a80631284018417389422eba008c011198d051601f82d6815702ac0bb801d178d02ae4fe814b13d900c620883ed02ae2fea002c0050062016e2528038800b) (ReplayFast.packedGroup 6 0x188409f80ff06f20004055818d01c202b204ec1eb1411015630880ae804b0a7c14e885c800f04bc0a38155004a05bc05d8147000e04e40338097027208940b08293026a055426080eb018a041c67780a8800f05540a380bb000e02741bc805501d61b2429c8363130d001e19d812b00d2019c0008007018b06b4087409d8176027447d81db052623e205dc147016e00cc04f80a08067062c0c6803314ce016c52c4033815605a45314025825e03140e480250676140401282cf013600cc0af8363017500ce012814702aa060402a81ad006500960ae80a1013e051c05b84bd02be064453580250175057e01481b482bb04e4010410982da0364084813903ce1abc0de4157940205460b48a0a818b03140a3815502f2087c0d2412f828e0554147816e821f019c0c9808b07660542066c1bb019a043a086c1b702be043208ec2a104c604ba017cd0f023a0b6c017829f0bd1010e0ab804282a3055c123414f82ae07d2016c163005901ee03d802c8207055c08140cf819e00b20a5c1e10059028e051802c81bf037c016401f803e00b2012c025005901de03b802c8183030401640a5814a00b20a4c1570b250506106802c8277055c2a9412f87c600b2096c1571b1d04a6521802c824f055c1ad4115850a00b204ec09d005902fe05f802c813f027c01640e581ca00b2073c069004101460ab80c5075610ec04b8343073a134408a81d903ee01440734115873a31bc0054013828a004a01cc5dd19de00e207dc2d9026e045407d819f037d01260ab81790092123c0ff412182f2077208ec3ab012e331c0f9807e817302e40c0410d81b207f2084c11d03d9017e02f8066820b035c0ae40c985b2032207dc16d0a6900e6197803881eb05b408240bb80d202ea071c09701f5037604b81f081b7035c1e740b9826e052202fc13500bd000e2bb8002815b02e402d80da811b016c0f5405981b20162042c0ab13fd01f64a6853b11c100ce083803280c3130407a806080d705e400040618b2204840358061005901ae090859101b2062c0b48b0880c32c1407180dd14ea01045164059835e0e12021c0d70756021201fc04703fd00ee0f4802c806f05e40f882db005f035c1ce86b9092d00a615880ac800b05e41b240038826303a000c0050002000c0b4818e800b00040b48005011e075c017818b005100be002808f03aa010c33b8cf90002000c002816903162fec0e88b7117222a8430a849103c607940fd820114cd000600180050066023c0d3803703aa073c0eb80591b4e01ac000802f007500066d3806b17e22f540008b8f153e18540f181e5029e298a017c02f178e2e1c54b850d04761b54083808c805f04ec5ac8b8b005e2a6c274803f04760d140ca8b1d0c890166002808f006e075c00180330a3e00ec0948acb02762b1201dcba102762e6a01bc0030281005e13382711281000e02c8005002e12b4023808f010e19dc037800303ae00ec01b83c5021900ee002804709ee01841724037806e2d645658b8b1536300c01d8bfc806f00dc0b38a9f15a62e3c60f80010077083c0d94037986e2a8c5c98b7915ae00ec28684028007005c0d88037000a011c043806f0cee016400b84ad0066000c08683c30982147c084810700fa29c45658abd025a1b5203ec12917422ef403e8b82821b00140238677002e07b201bc005008e005c01b80e107360f1401784c102fa088c144406182e6001201bc03700090166002810d006f011c0b9401782d2001413d80470066023c04381a7002e01bc09a80e10736043417284c102fa042427b8c2b17f62e445b8867d00b2191431e81850076299c1748ad4800b01840b480050a360542002c061006600dc50980050a2614444ed89fd04420f9411f8217034e0232002c037000a284a01bc061024e00dc1e285a8824f00dc0b5806100660f140938aca80c30184019814b025e077a0a5c207142101860308599098205f41088045186101860198bfb025e27f2019c033160e04d40198b0701b200cc583821500c22c340b88afc80c300cc58380610656136457b81651616052c57e4165806605a4583406180662c1c0b48033160e03644e18b0b02ee2bf2019c22700662bdc02e8afd02ca082c585405d82f2019a019c03305960e340fc4033843a04ac1a2818705960e3411489c300662bf402e8b110a1e055c67d833b004e13ac32181d30ae2157c58a8b130a1213940e08d430331017602e821d068a03940304229843a061c1968066819305e40648c86830f0e340108186844f008411389c302d62bf2113c021071a2bf40fc816709b22c3210ec021031908560b48b0a84230f941ee8b0a83d323ec10a8960830306040b681e8803b00740e2420186c21f6a0ffc14102d2050402d81ff00b608020a7c14f05a105ee1d781ee829b15740c14141829a00e2087c677008e0872046c10f0cf901f6107867c809b05040f4404b974602ac5d3402b834e07140258211156a00aa025c04b015606ec0d3817b026a07140d3808d09de143c03e85288097069c115402b837604d40958cd90a8600aa020c2270126012c14780408097071402683670056143c02580ab04520012025c331009508ae10b8066809b024c147804c8453055c11381e906760c8c2eb864309d60a4c1478540844f024c14780b6844b011400e85a28447059c6134209818e))) (q (ReplayFast.packedGroup 6 0x6ac0a681830ac2049a003c007040e062c00180c70022002415d800f0029004e00180c7002200040048013002e04e4055800b00e204a200bc00101920072009c04100050046008828f0005004600180d7002209e415d8217038e0e3406c80070006031c004818b040e14b40d181568023000c063800101260024008809702d202ac10d81ad0431004600180c700020024008805b0a790046000800901a6000c049801f016e06b41d5812d01b9003e13388988003004400180010576016c08880090006030402080768003000c0638021001e005c00980e90001005e0498002801f004c0108003001e0f1406381ff008a0894011800a8027008404b800f840e062c50880098012003c00180d702f2004c053801b02ea2aec0cd8327038e0aec04a85f90425004e007817901ae000c009800f02f20024001832101b60ebc049828d107d0026008800f003205b4004800301ae010c1d58149002e020c0f7802500d20064007816d0006002406b80170a6203d2012c00f000604cc049854502050066004800f0006004400c815d0195006600780e70005005e1908cf300d2071a008c28d0005002600780d9000600240d580110016005c007817901ae071c15d8254802f003c0bc80d70006002408f84f302f60c84009c2b9038d00461ce800f8012000c070800f001604e40d582250b8e07fc023817314f9003e00480e10022023c001827904a2023c03781cf007e021a005c061000e020403a4009818e000e0178073000600bc0078c8901bd000e007800b10e2000c00780350049000e005802900060634103818b001e17a400080ff0012038422a8013004e03f2009c02d001701cc0174003805e01cc009800f003221c40bc80d9001e09c422a8413005200bc441800b0cfe00ac00180790932005a00cc019005d00a60178073005e003c014402f800e2274003800f10a200d414d888a805b003c438401593be02ac4f0400b854e06340168015001500b6138800f0dda188406f80e50be500ae092804a801711540b680590132002c2e5810c805306e406f40278c3e1b9c00a8882800b04dc0024017800e028c0a5400980120272009c5e90041003e014814702de004c00b80791182003c0518a2b00a5003e00b807901e6009c0098271053a003c0508445016200d41f788d100ae00ea007c179028e04dc026819d001e026c2c082a70075003e16c813702f2003a00bc2990052051c0b780270026005c2f4805d0142111404f80b1006a0f5c48d88fb009e028a00bc029028e05bc013801304e20af422a841302f2051c01a80a304ee005c5d78121052a016c05b80ce805300a401580a1022a18bc372802d05322534266829500f900b6009802b023a0282015c029028e05bc0138179002609c402682d90056221c33186650c4e18842ff802d09820eac05c81bf01c6053c27c81430bd100b627381a901e2158c053402b804e051c0bc804d024200a4009894d028a05fc08b894e8053009c0bc8013028e01e44608029026e013416c802d129a05144a7802b092a22f407d84c0805b0a8412e85810cc6026c32980b5023100a600980791182028408a86270cc600d413288e1053a2532013c1470052026c04f80a10116009c0b740298052081c0c58147005a00e400e816f019a01fa016c02d005d00a6103818b028e04d4050809f02d204d40194013828e004c0c582070052028404f8031006e00e60c68a590ab627fa01bc0310052028404f8013040e062c0a3803380b6299c2ad8a10806300a4050809f002600be0b4818d040e051c0c4855b006500a60098029005b007410581fe8053001c009889d026a007406680b3004f0b8c10281ba802700840038179113a004c09082d900be257a009c007113a028400984c1004e257c0a2896108ca15dc01480790482189437382af00c6241a014c0270532257a013c0a1118201e41b8829511cd004e05081150c5e1b94009895f02a6230401e4013800e227400980198b8a014200bc29511f100260468084800f001c00480170032220c014818b040e00b4032852b0406009c431402d90a6023c296802b023605440c68a00804f02fc0488573004e03fc0e54027840e062c0ad826f00f20a540a0885c8033005c2698155039a04e40d581e70212218c0c58001017e0fd400c8aa0802f134c26086c911060a4c0d588810ae6022414680788013024c004802f0982119c3088413020e1b244b08031006e18d431086930bfe009c00b80ed005a04f40d4810b02f203c42b183a902e9009e26085b500aa028409a833b004e012409d83a905360fac2b981c504c200e40e140558886054c335803d8246239a01bc0310c221b244b0815910b602f448385590536065c4738153014100c630886c912c2041c36c86df1892188427d815910b601ec4a080bd120e22fc2ac81a0805f0de404b80a1088600bc07880f900f20ca4077866b12821b64082810112c100be1bc80a10886025c0cd8563005e00c436c86df020218844b08037020a081c01e80ec8063066c2b183790142110c2dc402f84e229ec1194009812604c40aa805508aa02bc13880a901b200c41ce80d509b60d0c00480dd05ba00ba004c2d301f203dc116800901a201b4052402f822600ba054c093040e062c05782710186081c0c580af04e20a9402a845501e20a5c03c89890cca) (q (ReplayFast.packedGroup 2 0x400581ab03b2060a002c00100120014055800d000e0862006c0050006004404b8208800b00140008009003e001e002800300120aec10d40058006031c008800101260024002800d01ae001c06982bb038d001e00180c701260014008800d015601aa002c0130006031c00880010012001400381b10016) (ReplayFast.packedGroup 1 0x1000e03740cd84f7000a05a402d8003018e004403380d905ca343c2cc4007800a05a400180c70022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23383 : (runProg 6 (evenMask 217) (s23383,get4 s23383 0) p23383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h60 h64 h72 h76 h80 h94 h99 h103 h106 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4799 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z6857,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,⟨(R Z2239 u99 99),(R (R Z7790 u64 64) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3337⟩,⟨⟨Z164,(R (R Z5188 u56 56) u120 120),Z164,Z164⟩,⟨(R (R Z1464 u76 76) u124 124),Z7088,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R Z2456 u64 64),Z3651⟩,⟨⟨(R u12 Z513 12),(R (R Z5517 u56 56) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1826,Z7371,Z1826,Z1826⟩,(R u49 Z2578 49),(R Z4009 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5859 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R Z7565 u64 64),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,Z3037,Z4451⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4828 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1321,Z6890,Z1321,Z1321⟩,⟨Z2273,(R Z7817 u64 64),Z2273,Z2273⟩,Z3434⟩,⟨⟨Z263,Z5275,Z263,Z263⟩,⟨(R u29 Z1554 29),(R Z7157 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u80 Z2479 80),Z3758⟩,⟨⟨(R Z561 u76 76),Z5599,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1857,Z7495,Z1857,Z1857⟩,Z2664,Z4135⟩,⟨⟨Z985,Z6741,Z985,Z985⟩,⟨(R u103 Z2058 103),(R (R Z7704 u64 64) u99 99),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u60 Z3062 60),Z4547⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4872 u56 56) u72 72) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1381,Z6956,Z1381,Z1381⟩,⟨(R u45 Z2333 45),(R Z7848 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3496⟩,⟨⟨Z321,Z5376,Z321,Z321⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7247 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2509 113),Z3825⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5659 u56 56) u120 120),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7525,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2782 u120 120),Z4216⟩,⟨⟨(R u24 Z1007 24),Z6772,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u106 Z2175 106),(R Z7734 u99 99),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3196,(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5106,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u60 Z1417 60),Z7013,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u45 Z2385 45),Z3614⟩,⟨⟨Z366,(R (R Z5450 u56 56) u120 120),Z366,Z366⟩,⟨(R u106 Z1755 106),Z7310,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2528 49),Z3877⟩,⟨⟨(R u80 Z757 80),(R (R Z5749 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1966,Z7542,Z1966,Z1966⟩,(R u113 Z2933 113),Z4348⟩,⟨⟨(R Z1041 u88 88),(R Z6838 u64 64),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2203,(R Z7762 u64 64),Z2203,Z2203⟩,Z3294,(R (R Z4715 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4803 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1200 u85 85) u95 95),(R Z6862 u64 64),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨Z2247,Z7798,Z2247,Z2247⟩,Z3352⟩,⟨⟨(R Z190 u72 72),(R (R Z5204 u56 56) u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1476 29),Z7092,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R Z2460 u16 16) u64 64),Z3689⟩,⟨⟨(R u12 Z522 12),Z5540,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1830,Z7381,Z1830,Z1830⟩,(R u49 Z2589 49),(R Z4027 u72 72)⟩,⟨⟨Z908,Z6377,Z908,Z908⟩,⟨(R u103 (R Z2028 u99 99) 103),(R Z7598 u99 99),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,Z3044,Z4467⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1330 u30 30),Z6912,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2298 45),Z7825,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3454⟩,⟨⟨Z270,(R (R Z5299 u56 56) u120 120),Z270,Z270⟩,⟨(R u29 Z1565 29),(R Z7172 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2490 49),Z3762⟩,⟨⟨(R u12 Z568 12),Z5611,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1862,Z7512,Z1862,Z1862⟩,(R Z2677 u120 120),Z4155⟩,⟨⟨(R u24 Z990 24),Z6748,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2083,Z7712,Z2083,Z2083⟩,(R u60 Z3072 60),Z4565⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1394,(R Z6970 u64 64),Z1394,Z1394⟩,(R u109 (R u106 Z2356 106) 109),Z3505⟩,⟨⟨(R Z325 u39 39),Z5403,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7258 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2515 113),Z3856⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5694 u56 56) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1935,(R Z7530 u64 64),Z1935,Z1935⟩,Z2787,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1019,Z6798,Z1019,Z1019⟩,⟨(R u106 Z2179 106),Z7741,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R Z3232 u64 64),Z4620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5132,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u12 Z1425 12),Z7029,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u45 Z2398 45),Z3619⟩,⟨⟨(R u1 Z408 1),Z5463,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1787 u39 39),Z7314,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u49 Z2532 49),Z3881⟩,⟨⟨(R u80 Z807 80),(R (R Z5775 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1971,Z7546,Z1971,Z1971⟩,(R u106 Z2978 106),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u24 Z1111 24),Z6842,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2211,(R Z7771 u99 99),Z2211,Z2211⟩,(R (R Z3312 u120 120) u124 124),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4814 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1209 24),(R Z6868 u64 64),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u12 Z2251 12),(R Z7802 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3373⟩,⟨⟨Z194,Z5237,Z194,Z194⟩,⟨(R u94 (R u93 Z1529 93) 94),Z7120,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u80 Z2470 80),Z3718⟩,⟨⟨Z551,(R (R Z5555 u56 56) u120 120),Z551,Z551⟩,⟨Z1834,(R Z7394 u64 64),Z1834,Z1834⟩,(R u113 Z2603 113),(R (R (R Z4035 u56 56) u72 72) u120 120)⟩,⟨⟨Z933,Z6723,Z933,Z933⟩,⟨Z2043,(R Z7617 u64 64),Z2043,Z2043⟩,(R Z3048 u124 124),Z4516⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4857 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1349,Z6948,Z1349,Z1349⟩,⟨(R u109 Z2314 109),(R Z7832 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3460⟩,⟨⟨(R Z294 u72 72),(R (R Z5309 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1569 29),(R Z7187 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2494 49),Z3793⟩,⟨⟨(R u12 Z575 12),Z5619,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R Z1866 u99 99),Z7516,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2681,(R (R Z4175 u56 56) u120 120)⟩,⟨⟨(R u24 Z995 24),(R Z6755 u99 99),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z2122 109),Z7720,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u45 (R u29 Z3115 29) 45),Z4584⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5069 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1407 u89 89) u95 95),Z6994,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u109 (R u106 Z2360 106) 109),Z3550⟩,⟨⟨(R Z347 u72 72),(R (R Z5427 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1734 u42 42),Z7269,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u113 Z2519 113),Z3861⟩,⟨⟨(R u94 (R u80 Z711 80) 94),(R (R Z5713 u56 56) u120 120),(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨Z1943,(R Z7534 u99 99),Z1943,Z1943⟩,(R u103 Z2827 103),Z4252⟩,⟨⟨Z1029,(R Z6805 u64 64),Z1029,Z1029⟩,⟨(R u106 Z2184 106),Z7745,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3237,Z4687⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5144 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z7052 u64 64),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,(R u109 Z2412 109),Z3635⟩,⟨⟨Z459,(R (R Z5477 u56 56) u120 120),Z459,Z459⟩,⟨Z1818,(R Z7353 u99 99),Z1818,Z1818⟩,(R u113 Z2552 113),Z3886⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5785 u56 56) u120 120),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1976,(R Z7551 u64 64),Z1976,Z1976⟩,(R Z2994 u124 124),Z4384⟩,⟨⟨(R u24 Z1151 24),(R Z6849 u99 99),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2221,(R (R Z7775 u64 64) u99 99),Z2221,Z2221⟩,Z3319,(R (R (R Z4764 u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4824 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u24 Z1224 24) u56 56),(R Z6877 u64 64),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7809,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3384⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z5254 u56 56) u120 120),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z7138 u99 99),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u80 Z2474 80),Z3733⟩,⟨⟨Z557,(R (R Z5582 u56 56) u120 120),Z557,Z557⟩,⟨Z1838,Z7491,Z1838,Z1838⟩,(R u113 Z2616 113),(R Z4044 u72 72)⟩,⟨⟨Z960,Z6731,Z960,Z960⟩,⟨(R (R Z2053 u39 39) u56 56),Z7689,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u60 Z3055 60),(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4863 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z6952,Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z7844,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨Z298,(R (R Z5336 u56 56) u120 120),Z298,Z298⟩,⟨(R u94 (R u80 Z1648 80) 94),Z7207,(R u94 (R u80 Z1648 80) 94),(R u94 (R u80 Z1648 80) 94)⟩,(R u49 Z2505 49),Z3816⟩,⟨⟨(R u12 Z585 12),(R (R Z5643 u56 56) u120 120),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1870,(R Z7521 u64 64),Z1870,Z1870⟩,Z2734,Z4188⟩,⟨⟨(R u24 Z1000 24),Z6760,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u106 Z2170 106),(R Z7729 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R (R Z3181 u30 30) u64 64),Z4600⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5092,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1412 u89 89) u95 95),Z7009,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u109 Z2364 109),Z3575⟩,⟨⟨(R u24 Z359 24),Z5438,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u106 Z1749 106),Z7285,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2524 49),Z3873⟩,⟨⟨(R Z746 u16 16),Z5724,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1956,(R (R Z7538 u64 64) u99 99),Z1956,Z1956⟩,(R u103 Z2833 103),Z4296⟩,⟨⟨(R Z1036 u88 88),Z6815,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u106 Z2188 106),Z7749,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R Z3260 u95 95) u125 125),(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5161 u56 56) u120 120),Z141,Z141⟩,⟨Z1444,Z7084,Z1444,Z1444⟩,(R u109 (R u103 Z2422 103) 109),Z3644⟩,⟨⟨(R u106 Z504 106),(R (R Z5504 u56 56) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1822,(R Z7362 u99 99),Z1822,Z1822⟩,(R u113 Z2557 113),(R Z3998 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5812 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2012 103),(R Z7556 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u60 Z3006 60),Z4426⟩,⟨⟨(R u24 Z1158 24),(R Z6853 u99 99),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2234,(R Z7780 u99 99),Z2234,Z2234⟩,Z3327,(R Z4774 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4800 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),Z6858,(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,⟨(R Z2240 u99 99),(R (R Z7795 u64 64) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3339⟩,⟨⟨Z183,(R (R Z5189 u56 56) u120 120),Z183,Z183⟩,⟨(R (R Z1465 u76 76) u124 124),Z7089,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R Z2457 u16 16),Z3656⟩,⟨⟨(R u12 Z517 12),(R (R Z5528 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1827,Z7372,Z1827,Z1827⟩,(R u49 Z2579 49),(R Z4012 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5864 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z7587 u64 64),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,Z3038,Z4452⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1322,Z6903,Z1322,Z1322⟩,⟨(R u106 Z2279 106),Z7820,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3439⟩,⟨⟨Z264,Z5279,Z264,Z264⟩,⟨(R u29 Z1555 29),(R Z7162 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u80 Z2480 80),Z3759⟩,⟨⟨(R Z562 u76 76),Z5603,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1858,Z7498,Z1858,Z1858⟩,Z2670,Z4147⟩,⟨⟨Z986,Z6744,Z986,Z986⟩,⟨(R u103 Z2061 103),Z7705,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u60 Z3066 60),Z4551⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4875 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,Z6957,Z1383,Z1383⟩,(R u45 Z2337 45),Z3498⟩,⟨⟨(R Z322 u39 39),Z5377,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2510 113),Z3830⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5661,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7527,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2783 u120 120),Z4220⟩,⟨⟨(R u24 Z1008 24),(R Z6778 u64 64),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u106 Z2176 106),(R Z7735 u99 99),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u94 Z3199 94),Z4615⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5111 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u12 Z1419 12),(R Z7015 u64 64),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u45 Z2386 45),Z3615⟩,⟨⟨(R u24 Z369 24),Z5452,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u106 Z1756 106),(R Z7311 u99 99),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u49 Z2529 49),Z3878⟩,⟨⟨(R u80 Z759 80),Z5752,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1967,Z7543,Z1967,Z1967⟩,Z2946,Z4350⟩,⟨⟨Z1095,(R Z6839 u99 99),Z1095,Z1095⟩,⟨Z2206,(R Z7767 u64 64),Z2206,Z2206⟩,Z3300,(R (R Z4716 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4804 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1203 24),Z6863,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u60 Z2248 60),Z7799,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3357⟩,⟨⟨(R Z191 u76 76),(R (R Z5218 u56 56) u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u29 Z1483 29) u30 30),Z7093,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R (R Z2461 u16 16) u64 64),Z3690⟩,⟨⟨Z531,Z5546,Z531,Z531⟩,⟨Z1831,(R Z7382 u64 64),Z1831,Z1831⟩,(R u49 Z2590 49),(R Z4028 u72 72)⟩,⟨⟨Z920,Z6379,Z920,Z920⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z7604 u64 64) u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z3045,Z4471⟩⟩,⟨⟨⟨Z35,(R Z4849 u72 72),Z35,Z35⟩,⟨(R u94 Z1345 94),Z6918,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u45 Z2303 45),(R Z7826 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3455⟩,⟨⟨Z282,Z5302,Z282,Z282⟩,⟨(R u29 Z1566 29),Z7177,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2491 49),Z3763⟩,⟨⟨(R u12 Z569 12),Z5612,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1863,(R Z7513 u99 99),Z1863,Z1863⟩,(R Z2678 u124 124),Z4156⟩,⟨⟨Z991,Z6750,Z991,Z991⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7715,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 Z3075 60) u64 64),(R (R Z4575 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1395,Z6984,Z1395,Z1395⟩,(R u109 Z2357 109),Z3506⟩,⟨⟨(R u103 Z341 103),(R (R Z5404 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1712,(R (R Z7264 u64 64) u99 99),Z1712,Z1712⟩,(R u113 Z2516 113),Z3858⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5698 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1936,(R Z7531 u99 99),Z1936,Z1936⟩,(R Z2809 u56 56),Z4247⟩,⟨⟨Z1023,Z6799,Z1023,Z1023⟩,⟨(R u106 Z2180 106),Z7742,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z3233 u64 64),Z4675⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5133,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u60 Z1426 60),(R Z7030 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2409 109),Z3620⟩,⟨⟨(R u65 Z434 65),Z5464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1788 u39 39),(R Z7319 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2549 113),Z3882⟩,⟨⟨(R u80 Z813 80),Z5777,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1972,Z7548,Z1972,Z1972⟩,(R u106 Z2989 106),Z4362⟩,⟨⟨Z1114,Z6845,Z1114,Z1114⟩,⟨Z2212,(R Z7772 u99 99),Z2212,Z2212⟩,(R (R Z3315 u120 120) u124 124),(R Z4756 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4815 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1213 24),(R Z6873 u64 64),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7803,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3375⟩,⟨⟨(R u1 Z195 1),Z5238,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z7127 u64 64),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u80 Z2471 80),Z3719⟩,⟨⟨Z554,Z5557,Z554,Z554⟩,⟨Z1835,(R Z7396 u64 64),Z1835,Z1835⟩,(R u113 Z2605 113),(R (R (R Z4036 u56 56) u72 72) u120 120)⟩,⟨⟨Z936,Z6724,Z936,Z936⟩,⟨Z2045,(R Z7622 u64 64),Z2045,Z2045⟩,(R Z3049 u124 124),Z4519⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4858 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1350 94),Z6949,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 Z2315 109),Z7835,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3462⟩,⟨⟨(R Z295 u72 72),Z5317,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1606,Z7202,Z1606,Z1606⟩,(R u49 Z2497 49),Z3794⟩,⟨⟨(R u12 Z579 12),(R (R Z5621 u56 56) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1867 u99 99),Z7518,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u49 Z2682 49),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u24 Z996 24),Z6756,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u106 Z2164 106),Z7721,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u45 (R u29 Z3121 29) 45),Z4587⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5084 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1408 u89 89) u95 95),Z6996,(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u109 (R u106 Z2361 106) 109),Z3564⟩,⟨⟨Z354,Z5429,Z354,Z354⟩,⟨Z1735,(R Z7271 u64 64),Z1735,Z1735⟩,(R u113 Z2521 113),Z3864⟩,⟨⟨Z715,Z5719,Z715,Z715⟩,⟨Z1946,(R Z7535 u99 99),Z1946,Z1946⟩,(R u103 Z2829 103),Z4254⟩,⟨⟨Z1030,(R Z6809 u99 99),Z1030,Z1030⟩,⟨(R u106 Z2185 106),Z7746,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3242,Z4691⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5148,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z7054,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,(R u109 (R u103 Z2419 103) 109),Z3639⟩,⟨⟨(R u12 Z471 12),Z5480,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1819,Z7354,Z1819,Z1819⟩,(R u113 Z2553 113),(R Z3978 u72 72)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5788,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u103 Z2006 103),Z7553,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2999,Z4399⟩,⟨⟨(R u24 Z1154 24),(R Z6850 u99 99),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2222,(R Z7776 u99 99),Z2222,Z2222⟩,Z3320,(R Z4766 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4825 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u24 Z1226 24) u56 56),Z6878,(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z7810,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,Z3385⟩,⟨⟨Z247,Z5257,Z247,Z247⟩,⟨(R u94 (R u93 Z1534 93) 94),(R (R Z7144 u64 64) u99 99),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u80 Z2476 80),Z3735⟩,⟨⟨Z558,(R (R Z5583 u56 56) u120 120),Z558,Z558⟩,⟨Z1840,(R Z7492 u99 99),Z1840,Z1840⟩,Z2628,(R Z4047 u72 72)⟩,⟨⟨Z962,Z6734,Z962,Z962⟩,⟨(R (R Z2054 u39 39) u56 56),(R Z7696 u64 64),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,(R u60 Z3056 60),(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1368,Z6953,Z1368,Z1368⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7845 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3488⟩,⟨⟨(R Z299 u72 72),(R (R Z5348 u56 56) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u80 Z1651 80),Z7209,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2506 113),Z3818⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5648 u56 56) u120 120),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7522 u99 99),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2754,Z4196⟩,⟨⟨(R u24 Z1001 24),(R Z6763 u64 64),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u106 Z2171 106),Z7730,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R (R Z3182 u30 30) u64 64),Z4603⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5097,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1413,Z7010,Z1413,Z1413⟩,(R u109 Z2365 109),Z3589⟩,⟨⟨Z360,(R (R Z5439 u56 56) u120 120),Z360,Z360⟩,⟨(R u106 Z1752 106),(R Z7291 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u49 Z2525 49),Z3874⟩,⟨⟨(R Z747 u16 16),(R (R Z5739 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1957,Z7539,Z1957,Z1957⟩,(R Z2835 u120 120),Z4306⟩,⟨⟨(R Z1037 u88 88),(R Z6817 u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2189,(R Z7753 u64 64),Z2189,Z2189⟩,(R (R Z3261 u95 95) u125 125),(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5163,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1450,Z7085,Z1450,Z1450⟩,(R u109 (R u103 Z2423 103) 109),Z3645⟩,⟨⟨(R u106 Z505 106),(R (R Z5505 u56 56) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1823,(R Z7364 u99 99),Z1823,Z1823⟩,(R u113 Z2558 113),(R Z4000 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5813 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2013 103),Z7559,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u60 Z3009 60),Z4427⟩,⟨⟨Z1160,(R Z6854 u99 99),Z1160,Z1160⟩,⟨(R Z2236 u99 99),(R (R Z7781 u64 64) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3328,(R Z4778 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4801 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),Z6860,(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,⟨(R Z2241 u99 99),(R (R Z7796 u64 64) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3341⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z5195,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1473 29),Z7090,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2458 u16 16) u64 64),Z3658⟩,⟨⟨(R u12 Z518 12),Z5532,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1828,Z7375,Z1828,Z1828⟩,(R u49 Z2587 49),(R Z4015 u72 72)⟩,⟨⟨Z906,(R (R Z5865 u56 56) u120 120),Z906,Z906⟩,⟨(R u103 (R Z2026 u99 99) 103),Z7589,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,Z3042,(R (R Z4454 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4836 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1323,Z6906,Z1323,Z1323⟩,⟨(R (R Z2293 u76 76) u124 124),Z7821,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3451⟩,⟨⟨Z267,(R (R Z5281 u56 56) u120 120),Z267,Z267⟩,⟨(R u29 Z1556 29),Z7165,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u80 Z2481 80),Z3760⟩,⟨⟨(R Z563 u76 76),(R (R Z5604 u56 56) u120 120),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1859,Z7499,Z1859,Z1859⟩,(R (R Z2675 u120 120) u124 124),Z4151⟩,⟨⟨Z988,Z6745,Z988,Z988⟩,⟨Z2067,Z7707,Z2067,Z2067⟩,(R u60 Z3067 60),Z4555⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1384,(R Z6958 u64 64),Z1384,Z1384⟩,(R u45 Z2338 45),Z3500⟩,⟨⟨(R Z323 u39 39),(R (R Z5378 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7256 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2512 113),Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5668 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1924,Z7528,Z1924,Z1924⟩,(R Z2784 u120 120),Z4231⟩,⟨⟨Z1017,Z6793,Z1017,Z1017⟩,⟨(R u106 Z2177 106),(R Z7738 u99 99),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3205 u125 125),Z4616⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5118,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u60 Z1420 60),Z7017,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u45 Z2394 45),Z3616⟩,⟨⟨(R u24 Z372 24),Z5454,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1761,Z7312,Z1761,Z1761⟩,(R u49 Z2530 49),Z3879⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (R Z5757 u56 56) u120 120),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1968,Z7544,Z1968,Z1968⟩,(R u60 Z2947 60),Z4352⟩,⟨⟨(R u24 Z1107 24),Z6840,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2209,(R Z7769 u99 99),Z2209,Z2209⟩,Z3306,(R (R Z4719 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1204 24),Z6864,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u12 Z2249 12),Z7800,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3359⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z5231 u56 56) u120 120),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u94 (R u93 Z1527 93) 94),(R Z7094 u64 64),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,Z2467,Z3691⟩,⟨⟨Z538,(R (R Z5547 u56 56) u120 120),Z538,Z538⟩,⟨Z1832,(R Z7387 u64 64),Z1832,Z1832⟩,(R u49 Z2591 49),(R Z4032 u72 72)⟩,⟨⟨Z930,Z6714,Z930,Z930⟩,⟨Z2030,Z7607,Z2030,Z2030⟩,(R Z3046 u124 124),(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4850 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1347,Z6930,Z1347,Z1347⟩,⟨(R u45 Z2312 45),Z7830,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3456⟩,⟨⟨Z291,(R (R Z5303 u56 56) u120 120),Z291,Z291⟩,⟨(R u29 Z1567 29),Z7180,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2492 49),Z3764⟩,⟨⟨(R u12 Z573 12),(R (R Z5613 u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1864,Z7514,Z1864,Z1864⟩,(R (R Z2679 u120 120) u124 124),Z4167⟩,⟨⟨Z992,Z6751,Z992,Z992⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7716,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R (R u60 Z3077 60) u64 64),(R (R Z4576 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4903 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1396,Z6985,Z1396,Z1396⟩,(R u109 Z2358 109),Z3545⟩,⟨⟨(R u103 Z344 103),(R (R Z5408 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1725,Z7265,Z1725,Z1725⟩,(R u113 Z2517 113),Z3859⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5703 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1937,(R Z7532 u99 99),Z1937,Z1937⟩,(R (R Z2810 u39 39) u56 56),Z4248⟩,⟨⟨Z1024,Z6802,Z1024,Z1024⟩,⟨(R u106 Z2182 106),Z7743,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3234 u64 64),(R (R Z4679 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5134 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u12 Z1427 12),(R Z7033 u64 64),(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u109 (R u103 Z2410 103) 109),Z3632⟩,⟨⟨(R u65 Z441 65),Z5468,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1789,Z7346,Z1789,Z1789⟩,(R u113 Z2550 113),Z3883⟩,⟨⟨(R u80 Z819 80),(R (R Z5779 u56 56) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1974,Z7549,Z1974,Z1974⟩,(R u106 Z2991 106),Z4368⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z6847 u64 64),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2215,(R Z7773 u99 99),Z2215,Z2215⟩,(R (R Z3316 u120 120) u124 124),(R Z4757 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4817 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1215 24),Z6875,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u60 Z2259 60),(R Z7807 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3378⟩,⟨⟨(R u65 Z221 65),(R (R Z5243 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z7129,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,Z2472,Z3722⟩,⟨⟨Z555,(R (R Z5573 u56 56) u120 120),Z555,Z555⟩,⟨Z1836,(R Z7397 u64 64),Z1836,Z1836⟩,(R u113 Z2612 113),(R Z4042 u72 72)⟩,⟨⟨Z957,Z6726,Z957,Z957⟩,⟨Z2048,Z7625,Z2048,Z2048⟩,(R Z3050 u124 124),Z4531⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4859 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1353,(R Z6950 u99 99),Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z7840,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3463⟩,⟨⟨(R Z296 u72 72),Z5318,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7205,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u49 Z2498 49),Z3797⟩,⟨⟨(R u12 Z580 12),Z5623,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1868 u99 99),Z7519,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u113 Z2708 113),Z4183⟩,⟨⟨Z997,Z6757,Z997,Z997⟩,⟨(R u106 Z2165 106),Z7725,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3158,Z4588⟩⟩,⟨⟨⟨Z88,Z5089,Z88,Z88⟩,⟨(R (R Z1409 u89 89) u95 95),(R Z7001 u99 99),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u109 (R u106 Z2362 106) 109),Z3566⟩,⟨⟨(R u24 Z356 24),Z5430,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1736 u42 42),(R Z7277 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2522,Z3866⟩,⟨⟨Z724,(R (R Z5721 u56 56) u120 120),Z724,Z724⟩,⟨Z1948,(R Z7536 u99 99),Z1948,Z1948⟩,(R u103 Z2830 103),Z4262⟩,⟨⟨Z1031,Z6810,Z1031,Z1031⟩,⟨(R u106 Z2186 106),(R Z7747 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3243,Z4692⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5153 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1440,Z7066,Z1440,Z1440⟩,(R u109 Z2420 109),Z3641⟩,⟨⟨(R u106 Z492 106),(R (R Z5495 u56 56) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1820,Z7356,Z1820,Z1820⟩,(R u113 Z2554 113),(R Z3979 u72 72)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5803 u56 56) u120 120),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u103 Z2007 103),Z7554,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u60 Z3004 60),(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R u24 Z1155 24),(R Z6851 u99 99),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2225,(R Z7777 u99 99),Z2225,Z2225⟩,Z3321,(R Z4767 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4826 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),(R Z6883 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2269 106),(R Z7811 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3427⟩,⟨⟨Z261,(R (R Z5264 u56 56) u120 120),Z261,Z261⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7145,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u80 Z2477 80),Z3741⟩,⟨⟨(R Z559 u76 76),(R (R Z5594 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1855,Z7493,Z1855,Z1855⟩,(R u60 Z2648 60),Z4126⟩,⟨⟨Z967,Z6737,Z967,Z967⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7697 u99 99),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R u60 Z3060 60),(R (R Z4540 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4866 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1369,Z6954,Z1369,Z1369⟩,⟨(R u45 Z2331 45),Z7846,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3489⟩,⟨⟨Z300,(R (R Z5359 u56 56) u120 120),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7226 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2507 113),Z3821⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5649 u56 56) u120 120),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u109 Z1905 109),Z7523,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2757 u56 56),Z4212⟩,⟨⟨(R u24 Z1002 24),Z6768,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u106 Z2173 106),(R Z7731 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3183 u30 30),Z4604⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5098 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1414,Z7011,Z1414,Z1414⟩,Z2382,Z3591⟩,⟨⟨(R u24 Z363 24),Z5441,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u106 Z1753 106),Z7307,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u49 Z2526 49),Z3875⟩,⟨⟨(R Z748 u16 16),(R (R Z5743 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1962,Z7540,Z1962,Z1962⟩,(R u113 Z2921 113),Z4318⟩,⟨⟨(R Z1038 u88 88),Z6831,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2197,(R Z7758 u64 64),Z2197,Z2197⟩,(R (R Z3263 u95 95) u125 125),Z4703⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5179 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z7086 u99 99),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2424 109),Z3647⟩,⟨⟨(R Z506 u76 76),Z5510,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1824,(R (R Z7369 u64 64) u99 99),Z1824,Z1824⟩,Z2575,(R Z4003 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5853 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2019 103),(R Z7560 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3018,Z4436⟩,⟨⟨Z1167,(R (R Z6855 u64 64) u99 99),Z1167,Z1167⟩,⟨(R Z2237 u99 99),(R (R Z7786 u64 64) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3331,(R (R (R Z4780 u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4802 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1199 u88 88) u95 95),Z6861,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2242,Z7797,Z2242,Z2242⟩,Z3351⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z5202,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1475 29),Z7091,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2459 u16 16) u64 64),Z3675⟩,⟨⟨(R u12 Z519 12),(R (R Z5538 u56 56) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1829,(R Z7376 u64 64),Z1829,Z1829⟩,(R u49 Z2588 49),(R Z4016 u72 72)⟩,⟨⟨Z907,(R (R Z5871 u56 56) u120 120),Z907,Z907⟩,⟨(R u103 Z2027 103),(R Z7596 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3043,(R (R Z4455 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4839 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1327,Z6909,Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R Z7822 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3452⟩,⟨⟨Z269,Z5283,Z269,Z269⟩,⟨(R u29 Z1557 29),(R Z7166 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2482,Z3761⟩,⟨⟨(R u12 Z567 12),Z5608,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1860,(R Z7500 u64 64),Z1860,Z1860⟩,(R (R Z2676 u120 120) u124 124),Z4152⟩,⟨⟨Z989,(R Z6747 u64 64),Z989,Z989⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z7711 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R u60 Z3068 60),Z4556⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1385,Z6963,Z1385,Z1385⟩,(R u45 Z2339 45),Z3501⟩,⟨⟨(R Z324 u39 39),(R (R Z5386 u56 56) u120 120),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7257 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2513 113),Z3855⟩,⟨⟨Z671,(R (R Z5676 u56 56) u120 120),Z671,Z671⟩,⟨Z1925,Z7529,Z1925,Z1925⟩,(R Z2786 u120 120),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z1018,(R Z6797 u99 99),Z1018,Z1018⟩,⟨(R u106 Z2178 106),(R (R Z7740 u64 64) u99 99),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3211,Z4619⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5123 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z7021 u64 64),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,(R u45 Z2395 45),Z3618⟩,⟨⟨Z406,(R (R Z5460 u56 56) u120 120),Z406,Z406⟩,⟨Z1773,Z7313,Z1773,Z1773⟩,(R u49 Z2531 49),Z3880⟩,⟨⟨(R u80 Z806 80),Z5759,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1969,(R Z7545 u64 64),Z1969,Z1969⟩,(R u60 Z2959 60),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u24 Z1108 24),Z6841,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2210,(R Z7770 u99 99),Z2210,Z2210⟩,(R (R Z3311 u120 120) u124 124),(R (R Z4720 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4812 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1207 24),Z6865,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u60 Z2250 60),Z7801,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3372⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z5235,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u94 (R u93 Z1528 93) 94),(R Z7106 u64 64),(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u80 Z2468 80),Z3716⟩,⟨⟨Z550,Z5553,Z550,Z550⟩,⟨Z1833,Z7390,Z1833,Z1833⟩,(R u113 Z2602 113),(R (R (R Z4034 u56 56) u72 72) u120 120)⟩,⟨⟨Z932,Z6720,Z932,Z932⟩,⟨Z2041,(R Z7611 u64 64),Z2041,Z2041⟩,(R Z3047 u124 124),Z4515⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1348,Z6946,Z1348,Z1348⟩,⟨(R u109 Z2313 109),(R Z7831 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨Z293,(R (R Z5308 u56 56) u120 120),Z293,Z293⟩,⟨(R u29 Z1568 29),Z7181,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2493 49),Z3773⟩,⟨⟨(R u12 Z574 12),Z5615,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1865 u99 99),Z7515,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R (R Z2680 u120 120) u124 124),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u24 Z994 24),Z6753,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7717 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 Z3078 60) u64 64),Z4583⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1406,Z6987,Z1406,Z1406⟩,(R u109 Z2359 109),Z3547⟩,⟨⟨(R u103 Z346 103),(R (R Z5413 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1733 u42 42),Z7267,(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u113 Z2518 113),Z3860⟩,⟨⟨(R u80 Z708 80),(R (R Z5704 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1940,(R Z7533 u99 99),Z1940,Z1940⟩,(R (R Z2812 u39 39) u56 56),Z4251⟩,⟨⟨Z1025,Z6803,Z1025,Z1025⟩,⟨(R u106 Z2183 106),Z7744,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z3235 u64 64),(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5139,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z7039,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,(R u109 Z2411 109),Z3633⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z5469 u56 56) u120 120),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R Z1791 u39 39),(R Z7352 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2551 113),Z3885⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5784 u56 56) u120 120),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1975,Z7550,Z1975,Z1975⟩,(R u106 Z2992 106),Z4379⟩,⟨⟨Z1148,(R Z6848 u99 99),Z1148,Z1148⟩,⟨Z2219,(R Z7774 u99 99),Z2219,Z2219⟩,Z3317,(R Z4758 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1218 24),Z6876,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u12 Z2260 12),Z7808,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3382⟩,⟨⟨(R u65 Z227 65),Z5252,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R Z7136 u64 64),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,Z2473,Z3724⟩,⟨⟨Z556,(R (R Z5577 u56 56) u120 120),Z556,Z556⟩,⟨Z1837,Z7490,Z1837,Z1837⟩,(R u113 Z2614 113),(R Z4043 u72 72)⟩,⟨⟨Z959,(R Z6730 u64 64),Z959,Z959⟩,⟨(R Z2052 u39 39),(R Z7626 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z3054 60),Z4535⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4862 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1357 u89 89),Z6951,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u109 Z2319 109),(R Z7841 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3465⟩,⟨⟨(R Z297 u72 72),(R (R Z5323 u56 56) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z7206 u99 99),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R u49 Z2502 49),Z3799⟩,⟨⟨(R u12 Z581 12),(R (R Z5639 u56 56) u120 120),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1869 u99 99),Z7520,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u113 Z2719 113),Z4187⟩,⟨⟨Z999,Z6759,Z999,Z999⟩,⟨(R u106 Z2166 106),(R Z7726 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3180 u30 30) u64 64),Z4599⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5090,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1410 u89 89),(R (R Z7008 u64 64) u99 99),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u109 Z2363 109),Z3572⟩,⟨⟨Z357,Z5437,Z357,Z357⟩,⟨(R Z1737 u42 42),(R Z7282 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2523 49),Z3868⟩,⟨⟨(R Z745 u16 16),Z5723,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1954,(R Z7537 u99 99),Z1954,Z1954⟩,(R u103 Z2832 103),Z4280⟩,⟨⟨Z1035,Z6811,Z1035,Z1035⟩,⟨(R u106 Z2187 106),Z7748,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3258 u125 125),(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z5159,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1441,Z7082,Z1441,Z1441⟩,(R u109 Z2421 109),Z3642⟩,⟨⟨(R u106 Z503 106),(R (R Z5499 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1821,(R Z7361 u64 64),Z1821,Z1821⟩,(R u113 Z2556 113),(R Z3983 u72 72)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5807 u56 56) u120 120),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u103 Z2011 103),Z7555,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u60 Z3005 60),Z4415⟩,⟨⟨(R u24 Z1156 24),(R Z6852 u99 99),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2231,(R Z7778 u99 99),Z2231,Z2231⟩,Z3325,(R Z4771 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4827 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,Z6887,Z1307,Z1307⟩,⟨(R u106 Z2270 106),(R Z7816 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3432⟩,⟨⟨Z262,(R (R Z5273 u56 56) u120 120),Z262,Z262⟩,⟨(R u94 (R u93 Z1536 93) 94),(R Z7151 u64 64),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,Z2478,Z3756⟩,⟨⟨(R Z560 u76 76),Z5598,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1856,Z7494,Z1856,Z1856⟩,(R Z2651 u56 56),Z4130⟩,⟨⟨Z983,(R Z6739 u99 99),Z983,Z983⟩,⟨(R u103 Z2057 103),(R Z7698 u99 99),(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u60 Z3061 60),Z4546⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4870 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1380,Z6955,Z1380,Z1380⟩,⟨(R u45 Z2332 45),(R Z7847 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩,⟨⟨Z308,(R (R Z5369 u56 56) u120 120),Z308,Z308⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7241,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2508 113),Z3823⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5654,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u109 Z1906 109),Z7524,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2780,Z4215⟩,⟨⟨(R u24 Z1006 24),Z6771,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u106 Z2174 106),(R Z7733 u99 99),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3195,(R (R Z4607 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5101,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u12 Z1416 12),Z7012,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u45 Z2383 45),Z3613⟩,⟨⟨(R u24 Z365 24),Z5443,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1754,Z7309,Z1754,Z1754⟩,(R u49 Z2527 49),Z3876⟩,⟨⟨(R u80 Z755 80),(R (R Z5748 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1963,Z7541,Z1963,Z1963⟩,(R u113 Z2927 113),Z4336⟩,⟨⟨(R Z1040 u88 88),Z6832,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2198,Z7761,Z2198,Z2198⟩,Z3293,(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5183 u56 56) u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z7087,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,Z2435,Z3649⟩,⟨⟨Z512,Z5512,Z512,Z512⟩,⟨Z1825,Z7370,Z1825,Z1825⟩,(R u49 Z2576 49),(R Z4007 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5858 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2023 103),Z7562,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z3025,Z4447⟩,⟨⟨Z1193,Z6856,Z1193,Z1193⟩,⟨Z2238,(R Z7789 u99 99),Z2238,Z2238⟩,Z3333,(R Z4793 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23383 ok23383)
