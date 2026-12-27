import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s40788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1103514964915290292) (lf 7305793433487435923464) (lf 57349)) (node (lf 1269787) (lf 878307490923020316) (lf 1153055658179723332) (lf 1269787)) (node (lf 135802505339063) (lf 6420178592157042720796) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843409) (lf 963869282075787316) (lf 1843409) (lf 1843409))) (node (node (lf 13355835527) (lf 3326221) (lf 17181081620) (lf 13355835527)) (node (lf 1368103) (lf 918841537910636588) (lf 1368103) (lf 1368103)) (node (lf 1564843) (lf 963856087936253980) (lf 1564843) (lf 1564843)) (node (lf 12691792315561036808216) (lf 891797947497889800) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 7527046286980775231620) (lf 3391803) (lf 108863999754296) (lf 7527046286980775231620)) (node (lf 3154485291) (lf 1008911876090232867) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 7896161313535881281566) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 393243) (lf 1925283) (lf 1925283))) (node (node (lf 117108525670533) (lf 3285391) (lf 9076680879959936892964) (lf 117108525670533)) (node (lf 1369129474381430828) (lf 6641584554839210524696) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 128107132035209) (lf 7822320301741961707564) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742797) (lf 936857584546742342) (lf 7315742797) (lf 7315742797)))) (node (node (node (lf 1204359) (lf 7986815033) (lf 90169349013516) (lf 1204359)) (node (lf 121508719730829) (lf 774708756708950046) (lf 121508719730829) (lf 121508719730829)) (node (lf 1515577) (lf 6420241642551826022428) (lf 1515577) (lf 1515577)) (node (lf 7852433429) (lf 963870381587415094) (lf 7852433429) (lf 7852433429))) (node (node (lf 92919001325703) (lf 3391773) (lf 738672805482364950) (lf 92919001325703)) (node (lf 127005338427527) (lf 900815593925050414) (lf 127005338427527) (lf 127005338427527)) (node (lf 499741) (lf 7084324430306089467934) (lf 499741) (lf 499741)) (node (lf 15101305037) (lf 882790748511567884) (lf 15101305037) (lf 15101305037))) (node (node (lf 14026924173) (lf 3293509) (lf 114362497499206) (lf 14026924173)) (node (lf 26941055082509) (lf 954875284275494988) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 7527082322370501181480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 747687708499165220) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650327047) (lf 3539325) (lf 8560118003799113007142) (lf 30238650327047)) (node (lf 1482805) (lf 7895981166252251250712) (lf 1482805) (lf 1482805)) (node (lf 44535388872717) (lf 7822230230848925761582) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 1108015261108060268) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 4630618117) (lf 140753999085790) (lf 9529851918) (lf 4630618117)) (node (lf 999903581552459926) (lf 954852741804097566) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 3825639449) (lf 7822203199355556839452) (lf 3825639449) (lf 3825639449)) (node (lf 7986667543) (lf 1008911876090347584) (lf 7986667543) (lf 7986667543))) (node (node (lf 9597722763) (lf 3326245) (lf 101166076067876) (lf 9597722763)) (node (lf 57728185999399) (lf 900818892459933748) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 6715425577628246376478) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 936833944174329870) (lf 1827031) (lf 1827031))) (node (node (lf 10134659219) (lf 3211601) (lf 134156257230956) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 963886881576763476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8486466154191170060422) (lf 963862685006020648) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 936839992360697894) (lf 7449927751) (lf 7449927751))) (node (node (lf 118208171532435) (lf 864774695634100248) (lf 1044936275599491120) (lf 118208171532435)) (node (lf 134702591025331) (lf 7822230218754297856024) (lf 134702591025331) (lf 134702591025331)) (node (lf 8117504253868195217548) (lf 918829986730311726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17248919785) (lf 9127198728) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 140747018207246) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 107213658636328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864792845495992488) (lf 7379562406379015110684) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5839167513) (lf 7896161338824648720460) (lf 5839167513) (lf 5839167513))) (node (node (lf 9887797121270128132100) (lf 3211569) (lf 129753513033766) (lf 9887797121270128132100)) (node (lf 101716168335525) (lf 954870335600754742) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187618913452080) (lf 864777995108745246) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 827459) (lf 1044920335634071572) (lf 827459) (lf 827459))) (node (node (lf 46732801187861) (lf 3539297) (lf 828752495148138532) (lf 46732801187861)) (node (lf 91277957943849737030778894) (lf 7822122132363240767512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7047028805) (lf 7822230229749414133804) (lf 7047028805) (lf 7047028805)) (node (lf 7047028777) (lf 17181138992) (lf 7047028777) (lf 7047028777))) (node (node (lf 1677910025) (lf 1008895936929988632) (lf 140753461166128) (lf 1677910025)) (node (lf 31339772796967) (lf 900803493592891416) (lf 31339772796967) (lf 31339772796967)) (node (lf 100949364644900102929465358) (lf 7379562419573154644020) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 7231871349203642138632) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 90119) (lf 7986667575) (lf 1153029265873731592) (lf 90119)) (node (lf 221195) (lf 89620667285532) (lf 1153049061244076102) (lf 221195)) (node (lf 100617327796375) (lf 7379409283991684235292) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 8265105214304626065460) (lf 14430150867) (lf 14430150867))) (node (node (lf 7305658333200028598407) (lf 3490067) (lf 9002839851673342902292) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 954857684640227372) (lf 56628540203047) (lf 56628540203047)) (node (lf 1400987) (lf 8265105201110486532124) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1071941932593037320) (lf 1827037) (lf 1827037))) (node (node (lf 25840603750407) (lf 3350935) (lf 130854232637496) (lf 25840603750407)) (node (lf 11611234443) (lf 918844288233209928) (lf 11611234443) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 7527046293573482151976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 13154607172) (lf 1876069) (lf 1876069))) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 9003056033251550101540) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 7527028270378879615000) (lf 3691421747) (lf 3691421747)) (node (lf 1044945627757707400) (lf 7822338316140471222316) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315497005) (lf 1098987171132375110) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335435) (lf 958521) (lf 129751768203276) (lf 1335435)) (node (lf 990895282651873420) (lf 810737553727979550) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825655861) (lf 7379472334386467536924) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 8265105215404137693238) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 13490004101) (lf 3522845) (lf 140747555078166) (lf 13490004101)) (node (lf 8486285992611741450374) (lf 918841538044854318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058221) (lf 7822194193255813709854) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1062934733606715404) (lf 14832738461) (lf 14832738461))) (node (node (lf 114358739894408) (lf 3227975) (lf 134153707094086) (lf 114358739894408)) (node (lf 90671650296583557193433100) (lf 1008918477656555596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 47834058006599) (lf 7379517376979811090472) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 891802890870751259) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517546404981246148614) (lf 734172511369134104) (lf 1153022670817132582) (lf 84023517546404981246148614)) (node (lf 64324987412501) (lf 7084333434206809341976) (lf 64324987412501) (lf 64324987412501)) (node (lf 12248998395249496195084) (lf 7379517380278345973806) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040943791) (lf 140753864188020) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9463472261) (lf 135255903944894) (lf 134149948997646) (lf 9463472261)) (node (lf 303139) (lf 1008893184392323102) (lf 303139) (lf 303139)) (node (lf 3825541145) (lf 7379508363183486566428) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038389123694614) (lf 918844280381472840) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 13624270987) (lf 3309863) (lf 127554355527716) (lf 13624270987)) (node (lf 57727649128485) (lf 954862082686738484) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292319) (lf 810734799580200990) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 1098963530759962638) (lf 6510338129) (lf 6510338129))) (node (node (lf 14161436819) (lf 3277145) (lf 17181818990) (lf 14161436819)) (node (lf 26941189349391) (lf 1008923975214694486) (lf 26941189349391) (lf 26941189349391)) (node (lf 4899528773) (lf 6641611587432091074604) (lf 4899528773) (lf 4899528773)) (node (lf 16040927463) (lf 1098969578946330662) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782210711) (lf 900803493190197272) (lf 1107986671322202160) (lf 118209782210711)) (node (lf 101716973625493) (lf 7379517368183718068248) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898083468) (lf 954858784151945262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140753462198504) (lf 114358336749576) (lf 140753462198504) (lf 140753462198504)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1153052356020912142) (lf 1543626759)) (node (lf 125905692598437) (lf 1008913530189774888) (lf 125905692598437) (lf 125905692598437)) (node (lf 864792845361676440) (lf 7896071240443822080028) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 712777) (lf 1008922871206674510) (lf 712777) (lf 712777))) (node (node (lf 13758472331) (lf 3195187) (lf 17181229094) (lf 13758472331)) (node (lf 128105521160359) (lf 900825489529700416) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 7527172388865490616350) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 738675561106538518) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 99516071190675) (lf 3178857) (lf 1071946878650023972) (lf 99516071190675)) (node (lf 131404458746023) (lf 6346391613663047041048) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416009) (lf 7527091331768779194412) (lf 5436416009) (lf 5436416009)) (node (lf 15638241481) (lf 1062950677531951160) (lf 15638241481) (lf 15638241481))) (node (node (lf 3825410057) (lf 756694358065217564) (lf 9076689898154307928120) (lf 3825410057)) (node (lf 30239992635415) (lf 918817892102406168) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750412361) (lf 7896071253637961613364) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679221) (lf 9002758780282980319240) (lf 7852679221) (lf 7852679221))))) (node (node (node (node (lf 548883) (lf 16577781975) (lf 1153030365385375752) (lf 548883)) (node (lf 1269899) (lf 954870333855924252) (lf 9003083094431732973676) (lf 1269899)) (node (lf 135802505322663) (lf 7895918118056491204636) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419))) (node (node (lf 9740205143286557491204) (lf 3277077) (lf 90170020102166) (lf 9740205143286557491204)) (node (lf 88859811120685952352403462) (lf 1008900885470511148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 7527028273677414498334) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 698136016963354636) (lf 1827027) (lf 1827027))) (node (node (lf 9961593105864873598982) (lf 3473729) (lf 108864805060676) (lf 9961593105864873598982)) (node (lf 15771984011) (lf 954873085252239432) (lf 15771984011) (lf 15771984011)) (node (lf 117111747322053) (lf 7084333443002902364200) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 15838961772) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 828753594659766310) (lf 7822230220957885309060)) (node (lf 92487031301390908245950482) (lf 8264898033328603856920) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15772262603) (lf 1008900880974069804) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1062963871671484496) (lf 130307900154029) (lf 130307900154029)))) (node (node (node (lf 7158066364012550996100) (lf 25502318652) (lf 9002749775282748817420) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 864777994370547742) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 31339772715033) (lf 7895981168451274506268) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098995421161226388) (lf 7896107289032050409536) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 13490135177) (lf 3473695) (lf 1153022669743390742) (lf 13490135177)) (node (lf 26940786663461) (lf 954858784151855150) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 6715398556030482104350) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 140747891376140) (lf 6510338127) (lf 6510338127))) (node (node (lf 13959790728) (lf 3391821) (lf 129756331606096) (lf 13959790728)) (node (lf 95119232770189) (lf 116553870327875) (lf 95119232770189) (lf 95119232770189)) (node (lf 98530627489893313900199942) (lf 8265006128515753967656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 1071946881670430756) (lf 15369543845) (lf 15369543845))) (node (node (lf 118207768879251) (lf 756694357796782104) (lf 1153049059096592422) (lf 118207768879251)) (node (lf 64324987297813) (lf 7822203197156533583896) (lf 64324987297813) (lf 64324987297813)) (node (lf 112713566560397) (lf 8264961095818015064110) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 639585917098639368) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 6789140487533087719438) (lf 10000375941)) (node (lf 1351843) (lf 774711505823563816) (lf 1351843) (lf 1351843)) (node (lf 106115288719529) (lf 7896017197248293535772) (lf 106115288719529) (lf 106115288719529)) (node (lf 999917328870719638) (lf 963880277192065096) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 42333143932939) (lf 3195179) (lf 135250937036836) (lf 42333143932939)) (node (lf 31339370061833) (lf 1008905279020490804) (lf 31339370061833) (lf 31339370061833)) (node (lf 1564831) (lf 7379517371482252951582) (lf 1564831) (lf 1564831)) (node (lf 1153045214564942032) (lf 10403086356) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 29139004465171) (lf 3473755) (lf 747687701318516772) (lf 29139004465171)) (node (lf 61026184060967) (lf 6198808653873847435288) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 7527055302971760164908) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 107762541953072) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551489900690) (lf 918841536568459288) (lf 140750642249776) (lf 7896026205551489900690)) (node (lf 134702322458773) (lf 8264961083723387158552) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523106831) (lf 8265096203806836424750) (lf 44535523106831) (lf 44535523106831)) (node (lf 140753327947984) (lf 17180983304) (lf 140753327947984) (lf 140753327947984)))) (node (node (node (lf 4764917767) (lf 3260681) (lf 9932505108) (lf 4764917767)) (node (lf 99517413499013) (lf 810742495423397932) (lf 99517413499013) (lf 99517413499013)) (node (lf 516139) (lf 7822320292945868685340) (lf 516139) (lf 516139)) (node (lf 6510256153) (lf 698139315229851656) (lf 6510256153) (lf 6510256153))) (node (node (lf 11610988677) (lf 3391797) (lf 13959299120) (lf 11610988677)) (node (lf 128104447385737) (lf 918839882200670272) (lf 128104447385737) (lf 128104447385737)) (node (lf 140750441906360) (lf 8265042151815214858270) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163))) (node (node (lf 117110136283283) (lf 3342697) (lf 7231952429390097743908) (lf 117110136283283)) (node (lf 1071952929991475342) (lf 7084261376612771282968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128106595147973) (lf 7379562415175108132908) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939))) (node (node (lf 101715094462601) (lf 878297595318222876) (lf 1153056756886061112) (lf 101715094462601)) (node (lf 93696104730989123407855638) (lf 954846689524039704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1513262256791060552) (lf 7822320306140008218676) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852433461) (lf 891787497708060680) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1204357) (lf 7986913385) (lf 9003074032256896827400) (lf 1204357)) (node (lf 1279055281468424212) (lf 1008895937198424092) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 9076653869361651925142) (lf 7379454319987958022172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704933445) (lf 918834384776822838) (lf 5704933445) (lf 5704933445))) (node (node (lf 9740205152083657170948) (lf 3211543) (lf 114359276273686) (lf 9740205152083657170948)) (node (lf 100616656707719) (lf 810743601377476654) (lf 100616656707719) (lf 100616656707719)) (node (lf 4094074909) (lf 8264898036627138740254) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 738675560435449868) (lf 1728667) (lf 1728667))) (node (node (lf 11745222791) (lf 3178821) (lf 130855037943876) (lf 11745222791)) (node (lf 59926672416811) (lf 1008916280780783688) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 7895990182247599030312) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 16509747227) (lf 7852564549) (lf 7852564549))) (node (node (lf 30238650343447) (lf 3416479) (lf 1044926379994775590) (lf 30238650343447)) (node (lf 12282388627) (lf 7084324427007554584600) (lf 12282388627) (lf 12282388627)) (node (lf 1679437) (lf 6715425586424339398702) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1071984265065775208) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 2483101701) (lf 17249001695) (lf 1153051256375050252) (lf 2483101701)) (node (lf 105014031999119) (lf 918821190502998046) (lf 105014031999119) (lf 105014031999119)) (node (lf 35737953542169) (lf 7084333436405832597532) (lf 35737953542169) (lf 35737953542169)) (node (lf 5839151175) (lf 7896125303430559924288) (lf 5839151175) (lf 5839151175))) (node (node (lf 1138699) (lf 3195173) (lf 9003083047152732979222) (lf 1138699)) (node (lf 31339370061863) (lf 1008901980485607470) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309039) (lf 783713201815928862) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 747682759824424974) (lf 6375989279) (lf 6375989279))) (node (node (lf 5570207763) (lf 3408207) (lf 17181573200) (lf 5570207763)) (node (lf 846771849111306380) (lf 123151745400899) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 118210990497927) (lf 8265042157312772997160) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 91269867372582) (lf 7986815079) (lf 7986815079))) (node (node (lf 100615582834823) (lf 810737553325326360) (lf 1153055656166457382) (lf 100615582834823)) (node (lf 93091568025196665124454420) (lf 7084360455804573614104) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130306960629957) (lf 7896071250339426730030) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960209) (lf 7231799291609604079624) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 13221666949) (lf 3260675) (lf 747675606690611214) (lf 13221666949)) (node (lf 1351717) (lf 864783498371137576) (lf 1351717) (lf 1351717)) (node (lf 106115288703129) (lf 7527091322972686172188) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 8265105225299742343240) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 42334217674757) (lf 3359023) (lf 107763280150566) (lf 42334217674757)) (node (lf 89464347826477860678582308) (lf 918834384642531382) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 11806208975238779568176) (lf 7896026205547059920926) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668560) (lf 828747553519894548) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 46731190542357) (lf 3375457) (lf 8707610890496253411364) (lf 46731190542357)) (node (lf 61026049777679) (lf 6715317487938654404632) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 7084360466799689891884) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 129752774836272) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 954846689523949592) (lf 140751447654448) (lf 1253401)) (node (lf 9002839869819446395028) (lf 7822284261949826400280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232104501263) (lf 7527091336166825705524) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577896691) (lf 9002749773083725561864) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 11208302727) (lf 3178765) (lf 129752305074196) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 900814494413422636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548467) (lf 7822338307344378200092) (lf 1548467) (lf 1548467)) (node (lf 794697) (lf 747682759421771784) (lf 794697) (lf 794697))) (node (node (lf 13758734477) (lf 3424567) (lf 16375513136) (lf 13758734477)) (node (lf 1044928033423917192) (lf 954870336271843392) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 680003) (lf 8265060166213724373022) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1098963531296833558) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190661) (lf 3309933) (lf 9076626836764408348708) (lf 99516071190661)) (node (lf 35737416622125) (lf 7822131139562495524888) (lf 35737416622125) (lf 35737416622125)) (node (lf 128106595147913) (lf 7896071249239915102252) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1071964473856475204) (lf 16040943819) (lf 16040943819))) (node (node (lf 101165338640532) (lf 819740898585133084) (lf 1153030369411907652) (lf 101165338640532)) (node (lf 101717107957911) (lf 8265096191712208519192) (lf 101717107957911) (lf 101717107957911)) (node (lf 1712333) (lf 7822338320538517733428) (lf 1712333) (lf 1712333)) (node (lf 134706416615636) (lf 140746615554056) (lf 134706416615636) (lf 134706416615636)))))) (node (node (node (node (node (lf 90117) (lf 134705476960436) (lf 7674728314962298044424) (lf 90117)) (node (lf 237595) (lf 900805692213452828) (lf 8560226107782356140102) (lf 237595)) (node (lf 101717107859607) (lf 6641539521041959993372) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167571) (lf 1008905279020580916) (lf 5839167571) (lf 5839167571))) (node (node (lf 11208417415) (lf 3162383) (lf 738671705970737172) (lf 11208417415)) (node (lf 30239724216359) (lf 94568939372588) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564827) (lf 1008892084881047580) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 936833943771676680) (lf 778315) (lf 778315))) (node (node (lf 1171471) (lf 3440955) (lf 114361557975096) (lf 1171471)) (node (lf 3154468875) (lf 1008911880586788928) (lf 3154468875) (lf 3154468875)) (node (lf 1613893) (lf 8265096195010743402526) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1269808) (lf 1990851) (lf 1990851))) (node (node (lf 117110136348821) (lf 3309935) (lf 8560181053094384680996) (lf 117110136348821)) (node (lf 1369129474381430824) (lf 6715371531134182948888) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1044949476249747652) (lf 7896107278036934131756) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315742765) (lf 1044943975603830854) (lf 7315742765) (lf 7315742765)))) (node (node (node (lf 1335431) (lf 974905) (lf 91268860657676) (lf 1335431)) (node (lf 846763051944411276) (lf 774706001822973982) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953558581) (lf 6641602571436743295004) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 1008906378532208694) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110511187370119) (lf 3440925) (lf 6789140491931134230550) (lf 110511187370119)) (node (lf 127005875298439) (lf 900827139535339566) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953559221) (lf 7379472335485979164702) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 891797947766325260) (lf 15101304989) (lf 15101304989))) (node (node (lf 14026924169) (lf 3342661) (lf 127556637229126) (lf 14026924169)) (node (lf 59926672416805) (lf 963882476215304259) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 810740297138339880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 90170355744804) (lf 15638241477) (lf 15638241477))) (node (node (lf 47832447049751) (lf 3383707) (lf 8707691956389057855526) (lf 47832447049751)) (node (lf 31339638579221) (lf 8264916047727113371672) (lf 31339638579221) (lf 31339638579221)) (node (lf 59928820162573) (lf 7896017207143898185774) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627121710) (lf 140753327317100) (lf 1648378493627121710) (lf 1648378493627121710)))) (node (node (node (lf 2483200005) (lf 140753999085758) (lf 101164599672846) (lf 2483200005)) (node (lf 999903581552459918) (lf 954849988058832926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35737953443865) (lf 7895990175650529263644) (lf 35737953443865) (lf 35737953443865)) (node (lf 47834326425623) (lf 7896161332227578953792) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 11476770955) (lf 3162407) (lf 107763145932836) (lf 11476770955)) (node (lf 57727112241161) (lf 918833285130903604) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 7084360459103108497438) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 1044920335231418382) (lf 14967038111) (lf 14967038111))) (node (node (lf 12013707411) (lf 3244369) (lf 135255768875116) (lf 12013707411)) (node (lf 1062952877763625100) (lf 1008922875703066708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1035945575395639430) (lf 1008898681950814248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1044926383417786406) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782145171) (lf 864780748853870616) (lf 1062950674377408560) (lf 118209782145171)) (node (lf 134702322573477) (lf 7896017195049270280216) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707800064226900869260) (lf 7822338317239982850094) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906709713) (lf 101164197019656) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 7674674275065304383502) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 1008898681950502947) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864792845495992472) (lf 7527136358968959959068) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510272585) (lf 8265096220299510841420) (lf 6510272585) (lf 6510272585))) (node (node (lf 9887797121271134789636) (lf 3244337) (lf 130853024677926) (lf 9887797121271134789636)) (node (lf 92919941079177) (lf 1008906378532012067) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744825) (lf 7822284265248361283614) (lf 141300197744825) (lf 141300197744825)) (node (lf 827427) (lf 1062934734143586324) (lf 827427) (lf 827427))) (node (node (lf 83418980732527781374738436) (lf 3162467) (lf 882795691481890852) (lf 83418980732527781374738436)) (node (lf 96218744414351) (lf 7895909108658213191704) (lf 96218744414351) (lf 96218744414351)) (node (lf 4899512329) (lf 7896017206044386557996) (lf 4899512329) (lf 4899512329)) (node (lf 13282128667113555558440) (lf 882806692436803640) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 31337759285257) (lf 1008889885857701912) (lf 1108019656671526960) (lf 31337759285257)) (node (lf 31339772796951) (lf 7822320290746845429784) (lf 31339772796951) (lf 31339772796951)) (node (lf 1712209) (lf 7527136372163099492404) (lf 1712209) (lf 1712209)) (node (lf 1108019665060905138) (lf 7674593206973476683784) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 155655) (lf 16577880279) (lf 7674737322161552801800) (lf 155655)) (node (lf 1286299) (lf 85767142006812) (lf 9076897071433748742214) (lf 1286299)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 7379562420672666271798) (lf 16309199059) (lf 16309199059))) (node (node (lf 1122313) (lf 3522835) (lf 7674728321559367811092) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 954870334929666092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 855787295240175770) (lf 6346436652957855711262) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810643) (lf 1098963530357309448) (lf 1810643) (lf 1810643))) (node (node (lf 43433863667727) (lf 3375425) (lf 134152767569976) (lf 43433863667727)) (node (lf 15772000427) (lf 109962102161480) (lf 15772000427) (lf 15772000427)) (node (lf 97926681079912863791333380) (lf 774711500119310376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 13288824902) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 1153049058962374692) (lf 7822230220957885309074)) (node (lf 7717953587) (lf 756688305516773400) (lf 7717953587) (lf 7717953587)) (node (lf 1044949476249747592) (lf 7896125292435443646508) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429720636300764741676) (lf 1107994370387132486) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597579) (lf 860217) (lf 135249326424076) (lf 1597579)) (node (lf 8117414155484147122316) (lf 878300893987373086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953558569) (lf 7527046286976412385308) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098999269653364932) (lf 7527172407557188288576) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 92919001325701) (lf 3359007) (lf 7231952421693516349462) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 95668451000366) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12685058205) (lf 7895981169550786134046) (lf 12685058205) (lf 12685058205)) (node (lf 1008927826794610844) (lf 1071941932861472780) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 114358739894408) (lf 3260743) (lf 135253218738246) (lf 114358739894408)) (node (lf 90673421238059478307651620) (lf 1008918473160097859) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 43435608825863) (lf 819747496393097256) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906676901) (lf 891802896575283236) (lf 15906676901) (lf 15906676901))) (node (node (lf 84023517546408279848181766) (lf 702645109250031640) (lf 9002893904764476096550) (lf 84023517546408279848181766)) (node (lf 31339638464533) (lf 7379481339386699038744) (lf 31339638464533) (lf 31339638464533)) (node (lf 12249124497688531386380) (lf 7527091332868290822190) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958119) (lf 140753998405750) (lf 1958119) (lf 1958119)))) (node (node (node (lf 10000343173) (lf 2105569) (lf 135249460641806) (lf 10000343173)) (node (lf 319523) (lf 1008895937332641822) (lf 319523) (lf 319523)) (node (lf 106115288719541) (lf 7527082315773431414812) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 7822338331533634011208) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 129753378816036) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 954870335466537012) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564855) (lf 7822230222052832739358) (lf 1564855) (lf 1564855)) (node (lf 193520556818512) (lf 1107970730014720014) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 135256305746036) (lf 7748434236364146507923)) (node (lf 61026184060971) (lf 1008923970718318659) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729259987013) (lf 6715398563727063498796) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1107976778201088038) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782145159) (lf 918817891967852568) (lf 140749836845104) (lf 118209782145159)) (node (lf 134702591025317) (lf 7527091320773662916632) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523139655) (lf 963865983540903982) (lf 44535523139655) (lf 44535523139655)) (node (lf 130857723298000) (lf 127552476479496) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 7674521155976508391444) (lf 2617368583)) (node (lf 99517145063557) (lf 783720904101576748) (lf 99517145063557) (lf 99517145063557)) (node (lf 516157) (lf 8265006121918684200988) (lf 516157) (lf 516157)) (node (lf 712729) (lf 1008923970718318670) (lf 712729) (lf 712729))) (node (node (lf 95118293049483) (lf 3277107) (lf 12348489776) (lf 95118293049483)) (node (lf 128104447402121) (lf 900825483422752832) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 900806792127774750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 747682760361295894) (lf 1892581) (lf 1892581))) (node (node (lf 117108257235091) (lf 3211625) (lf 1098968476816900132) (lf 117108257235091)) (node (lf 131403384938639) (lf 6420178589958019465240) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 819749695416352812) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241449) (lf 1071957876786708536) (lf 15638241449) (lf 15638241449))) (node (node (lf 10330428896601853558792) (lf 774708756574732316) (lf 9003074058645175894072) (lf 10330428896601853558792)) (node (lf 65424633159703) (lf 7822338305145354944536) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 8265006135112823734324) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 1153012773199069192) (lf 958565) (lf 958565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577781943) (lf 8560226073697495678984) (lf 77978150488493595035746308)) (node (lf 1286173) (lf 963859940924637212) (lf 9076897093423981297774) (lf 1286173)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309182611) (lf 8265006136212335362102) (lf 16309182611) (lf 16309182611))) (node (node (lf 9740205152082650513412) (lf 3293461) (lf 10066722838) (lf 9740205152082650513412)) (node (lf 100617059377319) (lf 1008900880973979692) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575901) (lf 756691604051656734) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 698139315498287116) (lf 1827019) (lf 1827019))) (node (node (lf 10671480971) (lf 3506497) (lf 114362363281476) (lf 10671480971)) (node (lf 8633859947400709554314) (lf 963880277192015939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 7379481348182792060968) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 15973179502) (lf 7852630117) (lf 7852630117))) (node (node (lf 1237015) (lf 3219847) (lf 882796790993518630) (lf 1237015)) (node (lf 12282405043) (lf 6420241640352802766872) (lf 12282405043) (lf 12282405043)) (node (lf 13758980235) (lf 7896161321232462676012) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 1071971070926241872) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1089541) (lf 25502253116) (lf 828739301008605196) (lf 1089541)) (node (lf 10551960982613777399830) (lf 900806791725080606) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825655849) (lf 8264916049926136627228) (lf 3825655849) (lf 3825655849)) (node (lf 9003002017000365523092) (lf 8265042170506912530496) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13490266249) (lf 3490079) (lf 8560181045397803286550) (lf 13490266249)) (node (lf 31338833174565) (lf 954870335063883822) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592311) (lf 7084333437505344225310) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 698140415144149006) (lf 6510338079) (lf 6510338079))) (node (node (lf 1204243) (lf 3457357) (lf 130855843250256) (lf 1204243)) (node (lf 130304812884133) (lf 116561319460942) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217785703672605851654) (lf 7527172394363048755240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 1098968479434702884) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87421443301511) (lf 774708756306296856) (lf 9003074048749571244070) (lf 87421443301511)) (node (lf 93089501971846011145191444) (lf 7895990173451506008088) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 7379562416274619760686) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 81372987424776) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7231862345302922264590) (lf 11074117765)) (node (lf 1368227) (lf 878296496611885096) (lf 1368227) (lf 1368227)) (node (lf 106115288719513) (lf 8264952078723155656732) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951382) (lf 1008916274136858696) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 42334217674763) (lf 3375405) (lf 17181212708) (lf 42334217674763)) (node (lf 57728186064937) (lf 1008913530995081268) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581121) (lf 7527091324072197799966) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 738675560972320788) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 46731190509587) (lf 3490139) (lf 6789149506826970382372) (lf 46731190509587)) (node (lf 61026184060943) (lf 6346382606463792283672) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120453641) (lf 783720898397323308) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 108862053597232) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026202252887867526) (lf 83568118751256) (lf 1044943972181000240) (lf 7896026202252887867526)) (node (lf 6936804533563976614036) (lf 7379562404179991855128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232238784527) (lf 8265105211006091182126) (lf 52232238784527) (lf 52232238784527)) (node (lf 1990771) (lf 738665108900970504) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 101165002326036) (lf 4765048839)) (node (lf 125906229502117) (lf 819749701120606252) (lf 125906229502117) (lf 125906229502117)) (node (lf 417835) (lf 7896107269240841109532) (lf 417835) (lf 417835)) (node (lf 696393) (lf 698140414741495816) (lf 696393) (lf 696393))) (node (node (lf 13758472325) (lf 3424565) (lf 15570108464) (lf 13758472325)) (node (lf 128105521160329) (lf 105564055650368) (lf 128105521160329) (lf 128105521160329)) (node (lf 565315) (lf 918821190637289502) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 936833944711200790) (lf 1876131) (lf 1876131))) (node (node (lf 86321931657349) (lf 3178861) (lf 7305739405685070168100) (lf 86321931657349)) (node (lf 1071961176664260750) (lf 7379409281792660979736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 110514274869385) (lf 7527136367765052981292) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 936856485035114564) (lf 7315742763) (lf 7315742763))) (node (node (lf 101715094446217) (lf 810737553593761820) (lf 7674737355146901635140) (lf 101715094446217)) (node (lf 93696104703966975552176150) (lf 963853888912998424) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 7896107282434980642868) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 936823494652854280) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335429) (lf 974965) (lf 1153055654153191432) (lf 1335429)) (node (lf 1279055281468424204) (lf 1008892084880957468) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 9076626847213796245654) (lf 756690504540028956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 46734814781461) (lf 7896125297933001785398) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 10268778631) (lf 3277079) (lf 134150485868566) (lf 10268778631)) (node (lf 127005875314855) (lf 819750800632234030) (lf 127005875314855) (lf 127005875314855)) (node (lf 499765) (lf 6420241643651337650206) (lf 499765) (lf 499765)) (node (lf 1663131) (lf 747682759690207244) (lf 1663131) (lf 1663131))) (node (node (lf 11745353871) (lf 3195205) (lf 134153572876356) (lf 11745353871)) (node (lf 24741897609229) (lf 112155421147171) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377182341) (lf 8264925063722461151272) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564517) (lf 16510050422) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830836387863) (lf 3441021) (lf 1098969576328527910) (lf 47830836387863)) (node (lf 16308953267) (lf 7527046284777389129752) (lf 16308953267) (lf 16308953267)) (node (lf 42336231399437) (lf 7084360467899201519662) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 1108013062084804712) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 4630585349) (lf 17249001663) (lf 6789077437138304417806) (lf 4630585349)) (node (lf 122606218043535) (lf 918841536971112478) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543157) (lf 7379481341585722294300) (lf 4362543157) (lf 4362543157)) (node (lf 6376054855) (lf 8265060184905422045248) (lf 6376054855) (lf 6376054855))) (node (node (lf 1006739467) (lf 3227941) (lf 1153056754604359702) (lf 1006739467)) (node (lf 26940786663433) (lf 1008913530592428078) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309023) (lf 7822203200455068467230) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 85221681004558) (lf 15101321431) (lf 15101321431))) (node (node (lf 3422740499) (lf 3457359) (lf 134155988795496) (lf 3422740499)) (node (lf 1062952877763674276) (lf 123158389325902) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1035945575462789314) (lf 7822338313941447966760) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 828753601303609382) (lf 7047274567) (lf 7047274567))) (node (node (lf 118207768879239) (lf 810731500307120152) (lf 882806686598234160) (lf 118207768879239)) (node (lf 93091568025198314593222676) (lf 7379508360984463310872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121509793800333) (lf 8265006131814288850990) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936169) (lf 7674521149379438624776) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 13221798021) (lf 3293443) (lf 6789149494732342476814) (lf 13221798021)) (node (lf 29140078370853) (lf 918826693899681832) (lf 29140078370853) (lf 29140078370853)) (node (lf 101716973658265) (lf 819740899323330588) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510272597) (lf 954875276826361932) (lf 6510272597) (lf 6510272597))) (node (node (lf 42334217805837) (lf 3457327) (lf 108862791794726) (lf 42334217805837)) (node (lf 89464347826474012186542088) (lf 107214598160438) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1441187619047702584) (lf 8264961087021922041886) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652176) (lf 882790749048438804) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 46732801155093) (lf 3408225) (lf 8781397866791225835556) (lf 46732801155093)) (node (lf 91276186993368266130636814) (lf 7084252369413516525592) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416069) (lf 7379508371979579588652) (lf 5436416069) (lf 5436416069)) (node (lf 15503777959) (lf 130852286480432) (lf 15503777959) (lf 15503777959))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 1099005860212703280) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 7896071238244798824472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61028197523471) (lf 819754093462863924) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 1153011673687425032) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355786375) (lf 3195149) (lf 130851816718356) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 900827139401121836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548459) (lf 7896125283639350624284) (lf 1548459) (lf 1548459)) (node (lf 6510157849) (lf 85221278351368) (lf 6510157849) (lf 6510157849))) (node (node (lf 95118293049477) (lf 3473719) (lf 16509747248) (lf 95118293049477)) (node (lf 1044936279962468488) (lf 963875879145439267) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1614019) (lf 954849988058923038) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 140747891458070) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235077) (lf 3342701) (lf 7305793448880598712356) (lf 117108257235077)) (node (lf 35737416622121) (lf 7895918115857467949080) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107132035269) (lf 8265006130714777223212) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 1098986071620747332) (lf 16040943787) (lf 16040943787))) (node (node (lf 828746454143238280) (lf 878301993364799516) (lf 8560226106682844512324) (lf 828746454143238280)) (node (lf 135802102669491) (lf 8265105198911463276568) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101206729) (lf 7896125296833490157620) (lf 15101206729) (lf 15101206729)) (node (lf 134706416615604) (lf 8560117987306438590472) (lf 134706416615604) (lf 134706416615604)))))) (node (node (node (node (node (lf 155653) (lf 2023543) (lf 8560172030501967134728) (lf 155653)) (node (lf 253979) (lf 900827138327379996) (lf 9002947965552190685254) (lf 253979)) (node (lf 135802102669479) (lf 6715326497336932417564) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933395) (lf 7896161325630509187124) (lf 5704933395) (lf 5704933395))) (node (node (lf 13355901063) (lf 3211535) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 56628003282983) (lf 94563235029036) (lf 56628003282983) (lf 56628003282983)) (node (lf 1466539) (lf 7896161312436369653788) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 1044920334828765192) (lf 778267) (lf 778267))) (node (node (lf 43432789794827) (lf 3506491) (lf 127555697705016) (lf 43432789794827)) (node (lf 90068884478223274941366282) (lf 1008911876090257472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412161093) (lf 8265105202209998159902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 12349300792) (lf 1990819) (lf 1990819))) (node (node (lf 117110136283269) (lf 3342703) (lf 8707755005684329529380) (lf 117110136283269)) (node (lf 1369129474381414440) (lf 7084306412609045069848) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 936859236700815496) (lf 8265042159511796252716) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315693645) (lf 1062958374113345606) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1597575) (lf 958569) (lf 9395634188) (lf 1597575)) (node (lf 990878240020267148) (lf 878296495940796446) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 31339772813353) (lf 6715389547731715719196) (lf 31339772813353) (lf 31339772813353)) (node (lf 117112149942421) (lf 7896161326730020814902) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 10268778629) (lf 3473693) (lf 7231862349700968775702) (lf 10268778629)) (node (lf 6715398561535624495238) (lf 918829986595848227) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559213) (lf 7527046288075924013086) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 936833944040112140) (lf 14832804045) (lf 14832804045))) (node (node (lf 14026907785) (lf 3162439) (lf 129755660517446) (lf 14026907785)) (node (lf 59926672416781) (lf 963882483530252364) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 8264952085320225423400) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 828752501791981604) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832446984199) (lf 98966985793588) (lf 9002839861568947552294) (lf 47832446984199)) (node (lf 29140480991253) (lf 6641611576436974796824) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928551661581) (lf 8264952088618760306734) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648378493358686254) (lf 1099009161364930670) (lf 1648378493358686254) (lf 1648378493358686254)))) (node (node (node (lf 4630683653) (lf 140753998954686) (lf 129751902421006) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 954870333990141982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362543145) (lf 8264925057125391384604) (lf 4362543145) (lf 4362543145)) (node (lf 65426781003799) (lf 8265096213702441074752) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 13624254603) (lf 3211559) (lf 108862657576996) (lf 13624254603)) (node (lf 31339370061861) (lf 107214463942708) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581247) (lf 7379508364282998194206) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 1062934733740933134) (lf 1826975) (lf 1826975))) (node (node (lf 12013723795) (lf 3342675) (lf 17181802604) (lf 12013723795)) (node (lf 1433647) (lf 1008922871206674499) (lf 1433647) (lf 1433647)) (node (lf 1646665) (lf 8265096200508301541416) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1062940781927301158) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615985488007) (lf 864774695835664408) (lf 1071957873766367280) (lf 100615985488007)) (node (lf 103916265447589) (lf 8264952076524132401176) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898132620) (lf 7896125293534955274286) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919761) (lf 107761266884616) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 1153022669206519822) (lf 2617319431)) (node (lf 99517413531813) (lf 1008898686447255592) (lf 99517413531813) (lf 99517413531813)) (node (lf 833265998702641304) (lf 864776895597117468) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794711) (lf 8265105227498765598796) (lf 794711) (lf 794711))) (node (node (lf 10537246859) (lf 3309873) (lf 134151559610406) (lf 10537246859)) (node (lf 128104447402149) (lf 1008906378532118582) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728441) (lf 7896071241543333707806) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 1071941933398343700) (lf 876647) (lf 876647))) (node (node (lf 83418980840614172431630340) (lf 3260771) (lf 891802890870849572) (lf 83418980840614172431630340)) (node (lf 131403384971431) (lf 8264843990133075312664) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 8264952087519248678956) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 891813891691561016) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677893641) (lf 1008913529116033048) (lf 140753863868464) (lf 1677893641)) (node (lf 34638441930791) (lf 7896107267041817853976) (lf 34638441930791) (lf 34638441930791)) (node (lf 44535523156041) (lf 864790089736650804) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548871) (lf 16577880247) (lf 8560181037701221892104) (lf 548871)) (node (lf 1302683) (lf 954852741669879836) (lf 1153055658313941062) (lf 1302683)) (node (lf 135801968418967) (lf 711654508266242076) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 7527136373262611120182) (lf 14295916691) (lf 14295916691))) (node (node (lf 40134926082057) (lf 3178773) (lf 8560226080294565445652) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 963864884029186092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548349) (lf 6420223629252828135454) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 1107970729612066824) (lf 1810635) (lf 1810635))) (node (node (lf 9961448981879698046982) (lf 3408193) (lf 135252279214136) (lf 9961448981879698046982)) (node (lf 11745452171) (lf 109964249645128) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115941660810297348) (lf 8264916056523206393896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 13959913552) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230218758660702340) (lf 3424633) (lf 9003074047650059616292) (lf 7822230218758660702340)) (node (lf 3691405331) (lf 7822176175558769311768) (lf 3691405331) (lf 3691405331)) (node (lf 1044949476249731208) (lf 8265060173910305767468) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726093) (lf 140750777180230) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1335443) (lf 1693418338862825528) (lf 6789140486433576091660) (lf 1335443)) (node (lf 1302559) (lf 819741998096760862) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 774704903049543708) (lf 35737953558553) (lf 35737953558553)) (node (lf 990909030104334484) (lf 900825483825446976) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 110511187370117) (lf 3408159) (lf 7305739397988488773654) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 107214061289518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12684992669) (lf 8264916051025648255006) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1098963530625744908) (lf 1826911) (lf 1826911))) (node (node (lf 13959807116) (lf 3293511) (lf 17181491270) (lf 13959807116)) (node (lf 90673421238059478307651596) (lf 1008918479804039244) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 56630687948871) (lf 7896026211044618059816) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 87421443301523) (lf 878287699444989976) (lf 1153035864956862502) (lf 87421443301523)) (node (lf 64325255864357) (lf 7527055291976643887128) (lf 64325255864357) (lf 64325255864357)) (node (lf 12249124496039062568972) (lf 819750794927980590) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 6051171642093026263048) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074084997) (lf 2105537) (lf 6125057700878335901710) (lf 11074084997)) (node (lf 352291) (lf 1008893184392585246) (lf 352291) (lf 352291)) (node (lf 101717107974313) (lf 810733700068573212) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 8265060189303468556360) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1155085) (lf 3375401) (lf 130852890460196) (lf 1155085)) (node (lf 57728185999397) (lf 963869287243235380) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819226783) (lf 7896017198347805163550) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490641) (lf 140747891392526) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1220629) (lf 3391835) (lf 17181868148) (lf 1220629)) (node (lf 34637904994343) (lf 1008923977362178134) (lf 34637904994343) (lf 34637904994343)) (node (lf 40136939708425) (lf 7084333445201925619756) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 101158828245019) (lf 15638257863) (lf 15638257863))) (node (node (lf 6715326495144419672198) (lf 918823944382414872) (lf 891820483057057840) (lf 6715326495144419672198)) (node (lf 134702591025301) (lf 819738700300075032) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535523139599) (lf 1008901980485697582) (lf 44535523139599) (lf 44535523139599)) (node (lf 140753462198480) (lf 134149546344456) (lf 140753462198480) (lf 140753462198480)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 90169885884436) (lf 4764852231)) (node (lf 125906229469349) (lf 878297596391964716) (lf 125906229469349) (lf 125906229469349)) (node (lf 499739) (lf 7527172387765978988572) (lf 499739) (lf 499739)) (node (lf 6510256201) (lf 8265105231896812109908) (lf 6510256201) (lf 6510256201))) (node (node (lf 112710479093899) (lf 3309875) (lf 13153894448) (lf 112710479093899)) (node (lf 101716168319113) (lf 900827140743299136) (lf 101716168319113) (lf 101716168319113)) (node (lf 140750441922748) (lf 7822320294045380313118) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925349) (lf 85222217875478) (lf 1925349) (lf 1925349))) (node (node (lf 99516339626131) (lf 3228009) (lf 1107975676205858852) (lf 99516339626131)) (node (lf 855780147877691534) (lf 6641539518842936737816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7047028745) (lf 7896026213243641315372) (lf 7047028745) (lf 7047028745)) (node (lf 15638012073) (lf 1098979474550980664) (lf 15638012073) (lf 15638012073))) (node (node (lf 84122774184073) (lf 878296495806578716) (lf 9076897063737167347768) (lf 84122774184073)) (node (lf 93694038668630720082395158) (lf 7896125281440327368728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1513254010252525640) (lf 7527172400960118521908) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958549) (lf 828737101985349640) (lf 958549) (lf 958549))))) (node (node (node (node (lf 1106053) (lf 16577650871) (lf 9002947931467330224136) (lf 1106053)) (node (lf 33537050976269) (lf 963856087936163868) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010591510958326464662) (lf 6715371533333206204444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 900819986267308086) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 79791760605869319544422404) (lf 3326229) (lf 101165136543766) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 1008913530458210348) (lf 96218610196615) (lf 96218610196615)) (node (lf 532541) (lf 7822176178857304195102) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 698140415009931276) (lf 1826971) (lf 1826971))) (node (node (lf 11745222795) (lf 3522881) (lf 127556503011396) (lf 11745222795)) (node (lf 1417261) (lf 1008916278633300040) (lf 1417261) (lf 1417261)) (node (lf 117111478853765) (lf 7527055300772736909352) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 16375513115) (lf 7315693637) (lf 7315693637))) (node (node (lf 17044108140563) (lf 3375485) (lf 891803990382477350) (lf 17044108140563)) (node (lf 12148170899) (lf 6641602569237720039448) (lf 12148170899) (lf 12148170899)) (node (lf 15772246155) (lf 8265096202707324796972) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 140751448268880) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 872488965) (lf 208914994790460) (lf 1098955282677366796) (lf 872488965)) (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 3825655833) (lf 6641611578635998052380) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653250196) (lf 918839882334961728) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 110512261243017) (lf 3522847) (lf 9002947939163911618582) (lf 110512261243017)) (node (lf 22542605918217) (lf 963865988708352046) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 7379481342685233922078) (lf 4362592303) (lf 4362592303)) (node (lf 6376054863) (lf 10403037198) (lf 6376054863) (lf 6376054863))) (node (node (lf 1543675923) (lf 3490125) (lf 134154378182736) (lf 1543675923)) (node (lf 130303739076749) (lf 117653516173379) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 900812289685913640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1107975678689460260) (lf 1892455) (lf 1892455))) (node (node (lf 100615985504407) (lf 774702703288090648) (lf 1153052357631524902) (lf 100615985504407)) (node (lf 93091568025198314593337380) (lf 8264925054926368129048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 7527136368864564609070) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960233) (lf 7231790284410349322248) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 13221601413) (lf 3195139) (lf 7305649321597894688782) (lf 13221601413)) (node (lf 1400995) (lf 783718705078321192) (lf 1400995) (lf 1400995)) (node (lf 101717107875993) (lf 7084369465202851627036) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108003719927611542) (lf 7896161336625625464904) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 24740957888517) (lf 3391789) (lf 11140464678) (lf 24740957888517)) (node (lf 57727649128457) (lf 864791188308672547) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356228145) (lf 819741998834958366) (lf 35738356228145) (lf 35738356228145)) (node (lf 140752589668572) (lf 747682760227078164) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 15944596496389) (lf 3539291) (lf 7305658340891777351716) (lf 15944596496389)) (node (lf 25841409253391) (lf 6420169582758764707864) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028807) (lf 7895990184446622285868) (lf 7047028807) (lf 7047028807)) (node (lf 16040911015) (lf 114359611818032) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026205551489900678) (lf 107212584894488) (lf 140750776483888) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 7527136356769936703512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 61028331806735) (lf 7084369478396991160372) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679251) (lf 6789140484234552836104) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 107762072190996) (lf 9597689991)) (node (lf 125906229436549) (lf 864785697394393132) (lf 125906229436549) (lf 125906229436549)) (node (lf 11584834534455200006170) (lf 8265042150715703230492) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5704851481) (lf 10402988040) (lf 5704851481) (lf 5704851481))) (node (node (lf 11611119757) (lf 3359031) (lf 15838576688) (lf 11611119757)) (node (lf 828755251310133384) (lf 954868685058244672) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1044920335768289302) (lf 1925351) (lf 1925351))) (node (node (lf 99516339658901) (lf 3195245) (lf 8560118002699601379364) (lf 99516339658901)) (node (lf 1071961176664227982) (lf 7526983234382605828120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 128107132035271) (lf 864785691690139692) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1044942876092203076) (lf 16040960235) (lf 16040960235))) (node (node (lf 828746454143238280) (lf 878300893853155356) (lf 8560181070686570725444) (lf 828746454143238280)) (node (lf 93696104730989123407757334) (lf 1008889885857792024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432137) (lf 8265042163909842763828) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 1044909887320358920) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1597573) (lf 7986913337) (lf 6051171644292049518604) (lf 1597573)) (node (lf 103914386137229) (lf 1008913529384468508) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 7822176177757792567324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433477) (lf 8265060179407863906358) (lf 7852433477) (lf 7852433477))) (node (node (lf 11342520455) (lf 3408153) (lf 135249997512726) (lf 11342520455)) (node (lf 100617059360903) (lf 864786796906020910) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094009373) (lf 6641602572536254922782) (lf 4094009373) (lf 4094009373)) (node (lf 999920077649821850) (lf 85221546786828) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 783713206178758790) (lf 3227973) (lf 135253084520516) (lf 783713206178758790)) (node (lf 59926403964965) (lf 112161125417036) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172896167502018) (lf 6715425583125804515368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 2097179) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447000599) (lf 3473789) (lf 140748628820006) (lf 47832447000599)) (node (lf 16308920467) (lf 774702704026288152) (lf 16308920467) (lf 16308920467)) (node (lf 59928551710733) (lf 7379508373079091216430) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 1071986464089030764) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1409392645) (lf 17248936127) (lf 90169483231246) (lf 1409392645)) (node (lf 855771350710796430) (lf 86866653634590) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 31339638497305) (lf 7527055294175667142684) (lf 31339638497305) (lf 31339638497305)) (node (lf 7986667591) (lf 954868679756595264) (lf 7986667591) (lf 7986667591))) (node (node (lf 5033271307) (lf 3260709) (lf 91270471270436) (lf 5033271307)) (node (lf 57727649128487) (lf 819754099167117364) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 7895990176750040891422) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 882790748645785614) (lf 1843423) (lf 1843423))) (node (node (lf 5570224147) (lf 3539279) (lf 135255500439656) (lf 5570224147)) (node (lf 1062944631225090188) (lf 963886879429279828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 963880284776317062) (lf 7896125290236420390952) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 882796796832153638) (lf 7047274535) (lf 7047274535))) (node (node (lf 118209782161559) (lf 819744752580083736) (lf 891813885987192880) (lf 118209782161559)) (node (lf 101716973740197) (lf 7527082313574408159256) (lf 101716973740197) (lf 101716973740197)) (node (lf 130305886822541) (lf 7896107279136445759534) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 90169080578056) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 1153012773601722382) (lf 7231862348606289805445)) (node (lf 55528357437477) (lf 918841537642201128) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288604825) (lf 7896026204447548293148) (lf 106115288604825) (lf 106115288604825)) (node (lf 5839167561) (lf 963882476215320652) (lf 5839167561) (lf 5839167561))) (node (node (lf 9887652997285959254020) (lf 3506479) (lf 114360350015526) (lf 9887652997285959254020)) (node (lf 89464347826477860678582280) (lf 954863187500105782) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1441187619047702576) (lf 7379562407478526738462) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 891797948303196180) (lf 843877) (lf 843877))) (node (node (lf 29139004465157) (lf 3490145) (lf 9002758795676143108132) (lf 29139004465157)) (node (lf 91277957943850287122169894) (lf 7526974227183351070744) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874309) (lf 7527082324569524437036) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 134150821412912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1677910037) (lf 963853888912908312) (lf 140753058463792) (lf 1677910037)) (node (lf 9002857885867424645268) (lf 8265006119719660945432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 100949364644900102929465414) (lf 7822239241346715402292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880275) (lf 747672308155727880) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10134610055) (lf 3244301) (lf 134150351650836) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 918828887084204067) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548443) (lf 8265060165114212745244) (lf 1548443) (lf 1548443)) (node (lf 794649) (lf 828747552714588168) (lf 794649) (lf 794649))) (node (node (lf 112710479093893) (lf 3522871) (lf 2097200) (lf 112710479093893)) (node (lf 1044936279962452104) (lf 963875884313002048) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1630403) (lf 963857187447881758) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 11007123492) (lf 1990891) (lf 1990891))) (node (node (lf 117110136316053) (lf 3162479) (lf 8560172045895129923620) (lf 117110136316053)) (node (lf 35737416605737) (lf 8264852997332330070040) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912455598217) (lf 7527172396562072010796) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458493610) (lf 1107993270875504708) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 101165338640520) (lf 864780749122306076) (lf 9002947964452679057476) (lf 101165338640520)) (node (lf 105015777091751) (lf 6198817663272125448220) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 8265060178308352278580) (lf 15101206729) (lf 15101206729)) (node (lf 134706416484532) (lf 8707691939896383438856) (lf 134706416484532) (lf 134706416484532)))))) (node (node (node (node (node (lf 548869) (lf 7986798647) (lf 9002893888271801679880) (lf 548869)) (node (lf 221203) (lf 918820090991370268) (lf 9076843028238220197958) (lf 221203)) (node (lf 135802102669463) (lf 7084261378811794538524) (lf 135802102669463) (lf 135802102669463)) (node (lf 102158438002440724053245970) (lf 8265096207105371308084) (lf 102158438002440724053245970) (lf 102158438002440724053245970))) (node (node (lf 13356032135) (lf 3244303) (lf 140747420860436) (lf 13356032135)) (node (lf 30239724199943) (lf 107213927071788) (lf 30239724199943) (lf 30239724199943)) (node (lf 1466523) (lf 8265096193911231774748) (lf 1466523) (lf 1466523)) (node (lf 1558297153620230170) (lf 1062934733338279944) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 43433863536651) (lf 3522875) (lf 129754720993336) (lf 43433863536651)) (node (lf 11745468587) (lf 1008913531800387648) (lf 11745468587) (lf 11745468587)) (node (lf 55531042086981) (lf 6420241649148895789096) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 13153894427) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6641530511650192507012) (lf 3482023) (lf 9076689887159191650340) (lf 6641530511650192507012)) (node (lf 1466419) (lf 7379454317788934766616) (lf 1466419) (lf 1466419)) (node (lf 8560226109437932765320) (lf 918828887218683948) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693613) (lf 1071965573368102982) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1204363) (lf 7852597305) (lf 101164465455116) (lf 1204363)) (node (lf 990895282651873428) (lf 783715955963707422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 31339772813337) (lf 7084324429206577840156) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510330671253) (lf 8265096208204882935862) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 11342520453) (lf 3490077) (lf 828744798566744086) (lf 11342520453)) (node (lf 8486322024707362447522) (lf 918829992434565166) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559197) (lf 774706002561171486) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 1044920335097200652) (lf 14832803997) (lf 14832803997))) (node (node (lf 9530605704) (lf 3211591) (lf 130855172161606) (lf 9530605704)) (node (lf 59926403915789) (lf 1008918473160097827) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 7084369471799921393704) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 882795697320525860) (lf 16443613413) (lf 16443613413))) (node (node (lf 84023517546408279848181778) (lf 105564055560256) (lf 9076626837863919976486) (lf 84023517546408279848181778)) (node (lf 64324987412517) (lf 6715398552731947221016) (lf 64324987412517) (lf 64324987412517)) (node (lf 12249124497688531386436) (lf 7084369475098456277038) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958123) (lf 1108016360619688046) (lf 1958123) (lf 1958123)))) (node (node (node (lf 4630814725) (lf 140753462083774) (lf 130851414065166) (lf 4630814725)) (node (lf 1335331) (lf 963857187447791646) (lf 1335331) (lf 1335331)) (node (lf 4362543129) (lf 7084360458003596869660) (lf 4362543129) (lf 4362543129)) (node (lf 65426780905495) (lf 8265105220901695832128) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 11476787339) (lf 3227943) (lf 114360215797796) (lf 11476787339)) (node (lf 26940786647049) (lf 954862087988478004) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819292335) (lf 7527082316872943042590) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1071941932995690510) (lf 1843297) (lf 1843297))) (node (node (lf 14161207443) (lf 3424599) (lf 135255903092846) (lf 14161207443)) (node (lf 26941189349415) (lf 1008922877850550356) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120453701) (lf 8265105207707556298792) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532423) (lf 900809545872900120) (lf 1098979471933243440) (lf 118208171532423)) (node (lf 103916265447573) (lf 7084369463003828371480) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707854107422429315212) (lf 8265060175009817395246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248886993) (lf 108860778528776) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 1153035863346249742) (lf 4764803079)) (node (lf 95119098552453) (lf 1008898681950724136) (lf 95119098552453) (lf 95119098552453)) (node (lf 864792845495894168) (lf 7822284264148849655836) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510272537) (lf 963886874261880910) (lf 6510272537) (lf 6510272537))) (node (node (lf 11610988683) (lf 3326257) (lf 135251071254566) (lf 11610988683)) (node (lf 101716168335497) (lf 1008913531129298998) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115624304824) (lf 8265006123018195828766) (lf 106115624304824) (lf 106115624304824)) (node (lf 843811) (lf 10403102742) (lf 843811) (lf 843811))) (node (node (lf 86321931657363) (lf 3309923) (lf 1044925280483147812) (lf 86321931657363)) (node (lf 131403384971407) (lf 6198817661073102192664) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047094345) (lf 7084369473998944649260) (lf 7047094345) (lf 7047094345)) (node (lf 15638257833) (lf 1044936279022436408) (lf 15638257833) (lf 15638257833))) (node (node (lf 3825410069) (lf 734173611149213724) (lf 140753998102576) (lf 3825410069)) (node (lf 31339772698647) (lf 8265042148516679974936) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412365) (lf 7822284277342989189172) (lf 53331750412365) (lf 53331750412365)) (node (lf 958579) (lf 8707610875103090622472) (lf 958579) (lf 958579))))) (node (node (node (node (lf 155659) (lf 135805995245751) (lf 9002902895471056437256) (lf 155659)) (node (lf 1269907) (lf 954848888547205148) (lf 9076897090125446414440) (lf 1269907)) (node (lf 105015642742935) (lf 7822131141761518780444) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309215443) (lf 7822284278442500816950) (lf 16309215443) (lf 16309215443))) (node (node (lf 9740061028098481635332) (lf 3195157) (lf 1153055654958497812) (lf 9740061028098481635332)) (node (lf 88859811120682653817520134) (lf 1008900880973791267) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575925) (lf 7379454321087469649950) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 140747891343368) (lf 1810587) (lf 1810587))) (node (node (lf 9961593105863866925062) (lf 3440961) (lf 17181376568) (lf 9961593105863866925062)) (node (lf 15772016811) (lf 954873083104755784) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943859833552900) (lf 6641611585233067819048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 15570526312) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 1153055656032239652) (lf 7822230220957683957892)) (node (lf 7717969971) (lf 7895963151853741735960) (lf 7717969971) (lf 7717969971)) (node (lf 5302231115) (lf 963864884029276204) (lf 5302231115) (lf 5302231115)) (node (lf 15906726061) (lf 1044949473161969744) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1597587) (lf 208914994790460) (lf 7305649320498383061004) (lf 1597587)) (node (lf 10551816850382935736334) (lf 864780749256523806) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362543159) (lf 7822194192156302082076) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269653364884) (lf 7822320312737077985344) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 11342651529) (lf 3440927) (lf 9076626829067826954262) (lf 11342651529)) (node (lf 1384489) (lf 954858784151683107) (lf 1384489) (lf 1384489)) (node (lf 864795044384964764) (lf 6641611579735509680158) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 1107970729880502284) (lf 6510338135) (lf 6510338135))) (node (node (lf 13959807112) (lf 3342663) (lf 127557308317776) (lf 13959807112)) (node (lf 90673421238057828838834188) (lf 116553870327843) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834057990151) (lf 8264961092519480180776) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 1062939682415673380) (lf 16443547813) (lf 16443547813))) (node (node (lf 100615582834835) (lf 711652308504789016) (lf 9003056034351061729318) (lf 100615582834835)) (node (lf 64325255864341) (lf 783709903281045528) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886871749) (lf 7822239238048180518958) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958063) (lf 6124958618387998687240) (lf 1958063) (lf 1958063)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 738668407435853838) (lf 13221568645)) (node (lf 417827) (lf 1008913529518686238) (lf 417827) (lf 417827)) (node (lf 101717107974297) (lf 7822230220953321111580) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951430) (lf 954873077803106376) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 24740957888523) (lf 3457321) (lf 134151425392676) (lf 24740957888523)) (node (lf 57727112224777) (lf 1008905283517022260) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564847) (lf 8264952079822667284510) (lf 1564847) (lf 1564847)) (node (lf 141302345474257) (lf 698140415546802196) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 15944596496403) (lf 3440987) (lf 17181884534) (lf 15944596496403)) (node (lf 26941189316623) (lf 5829873772398985314328) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416071) (lf 7379481350381815316524) (lf 5436416071) (lf 5436416071)) (node (lf 15638257831) (lf 101165472088112) (lf 15638257831) (lf 15638257831))) (node (node (lf 7895918115861830975622) (lf 918817891968114712) (lf 1098986069003108400) (lf 7895918115861830975622)) (node (lf 134702859460757) (lf 7822239225953552613400) (lf 134702859460757) (lf 134702859460757)) (node (lf 61028331806791) (lf 7896161322331974303790) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753462165712) (lf 135249057988616) (lf 140753462165712) (lf 140753462165712)))) (node (node (node (lf 2617434119) (lf 3227913) (lf 91269397528596) (lf 2617434119)) (node (lf 125905424130181) (lf 810742501865848876) (lf 125905424130181) (lf 125905424130181)) (node (lf 516147) (lf 900805692616146972) (lf 516147) (lf 516147)) (node (lf 794709) (lf 698134917183275016) (lf 794709) (lf 794709))) (node (node (lf 10537246853) (lf 3375413) (lf 13288128560) (lf 10537246853)) (node (lf 128105521160357) (lf 918839888039215168) (lf 128105521160357) (lf 128105521160357)) (node (lf 140750441922744) (lf 7896107270340352737310) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990885) (lf 882790749182656534) (lf 1990885) (lf 1990885))) (node (node (lf 117108525670547) (lf 3309929) (lf 140748494602276) (lf 117108525670547)) (node (lf 1071961176664260774) (lf 6715326495137909162008) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912455614661) (lf 8264961094718503436332) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 140749837656120) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094462613) (lf 783715955829489692) (lf 1153055657374416952) (lf 101715094462613)) (node (lf 93696104730989123407855654) (lf 8265060162915189489688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1513262256791076936) (lf 900818886755680308) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 958517) (lf 882780298319101960) (lf 958517) (lf 958517))))) (node (node (node (node (lf 1138821) (lf 1112522164304265398) (lf 1153049057083326472) (lf 1138821)) (node (lf 10478020865789331144716) (lf 963877533110681628) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9076653869361651925158) (lf 7084306414808068325404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 8265042165009354391606) (lf 1744981) (lf 1744981))) (node (node (lf 9740205152083657170950) (lf 3162391) (lf 108861718052886) (lf 9740205152083657170950)) (node (lf 127005338443943) (lf 810743593928343587) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074925) (lf 7895963155152276619294) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 10403020812) (lf 1728715) (lf 1728715))) (node (node (lf 10671480967) (lf 3547567) (lf 129755526299716) (lf 10671480967)) (node (lf 26941055131685) (lf 1008916274136809539) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377247941) (lf 783718699374067752) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 16375832692) (lf 7315693605) (lf 7315693605))) (node (node (lf 17044108140551) (lf 3391869) (lf 936839987327270950) (lf 17044108140551)) (node (lf 16308936883) (lf 6715389545532692463640) (lf 16308936883) (lf 16308936883)) (node (lf 1053954476615417994) (lf 8265105209906579554348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906480301) (lf 1062977065811017832) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1409359877) (lf 17249001711) (lf 8707691942095406694412) (lf 1409359877)) (node (lf 86441664369572064459407374) (lf 918821190502735902) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953542185) (lf 6715398554930970476572) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 7822338327135587500096) (lf 1761367) (lf 1761367))) (node (node (lf 7379454317793297612932) (lf 3178789) (lf 9076843001849941131286) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 1008901984982138926) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 7527055295275178770462) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815))) (node (node (lf 3422724115) (lf 3359055) (lf 135253889826896) (lf 3422724115)) (node (lf 130304812884109) (lf 117660831105102) (lf 130304812884109) (lf 130304812884109)) (node (lf 127008023060679) (lf 7896107275837910876200) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 140748495478820) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171548823) (lf 783715955561054232) (lf 9076897053841562697766) (lf 118208171548823)) (node (lf 93091568025198314593337364) (lf 6715425574329711493144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306155323533) (lf 7822284274044454305838) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248936173) (lf 7674512142180183867400) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 8560027918612425900046) (lf 11074183301)) (node (lf 1466531) (lf 810740302842593320) (lf 1466531) (lf 1466531)) (node (lf 106115288703145) (lf 7379517370382741323804) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568553853078) (lf 8265096218100487585864) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 42333143932933) (lf 3457325) (lf 101166210285606) (lf 42333143932933)) (node (lf 57728185999369) (lf 864791194952532022) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 7822239229252087496734) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942032) (lf 85222083657748) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 29139004497941) (lf 3318163) (lf 8560036937906308562980) (lf 29139004497941)) (node (lf 34637770711055) (lf 6641530511643681980440) (lf 34637770711055) (lf 34637770711055)) (node (lf 4899528713) (lf 8264925065921484406828) (lf 4899528713) (lf 4899528713)) (node (lf 16577781959) (lf 127553751547952) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551422750854) (lf 954852741401444376) (lf 1098992666072973360) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 864774696573861912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 43435743043599) (lf 7379517383576880857140) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 8707601867903835865096) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134560903) (lf 3457291) (lf 114359142055956) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564861) (lf 918820091125661724) (lf 1564861) (lf 1564861)) (node (lf 696345) (lf 738675560167014408) (lf 696345) (lf 696345))) (node (node (lf 13758603405) (lf 3408183) (lf 15972810800) (lf 13758603405)) (node (lf 1044936279962468516) (lf 954868679756505152) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 614467) (lf 7896125284738862252062) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1071941933532561430) (lf 1990887) (lf 1990887))) (node (node (lf 117108525703317) (lf 3244397) (lf 8707691955289546227748) (lf 117108525703317)) (node (lf 26941189365801) (lf 711652309242986520) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912455614601) (lf 7822284272944942678060) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 1062957274601717828) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122707067016) (lf 819744752848519196) (lf 9002902928456405270596) (lf 84122707067016)) (node (lf 101717107957927) (lf 7896161310237346398232) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206733) (lf 918833285265195060) (lf 15101206733) (lf 15101206733)) (node (lf 134705544077493) (lf 1098953083654111240) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1138823) (lf 974953) (lf 675616913140924428) (lf 1138823)) (node (lf 121506572181645) (lf 756694358199435294) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 8264898035527627112476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704818709) (lf 954863182198456374) (lf 5704818709) (lf 5704818709))) (node (node (lf 13490004103) (lf 3375389) (lf 17181098006) (lf 13490004103)) (node (lf 127005875364007) (lf 900815587817930787) (lf 127005875364007) (lf 127005875364007)) (node (lf 499757) (lf 6715389548831227346974) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 828747552983023628) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722761) (lf 3260741) (lf 17181474884) (lf 9597722761)) (node (lf 59926403964941) (lf 954875276826345539) (lf 59926403964941) (lf 59926403964941)) (node (lf 7822338331541218279556) (lf 7084360464600666636328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 2097307) (lf 15906709733) (lf 15906709733))) (node (node (lf 30238650327059) (lf 3506557) (lf 7674674288259443916838) (lf 30238650327059)) (node (lf 8929043885775664726162) (lf 7822194189957278826520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162629) (lf 7527082325669036064814) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648378493627318318) (lf 1099008061853302892) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 2483134469) (lf 16577847487) (lf 91268994875406) (lf 2483134469)) (node (lf 999886538786652302) (lf 107212987547678) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 3825639465) (lf 783712102304301084) (lf 3825639465) (lf 3825639465)) (node (lf 5839052823) (lf 963875879145553984) (lf 5839052823) (lf 5839052823))) (node (node (lf 80396297311661228071944203) (lf 3309861) (lf 11006246948) (lf 80396297311661228071944203)) (node (lf 31338833174537) (lf 864790095440904244) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 8264925058224903012382) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 891797947900542990) (lf 15101321375) (lf 15101321375))) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 17181769832) (lf 82814444134824463330082835)) (node (lf 1062952877763674252) (lf 963886874261880899) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1035937878814244998) (lf 8265060171711282511912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231))) (node (node (lf 100615985488019) (lf 819738699561877528) (lf 936849882931986480) (lf 100615985488019)) (node (lf 101716973740181) (lf 810731501045317656) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132676) (lf 8265042160611307880494) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248936145) (lf 91268592222216) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 1105927) (lf 3326211) (lf 828740400520232974) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 92369916117032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084382990303170461848) (lf 8264961085922410414108) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 712789) (lf 1008918473160114252) (lf 712789) (lf 712789))) (node (node (lf 9887797112474035109892) (lf 3178801) (lf 127554489745446) (lf 9887797112474035109892)) (node (lf 89464347826477860678565896) (lf 954863182198366262) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1441187619047669808) (lf 7527136360068471586846) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 936833944576983060) (lf 876645) (lf 876645))) (node (node (lf 46731190509573) (lf 3514795) (lf 1153012775078117412) (lf 46731190509573)) (node (lf 91277957943850287122169870) (lf 702645109988229144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120437257) (lf 810742496161595436) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 135250333057072) (lf 1908841) (lf 1908841))) (node (node (lf 31337759301641) (lf 963877532842246168) (lf 1099008059235991600) (lf 31337759301641)) (node (lf 1499191) (lf 7527172385566955733016) (lf 1499191) (lf 1499191)) (node (lf 100948774286038799349235726) (lf 8264961099116549947444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 135249863294996) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 918828892922937388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564851) (lf 954848888547295260) (lf 1564851) (lf 1564851)) (node (lf 598041) (lf 882790748243132424) (lf 598041) (lf 598041))) (node (node (lf 112711552966797) (lf 3359035) (lf 107764488110136) (lf 112711552966797)) (node (lf 1400875) (lf 963875879145463872) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 1008893184392675358) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 11141341222) (lf 1925315) (lf 1925315))) (node (node (lf 99516339626117) (lf 3244399) (lf 9002893903664964468772) (lf 99516339626117)) (node (lf 1369121227842879528) (lf 6420223625954293252120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 128106595131529) (lf 900814488709169196) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 140750642962500) (lf 1941613) (lf 1941613))) (node (node (lf 101165338624136) (lf 864776894858919964) (lf 1153049061109858372) (lf 101165338624136)) (node (lf 105015777091735) (lf 6346391615862070296604) (lf 105015777091735) (lf 105015777091735)) (node (lf 1712329) (lf 954862082686828596) (lf 1712329) (lf 1712329)) (node (lf 1103514964915290292) (lf 1153022668803866632) (lf 1103514964915290292) (lf 1103514964915290292)))))))
set_option maxRecDepth 524288 in
private def p40788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1431e8534a72325a43b1538f89a24e36362824092e321d448489710ec54e2e9408926a713255c4645387a61e25a29c2c35105194e0e37e87f8a63313cc38c861d0a19195e27e85732631195632a86910cad4a9e04392a6a7031824329537f8c3e1432919c4fb24654df63a286470a694dee04a887392ae21ca20ec077016d106e20d847f08394de6390876ea5ff092497f536f84964dba9bbc8c7110f26244435375803200540e65373802a073a9b8c24b057e0a349978094a6df1cf4037828e8a7713f429d536d9302226a369c0810a7d0f76135818507b30f7423c83d88d771a7c35d86d2a4ff021c93f536b836e1b0c329536982ee1a9c3175073892a127c6ac41d583d2079483941d183aa00840e85367a6ce4da486482cb22094da616782d721814d9e7e58fc3059a3ef2840d14d21a60ec484053659f663f341d88fbca6c709440298276a6c310f42128437178d4d7e0a0818690071a7c36947fd90061bbc3fe535d933a235e4c388d6a6b71cc413f46258c4a1a729acc7d90ff510063ec872d0ff5090e23e84770d7e090a1fdc40107f6122a156c4c9099a0ab29abc4c708294d560a081cea6a7212c36c49319262266449c5351921225c212fc249007e0c9c12f534f83060f5a9a6c7750f354d2e42684eca62b11d498a8994a4a70834929869ca69305bc9a1534784a61b6e3ac82ac8db31b6c34486d8920f11d448b890691f3263c47c534589f61cb429286a70c52137a9a1c6a709bd08a61058228a683182c3f1533f84aa0c24018531f80ce4c7a99ed22308ba061a99dc7470a6713d42995339904a20ac8f6533789ea01cc29a53358726122a999c2530eaa1c1a998c28f265f258c435532d85ce1d5403c82a8a657024c45cc8b92653264c43648e39312238a993c763051a4c964b18968a647264446f5321a61e24fa98fc4f50a664c760498925924a2644435531b903243ea98cc04f0a454c5e38387dd0d394c564d188fea62712d426c498d8926136a431c8631319142e279850aa62322dc987c99112494c36986930f21be0ac4864530f85920af485e530da17e43cc15b90d4a6171a3c34d85c0a613092412f5307893620ba982cf1b103e3c3a981c4f30e1e157428540e381c64c0643e88baa5ff0eac388804304c14bf60a08188a5f7134412052f98b1e16a297bc1b70d86091297ac6c509a2211a91ac4c924694bce35285110b814bc6360881510894bbe10284bb033208ca976c205097a042c11a52cf896a4b3a975c49f0f1220ca974c6cb09ba4b9e4ae895f1225090610682408433131442341918406188410c418b831600640c84005801e00142d080de89e30944026872f07960bb413e44ef89e211dc27752e580b2147a42bc86d10ab004c42b8854a5c71de42cb4543810a13f432687570a854b862678848a5bf1c8c28e52dd84a6100c17482aaa5b71c4412f48938996210a42ec85d11254b663ab92d78fb2101c40b52d58736122a969c6a50b894b461c98416a59f125426e52cd8282074a965c4fb04a2016c01852c98c121a72963c57125714b161838338911f264c447497d932225f2763cec70d394b0e398805b0a4124864ab8920a583264c45c52bf8fb2205a95ec3a108c52e062118b80a57715d495cc74d256d49ee0a1848a9183015c1e8818c90c32184460489590c22252065c211019525264c08948915749ec455453d89fa14f295bc4fd0a7d4ad63a9875b06dd4a9e27e92a690d322d4365886912c14ace23d8372a5631acc35c8d90a55f009c0eb529ba53622aa956c86511614aae156875525531d6442452a78eb614fa952c75905554a8e12982aca54305140e6529f8282073294ec4ad044d24de35885df0d9624dc94dc9a312b14a660c0816f00614a5e0b5817b00614a561838372844f1a9c11352938d4a18b2948c4fd0a854a3e27e875b0a854a36129875b05594a2e25384eca51318243195287923a21f64c4887ca50b268c49b4891930222424bbc98912ed4a0e3ec87f8a503264c48d527f8eb60aaa006c00d00021c543c5850b12ee262448e493b9142256a432c865127523564cc88d4a4fb265c4ad527b9346265293cc92112ae22fa90ec6a9243949de479898f114549d648d899312d549ce3f7849b106149c6479898f133549be183836ea4db219c4cf526b819a1dfc9305269932e497a933c4a509cd497e24c925ea4cb1164910526384aa095c2455261860e0cfa92fc7ef10614976259923aa4b7490c26d5259921a22864cc88a0a4af490c26c525584ca12a419c5253828e0902478c99911e1494627f85010d39493e1c483b6a49b05343f2862ea4970e4c924c3070952122a923c2030431491621d87ef09b220bc921c99712194906255817509bd48fe11482250956063291ec28321a948ee1c483f0a47311540fe523782fa07fa91ac20d036a0902919c72d0a4548c645b89639322230a48ac8691229214e42989630dd1236e4c388da91b3268c46c522f828200c2916c20d048548ae304862e932f26644cb52299216489e4d188aa9167257c4595225819a0cfa911c4572443128c273521f89520cea90ec20b01fe12b4114486790ce229a113c20b02ee089a270c6fd0dea083412081b7036a205a26fc20b044d11ae270846b09bd486e10184930431486610286b3096e08ca90bc5910b7d48563be84890d39) (ReplayFast.packedGroup 6 0x4e2486285d11ca218f4868941f1a6a4a9485e82b9217d507e15782eb27d1505e2d09302a80314f49cb517d8aa2151c8be43cf879e18aa9f4d03d218a42f485f806d0e8e0d3c97cd2f926754f563948520a73720ac8645397a192154486253898a9e43129bec0e500614ddea1b8747069e4be29b8c6bf24594cc63518224a64f043c9bb828ca5f324bc465828ca2af4be48b382b922ad4be616082d322a14b6e3aa82a8a557156c2a7917aa4bb0f7c0e8523f9122004a4d1c75b0a8126663a68540912f077444b499380ea4ada4c8c06526e1263e15f93309313082c91f49878e7a4c9a4c0c70b282d259e3a0939692cb1d049f4495f80e64e224aec2532555255e27d942e92ab0184a00495380ca4e6a371c06f0dc52546039937c929b01cc9ea494b84924b6a4a2c5e725f108be102822e846b081411a42638492098a130c24904c1086e101821a842f080c10b450989e61422287c4f30a1d250e211925c846f081411b4233840a08ca118c20504610a4612582908517092c145453589ea14d2146c24b051914c627a8530922f1584a0f413f922e04fa47ec91711f922d648b88b49153245c45448eb92be23aa42cc95f10b124d64af895c9213257c49a485f9212217a473c90911cd2206484888090eb242443a485b92ae216a496c957125921fe4ab887e817f261c05f4933930e24ca467c987119d23ce4c788f291d32664474488b9332222a476c9a311d923d64d188f490ef260443b49059312250a444c99311110c164c9830490f7264c43d485193222142374c9670dd1240e4b286e88d0f2554343490192a21a1a476c94b0d0d23ae4a9868691d325343434607928a181a23ac90508e9234648184749117240423a439191da0e42444c8e9072121de4758390860b2344182413f911604fa42cc889027d02fe43b80be80272164009485190a2004a42dc85b0025217e42f8012a86f1d1c03985d10a654f1e10593c6a86b1d4c29d53d780da4f5a9d0c07327411b4e27e86d2855b094c156535b84a24d6a12fc71704bd4cee039933aa5ef083497b52e389fe4b8a976c6b925d94bfe16692fea5cb13ec97252df89f64b7a0a5c20f02950c4e12a83128553094c15442a784a60a9a2cbc4ff0b2d088e1058222844b082c112422b841608aa13fc25104fd09f6128827c84f3094413c427b84a209ea152c2530549147e27d851e8a4b13ec292454189fa15021cfc257073d1856280861484ef094413b423f841a08fa122c20d048908f6106823ca8671284418452189f6148228ec4fb0a394a9604192a4a7df1d5c9f752dd81064b72978c4cb25e14a36043928ca58713ec961543180da01cc826542f8b6a1482a16c4850902105aa15c4650946119aa14c6090c9d509e0d68030a84b044c01843438d4e063219ec33d08f60d0aa11c573256d508603d929086d31a1c23a836912a54dfe2b0937ea83f01149bf5327857a4c9aa0ec07b27631d4c95b532d8e524ec2925c4c72495229e453847506d3257c48242ab85ce01e4129932d0eaa0d941b482aaa77713949dd541b87420632a0cc07905ce4ea2465c9091195505e1698762a82b164c2e242ab85560fde1fb848aa64f092c1a89326a8274c943b152a584a6104c9525411a70e1d8aa07c253080a1d6415353a984a64ea2a06c72d2506185c200940b874205929bfc4f30e1e4dfaa04d25909ad4e1627a93848c4f021c94746258c4e1892286c4f30a194fe638793f8851f092c14754078e1e1d8a9cbc24b27ae0d649cb46db8106094c20986daa80b1c9c941527f84a649faa01c03703ca02529c2c63f0a69253e1259384928f1a1c4a3898f129d49fe201927ea8031cf49cd53ff818a1a729fec08125214fee387936f8e6e1d8a461c99111864dba9d5c7d90e5a4eaa9d4c75927514fe639c8762a6a34d4443a53f7923602529fac13503ba06a29f9c1f327bd4fc6997808ea7df13f4042864d0a814fb6352862ea7d71d3429fc4fd00f614fa9f4c5db27cf1dc43d04975932625d2441c991110525fe4c4897ea7cb0c9438a85a5276d4f8e991837ea7c3009c08e53c384964f0a9efc04b016d26163d088cb121226129eec84b0d7a1b5a47fc9a311fe11d244dc89b130221c29edc4c526954f6630f804502c94e6e12582bb27354e2631f9388a7af1d042ed8532a71313d415f874727124f561f393a0a7a713f43a685790a7d4f46129927e8c6b07b405b46318c621a2c31a53cf894a0ce29e6c74b257d148e27d8522a7134e2429a53cb8a664f26087888712514f1e3538224a78b1c1c18787a906e54f0e146838326474c8c46153c1909a13ba9dfc74f05d64eb62bf93ac912f011430f81350a1a06a448c8991112d4ef620381d28dc71b8c36e83e7051d4ec627d805527614eee1e38468a7730f1c1df848aa76f1dc43c553b5879a062a9d9c6f90df600c29bec4f507d64df49d09389a71224b29d8c5bd0a4116c62dd85b10d39104636088468817102c208848aa75f094c15553ad8e461dba9d5c629079a1ffa04cc4cf0915025e04b800101314ea620282aaa74f13cc01d850ca59b07bc96653a5914222b2994c30f0915246e994891aa74700ec98c53a184961d1c14752dd8e9e4b729cfc7bb273b13443628844a663092c0ef83e72662025a9cdc34f05194e661a2811ca72f24b49c4828ca72b014497e539389ea)) (q (ReplayFast.packedGroup 6 0x31606292e2a977243426d54b98e76156401c94b78e22529aa5ac313091552ce3888737279a51aa9b7c71126dd52c601a94af80c2024aa56c2e124fd52ae02d8522a95300d439b94a792e2024a45ec8bd04c152962cc850aa94707a404b54a18ade255aa08c7370b9e5042a4fc7230af6255aa4ec05b288d3ca602c8f2892af01544ab549b8a1a142c30194998b5624cc480549780a6511e1729446a8ef1c8ca3b494f8e86253aa4ac32101c1524e17787250f4b0f2413e47a3810e4b1a372c7a30dca1e92a48c0852571523e38e850aa8fb1d34a3e42158e3a0852a46c741006a173c98f548b8b221df2a44c393083122f645e8164a90f1d342b89378a90b024ca41d32f051952063a7947f8e4a1dbaa3ec5750da551ee3a7876ea8f3020ca2354778ae21482a3ac75b055151c63a08067006a173ca388532a8e701849eb9471924a0242a37c079016d51b62a887629a671684699546b807e0c849845469808a519e1d5826080df01bc1f3828ea8cb1cbc13e54638726131c20c54618d12194aa2fc4a924c1517607c85c2a8b706c40a5545980ee07c405b545785e2013403c9446a8ab1c9413d5453a7624ae43e554518eb6508aa27c0470e3a51341d5892310c20982a26c61f0a19512e16485610e3a4c2493c850ca8934f344a554478e9e1c94a21d3af055209f4925827aa8831cc413e543d89020cfaa12c73104f5506e0268276a7eb1c449e6d2c112d61d8a9e2c07b27a522f644888bca777108420d83e71a594e160ba84ab0d52137a96dc0470a1a098430b941aa14b1cf485252a58e7a0b0c14645c991ee0fc22e1c5c30d1a172293ac74700e60d442e792f8a4bb0114a1e50cd86d61d5495150c9828250949aa509186d64b6a81ed275272d40760389384800b001481e4965897e13a2086c0410b4217b44a0893f25024c3c086492b80da4f5c1a993c8918719f43328bf28e8b0e4c1e943eb8eb20aa2155c39b268104461878706800b044403c80050a8a431c46185270ba201b486482e728323bf486887450a6624a4495897f26da0fac3a792dd05524ebc80e9091068a0f7c9fa90d320da07cc9dd82ab0f8243344b290caa193230c86385d10a4e044403c82532182510c175874f05524ebc4148823098e433c86887210fb24a949e2901d166d4316314852491971dec061c0c306250fae1f590c8918704448628079251d0faea21881f28324342148c4c309d9044681e90bd218e230ca2380050a8a49742bf90bf218601b4a1b892f11961d1c1a7829107be174449488870222043c001892725024c6484883eb2799497600285451186431c85f9163057a4322088d25d02214a1e8299396a1071c5405d8041064a0384943850a918742f400288c30af24312461c0050a8a510ca20858300f64c34864873d103e209484188c3285e258c4b4940721854976116925d0521511e0588004a79b43449e690cea88b167c9815443a19220ac8605441800a15cc862543d8c3e1422a0fc4cb09154dde23d822887f30fe40e95325923a24142f652d9879a18aa8c0c8ed113d45b63a99290a2c701ac9bb48c38e7a458c8b6916b280e1d5c95f896907be230a852d325285d420e39e806b103e2094852870f0ec625ac4b4928112c6245ca17828f210650f485050a5a14a460496c917ea8235044299541789a25006362922ca7d30ddc8b2539b82e2052a9cbc041282d4e2e38c850ca7132e1c69b819b191d48ce1a7828ca30f013c8c1c7230a4145f69cb90c6a05f1d2c3b745d3898608f2002d03d1332174c002902f218d45ee1ca814aa2eb0e640a545d39332174a8abd15722ea454c15e9160a2e71aa41125155a71614d2842c62d20af1a5c2e050558d8a08fa829c9051239414635f823ea05f43142e88e51203b431431f90909e5318a4919499980f614f2441c07b13311c263a493ac8ba74e2486345cd8b26032a1b4cf2b0d3908562d0850a821b142c36e8532800b0014a0080770e1200640e981cf09920434024804f218e40f42e8941e800b001403b89992189043603b800513321c2402792ab218d00163848049009e00cc00c8077218e4fa48be939b2802073c0e99441000a4a94201810d20ae415480e905320a21ceca0b9281209e25ac1699406821b17448c19187104245ca002c22d009601240278033218e40f42e885cd0ba6460c794902f22f642148aa80bb09e6505c125806b12322474428888310fa04e409b8005021a08541aa835706d15106a0080770e1200640e981cf0992431c027804922fa507e863922d0d121a4c2e08e49218616848105401814a1c228bec07722f94fa60538708a73701dc29e5275a4ea501a992d325280d45f629e917d230615748bd470980ee4e6c38493e905e64302384c07727361c249f4d441016d45c639d85d1283d1c2603b90c7273614f4a00812d0e1245c417390510ba245ca8b8c2af0a7a431c8b885d120794616a03870f008a25ac940850ca2e3460c82a915522ca1cf4a17896312d21d8ca03870b22f64cb48c2470980ee14f415793e905ce41448ba917300da1cec2998929261e24144b485ed0ec6501c2cc87090a4245c29f4c2af0a7a4fa2a20c1f12181500603b9401218d50fe23d84dea87b0f7c966543b8cca19f45f254398e7614caa17c06b069e1cf4146541f8a664c842f7539ba18e4e6c03b853d207a) (q (ReplayFast.packedGroup 6 0x3dd2b28c06729c1593e27d87bf1efd590e37884fd09f6593c1928a810b4a168c7b98f271ee209ec17182e51cfe3dd42ac9642ac9f083c1058ea11d463a6438a827b055e0b8417182e51d3e39bc753803b0aca019c39d876312d625bc94088730a1a025430b81d903c60624749564588fa122419f8ea90ebe3a7475587cb2c8a59367558ea90e1611f4244833f1d3a083c24182111d360dbc1a8964906463a6412892cb00623a8427e8ea300e6152c4c35649841e08445368a6b00615916385820f0422094c01884fb1d425924b22964b86463a62b24c253041e0844b2482af05aa39bc02680310de209eab24c211041e4b2c750873704a6591c01884fd0de23a8c13d854b05c61d8c737896f0076019c4398092ac8f084410792cb1d42013402b8e6f1d2615948c287630c4625bc75688730e5e025c0f18e9f05c258fab22c4fd1d46152cb21c5ff14f559060cd8230a98b1d6c04394c4ac7f0f2c13c563d81b6086ab1dc29308aa0beab1cc17d08b607eab1bc76d05f20944018826f0e0d58d63c687930e0d58ce28084fd0ca158c639487270c5558be92d8832921f12cc1f684db11f2243ab16c25504a60db2b15c6a701921a72b14c1c1038e00c2b13c6090c5958061e89600ac4b0c341b9562389921b0c0e48240ac4316342c2874d2521587e26481b50479587636181b7047d586e36181b70481586626481c5047914de3b285370b05585e34b86930ca558568fd90130a9a480ab09c29306e1584637586f52c1f1e6c3e5560d813a04bab05d5032b5558260ba83d8ac0f02bc09856058dfa2002b01c5f90b855806397827eabff0a5417a55fd88aa0a6417a43758bce38b21b8c37509020dc2afdc177278d572e25595caabf30ddc180832cabef081435c858f11da186c2d655f58c0623b220dc293083557ce42595f18f5e57a2af7c0310e02165aae8c8152ba1375e21d842f1bad57b60bb862cabd70a4ca16836eabd3133c42355e781ee0892af2c12106e5578e3f787892b5649144ca899b11fe23ccad355e1a38e541c8b055df91b20d6aaeec4532781576e3ac82a6abb3059caebc61102955756426950e89d7128c22c84eaaba701fc15255d1837a1062ae7c8f3076957363608218ab9705d4111553d829a54f2ae4c4c124c9571e1e687faab8b100c041929eab87042cab055bbab760d7aae0c083054956fe3958278ab7b222c47b83ecab7722cc46e55b985060d6a938d271076956de25393daab6b56ac9368216a7bb17dc35093dcab6721344225343894e4d0aad8c29306dd56be23d847708f20a4c1b78837082d56b61c48429076956ae3c48834ab5323cc4cd951aab4f11cc18b83b4ab4b163c2d555a3815e116c0ff55a1aa3e2432ac9c6a32b25567e34f9592ab3b0a749ab559b90b61ba2accc80d1026565e3ca878f0e0d56560528130ab2718049ee55918fca50caac7c437262556364d09518ab171fbcab25589aa523372ac3c265072a0f4aac2c4c509cd560e25680f50446059c0b9809b015e4cfcaa4557d81e255f2ac0c307099e0dcaabfc26507a555f60738030aaf7099417a557990ca1782abbc6930b8955d62c985c50b821ca4291557391d6267aab8d257106155be14c8414aadb1fccaa3556b8fda553aab4c4d92acf490c41949098c5e1a5c2e245a79212169aab2c3892a8d558e14083eeaa8f126caa3556189761adc0d18809046e0fc4aafc8f9115d55763968520aab71d5415355598f5e133c1b7955780fe0dcaaaac6010261554e306814aaaa30ad48cc53538c024d4aaa7c9971061552607a8223067e0ce40b99548aa9b1ae40858236aa970ce4aa4c72b04f9551e1db88f3133620c2aa2c4a509d9550e250877f1065550613283d4aa7f1824328553d8fca0f5aa9dc28307dd54e607a8222aa6f180436c553581360472a99c58f0bc154c60be83d6aa5f01fc018552d80ea0472a95c8db11f554a625293daaa1704b4098833900ea0bb4a8555278f2e03e419f52ada55a1782a92c6bf2469548e3ab853aaa43055c923551f932e49caa8ec3db090a0ceaa8dc7ed106154663f69432aa2f060c26f5515898213b2a89c38911fd54461d3832e8dab1a7c36a550f88ba13baa86c74f054d542e02680b6aa131d5c29f49099212267aa83c72f04f154163c492eb01b6540e4ce89330b55540607a8228a9ff01649ea5221897e112c91054fd80ae09daa7dc29306d953e63928278a9ef09e413b86eb002a0aa2a7ac6a3045153ce042853ca9e301942ab8747012a249429a54ef8e3a51aa9aac1ed26a953b6392804d04f553ae4418579037a02da441c579110553a6030808ea9cf078ca3494e59172025a917c07d245d538e3a3828ca9c34caca3554df90e6025aa6ec07f21994f8603e93e103ad536e01c932b297953663618240a9af43341b581c90239535639e94d38e221d8aa68c08127614fde01d81e927ee4c629c5c0372806246c9bf509180a604c2469c62327150d5e03f9090851f1c4401c873d00c221b443592c112c6252c1308955254a0a3c1c4849706aa0d5c47f88d3065916ee02a85bb0a41533e01b856328995336029827aa9571cc4a5554cb91720982a49c05729254b6e38e92daa9931b0c91654c78fb60e7aa62c73100b6510aa61c08308064ebaa60c0570e5e0f4413e54bf80aa147aa5ec71128d54b8e398805b0a49) (ReplayFast.packedGroup 6 0x30ac6ae897906a22484285850f02c23b5473882e50aca3b824f8c2af00ae0134108820f25963a847378e930e2a27b474d82e51d4e1cdcb2349ed86a21d0c032828d118a4a04a67459b88fa122419f869b041e120c34782110b3627b41288259259624f4a4280310b8e13f451289f1064a590c7558ea11d463a6cb26836f06a23a9c178876d1cde153455149f189fa1a3c34d85c70912082c2418ea91f3a3ddc7c28e8706de3d141a88aa901b627c2743c74100820abc17182e51d0e3e5c2a680671507024c9a89406944b3c4423e8489067e1a3c34d8211041e27b496585c704a200c4a4282590b36120cb21836f273127b62cd847d09120cfc107848304222a0c5128f9f14fe592c1b9836f04a600c427d89ed28923cbcb228ea70f8e3ac2797c4fb0b4a3c224f6cf9f041627b427d8ea91e5e3ddc06b85a12caa3e447cb81232ca20b1c743564b9f3e083c10896492c964e647ce8f2f06a200fc7a2825300621be4b2a82a91f2e0abcb285399ac920844106811d041e08447ac8253006213ec9cc564bac9208441068eab2c6f0d4c08e8e909f3f3e7cb258ea8944b2a0c2cd847d09120cfc34d820f09061a3c10885c709f600c4129836f1cf63d64b248f9f144a3aa27cfc321064a3cba7accf5906a60d3c7a34f598d361a5434786991d720d447634e7b8422083408e4a838b3611f4244833f0d36083c241868f042208347ac8e9d1eb63c8c73d83270b8e13ec018825306de3ce4b248359023a3aea2cdc47d09120cfc34d820f0d1e0844106859b1eb23a74a428f23064e39ec2e285c709f600c412986fb14423ce4b1b82af1f3e097c7a988b70e8e01cc4b1828d068a0474541810b1d7558de1298f3914a20adc3de8f569cf73c8c193820f042229fc2d185a51eaa3d4427d803104a61bcc79c85210afa15ec73d82f9056a2942a42ce9d1eb211f4244833f0d36083c347821104a24b2c49e80310b8e3d4415784fd0b4a1c540208f53290a2c2428580b3124639ec43a964ea90b152c2a68f5705e239ea543cf3d069e3af2512ce9b1d223a641a783232c9124f61078211144920861578e9b05620af474c94551d4d166e2cd847d09120cfc410869b041e1a3c108893d06460c9474c8251259600c42e38ea109fa1bc4751827b055e2a1ca248ea50a8e2c247d1c0b30eda161a543c32509fa3a8c108820f06463a649658ea10d1e1a6c2e38e9b0912120c543836d1d220d3c3c48aa8950f01cc3a381231cde00ec2a68a778422083408e8345290929b69978092927b166c23e8489067e208434d820f0d1e084453685c71f4629fca24893d02460abc73c8a2584f609443788030927b11f4244833f1042166c536868f0d36171c7d18a7f2892178c081879d041e120c108820d14f658dc12880310de22a1c5128a5304fe1ae42c792230bc229dc49e84b7116a08d2b1bc20f0422595c018963714a5595e52896378f7a0be2540c4b709b529fe107821114fe2a040185449a892168c2cf8ea0a8933a942d28f7294f7083c10881231f4258dc0188a871502512453d5637950629fc53c94498bca3c327d1c489041e120c108820d06da59249cc8031150628847d18a7ea73308345438a81144a3e8e0858ebd0b4a3a427d0c20f04223e8401880b314a53e860598a5094db11f4244833f1042083c10884fb259600c45368ee314a202cc52887010df61c1410782112c6d3b8e766857f1cf33b8c15882c71cf13b8e79082bb1ced3b3676682c9057a3c82766cf2d05623d0a536c47d09120cfc108820f09f600c437988210d361a3c29085c51d9a29b416482b10f7a3d0a766c211041e4b2c77e4a6d8422083c27d803114a208345108a832596120c3de82f9024658b4b2487bf02163b322cdc47d09120cfc410869b041e1a3c1088ea91e8a166c01882510de61bec7978321056229447718f771f3e3e147d085210b8a29b446292c1297a595a7d0c7010df61c141078211016658da7cfd2b71ed315cc2b882f89dc711f4244833f1e8a094479782b11d520c8452886fb0d361a3c28194ef0b8e22dc53f89630b423e445368f85256e4aec762c0b305f129b6108820d0e8e01cc536459b88fa122419f88211e8a3aa43ce8211041a13ec27e8f771f0a01043a380730b363cbc190871d05624c2476288b68b373d1427e8f8500e61d1c27d8f7700821bc4108820d04f609fc157859b1f2e0bc4743854d012621ac762c96314db48cc14693991d89166e1578f4509fa3e14039874709f63ddc02084890402082c241854b0e1e3b8c7b48921125a143428593970a6614d42cd86030d6a23a449c85e102060d3c1b689f101b629b27b4c747119225bca17946d1d8a048c7c84ee389f63ddc27e8f850a961d7c1578f4500e6010474382fb07920f2c0498ee31f3e21b494088d290431a6c107868f0422094c01884fb0de2171ca248ea92cb23cbc13d82e105ca3da47cb88211f4620dc7d0565989f63ddc0208321150216847c896552caf1ef47cb565189f63ddc38e8321008213f47c28a5305d63a1c2a69650acab13f47c284fb1eee152c164894b14f6294c45f80b310e63a1cb27c06701255126347869b09f6171c27e964306461c5c540964f1d423a8c02396551d4e1cec2a582c928915956347869b09f6171c1918a812c9e3a842cf87bd1d49593e27d85a50b46593c7b956538f7a)))) (q (q (ReplayFast.packedGroup 6 0x1c5ca3588bb10fa0c94019873f01c20024a7087bd0a8a022c09594d10f763e542a98f8c8e7f0b1c38b80330b4625d402c873f0a8a15ec2b894e100ce3e0239fc5a3058e1c5ca3588bf10e61ef476f81e5012e53a42ab8ec129a23e0205ec00d064a166c23e8489067e1a6c107868f042202f439f92cb04d60bbc2e389751aba11f424187bb09d235cc21d8f6e92e7142c3e9c91b012502f605e800d0e7e0c94006859b08fa122419f869b041e1a3c34c82112596015c39285c70fa625ccb1f863313e20aec79e8ed51e9216943118d8893e334244bac7bd289125ce1928f3b1ec60aec4f847d3864a0b4468487bb0b4a3dfa39fc7bb1e6d02f600680bd0c370844106836b023902f605e800c8703169484140bd81161ef4095400d8b36006c00e847d09120cfc34d869509061a3c2438699242a1cfc1b7800d055e0e0416382d505a21f4c05e8f311f32186c7b547d3890e1a6474c8ea71d3e186e392874f275225d205ec68f0d36166c34a8699242a1224241873f06de00341578381058e0b54168861b0b8e0dcc019801b003a11f419f87d31e1e02f42d2944928fa3dc205ec6950d3202f47938f631ee252b49d48653251d02f6192820d194a082c61582010e2a4f944bc80bd12f51f4e3e98f750e2a4f942d2854d11cf25e4490850a8fa71d0427a83250ee21d3c4738f251ec61c9438a93e50b4a1c1c4b98a7d0fa6214a473c74f090e1a6496e93a911ce1c944bac7072c7e1f8a473c6950a4e1a6432c8f271dd23cd42d286471b15186e00d801d090e1a6402d80591d323cb47928ed30e9e1c8c9d489810e0e1f8c9bc94870a8a15ec7959471218d0e0600682af0912120c39f836f0d1e1a5434d8699242a166c00d801d08fa0cfc2438f1312ea39bc19283810a062a8c16482c51d0a39f43a7872325ba4ea43838e731d1a1f8c9bc94870af63a043288e830c8e173c6c7438192ea39bc192847d09120cfc2cd84830e7e0dcc78980330d360804105868f041a171c73f871527ca16944bc897b1856329405ec87f1242239c2878103068a03841c08d87017a12dc24986b9046a22b445088e90c36491a4bac47d09120cfc2cd84830e7e0dcc789869b0d1e013c02685c71f3e02a409194491b0e1f2c95c8f0d0b9e3c2a006c4890e7e0d142cd847d067e00340198a2512ea39bc027804d1d423e7c74c87151ad125d6192837f11c225d496093e504be2a8e551805b009e39da551ce7f009a3c9a512c69b0d1e3aac7448325009e171c5518f78801b1224241873f06de0dcc1a2859b006600347cf8a250e2e35a69848a719176238c1bf400d8912120c39f836f06e6166c23e833f0d36083c34782112596171c00648e5925a260a006c0570422083c9658345006608340068a711ad239c4192837f11c223944ba887327ca023c76d81d903b6078c7778f631cf3100c9ba4e719d4215347384d698422083c9658e79012529c67558f79064a1694684826b05260b846ae8d6908523daa006c211041e4b2c538800d012e39e6436886f2502238c1bf83251d423a4c6a8c715299d003603180670422083c965820d03b2354400681cd1cf2100c76e81e31ec939e6031800d295a07a473c400d8ee23a540068eee9cf31dc474f8f63001b0c942d2800c9aa3018c0338ee51f0e3bdc0f194ad1ed529c603385451ce235445388f869ce315145388ea29aa30c941bf88e112ea4f947b88a718eb61b4a512c0330d361a5434786991f3e3a647988a2506fe2384472897510e64f9479380591da6260404b808f0a8a019c5384981841e08340ec81e303b63c94774840303991cfe4c0873f1df929c63698368944b1cd43ad874f1e563cb4033870b0ab2529a39fca2513021cfc1578e79058e0b24154874f1d091cfe39f89811e263e7c12f88bb11c639c4108820d023a3ad239fca2508fa122419f859b13023c4c7cf868f0d2a1a6c34c921500663a647378717058e4c2445b89631aa21cfc74d8065129d1cfe3b88e990e2e00cc1639309117625dc3c592c112d622fc43988b70492006c00e8e871d4e1d3c17492a31d3e1cfc750944909e629c442987d30ed61c1a538c7411d4651f474881e929d11cfe74f8e990492006c00e847d090e01643918e9307a61c1c1d587d314e2214c39f880d1d5d3a1e39b856d0ec5354623e8489067e084410696371a0d289674b868f0d36166c02785c708fa122419f89811e261dc47cf8a251aa21c5c12f88bb12ee238c9f2878b289239c40918ebc9ce30d4c1bf4d51809e3c9c551c5a5014e3422512c04f055e2a8c79385a51aa20d445128f2095470abc02782c905622a8c2d28f7513da3cf2551c2b10e2e0abc02587710066082c615878b12f621840528a2504c62e6c0ab8ed493e31694684498193023c4a4f6c74f05512606347869b0422083c96585c70b36015c026847d09120cfc4c089f11d4239bc749871513da3a6c15487350e9e3a9c16a964693db0aec4f649f18422083419289f10b4a3544512811d1eb1289634a848325520aa24f8c3251cfe27c479e82a90eb61d3c7b88f7500ce156438582d5295127c61a882bb1a0d260602b804d0422083c9658033055e09ac4f88325144a39fc76d89811e7a0d443a1806506fe4c8c1464981855e084410792cb05c20b947b18f7503c61cdc2b6898126a2025a512c3250416169438a93e51aa2) (q (ReplayFast.packedGroup 6 0xc840548d7c94ff3c84a188eb70e8e174405d834f279529e61078211006229fc7c28b1c94bf120c244836d0a9e083c108804f00623cbc7ac87b51d9a297c0598a791f0a2c2a7c6c5d11d69297e5288a5f1f0b0c842e88eb69e5f2a840598ee314a934ce7938ebd1e7a0c842e8834f1aa52aa636b847d09123b4419c8f0d06d63c0c34d868f1d2e20847a28aa90b8229ec2a885471ee929ee7668a7b0152029c6998f0894f73b34107821114f600c2554cecd041e084402780310a9e29ee53d8efd06423e8253dca7914bb0c8477e48218912120c79746d788fa122476883391e1a3c0c006869509061a3c27d801d14ba3a8474d8e991042151c0398747008e49d475587b50f6e3a9ca03896b12d24a049608963261e4c0c4a5828d26760de42f384ed0dae2c1a52ecaa908fa12247688339001a1a6c34784fb0b820074786836b1e06120c73d836f0f6a3b3453d8a5d155b0c847934a5d8b42151c58480b314b92aa62448ed1001a1a6c34784fb0b823c34781848306da3e145548f590f6a3b345568f431e7a1cec2a8903c955b1d1c1a78ebd0a8e3b0c15e903c95532aa455685a10ba23af27c2ce9b1d2217441a78aac9da33c34108820f25961a6c34785c104a20dac02680311efe3c0c74b8211041e0944026803125963c2434786990b42151c58480b314ba3bfc15e82b91e1e3c14a49862d1da2187c5904f7f89fa3c2a529c20f0422294452980309efb1edc7ca4f6f85761d1c98f49419ede3a8a004c547008217b40868941001221ec0704f7788b60bd27b7c5cf1d553db62e785ec9db307a476c436b86d604c27b3c093265e253a7a2c7b500193cee03293f1129d35a67a08f3d1e4216841908d7c86d735a41b58f0e9e6f0b447b34f358e962122797c36f1cf53bee01a803b1d413b2e3a0931e9d074c040704e81a462253a73fce7f0aca15ac7b94e7f9d06157473f4d69826235a42b68e810019023e436808e9d634c747424ea988060bf2747cf711d123c9a746c875012d3a2e37e879a9d13019ca5c4e878126019c7854e818f8a3a3a73ec073130d39de05d892b8bb624aa737c2c9297935a6781800d041e08446b48e7d1cde39fc9658e77059252cc74487b71d1d39f678182d5001a083c108882b104a207c73e92cb1d0e3a047568f6d1e66536ca59806500c23e947a48ec9080a4332743c2d51d5e3cd4a6d94b300ca01847d38f4b0c363b2a740d4050422083c96582d50c523a047b78eb11e6e3a2ca7294bc9d0318a43ec8211041e4b2c39482d508fa121c3fd83d30f6e1f147408e87012e3a2e107820d03b207840f28ecf080e0732743c7370d361a54347869910da21cc447896f0ec61c4474c90c71da600d4a4681e5281a0da409a87571dd2193496b4e8185aa3aac7988ee5297a0794a724e7d8d1e1a647b18f7b1d023df26b4cf03001a140c4158825103e39f416a8d689cfb1a3c34c8e7d1d163a34740c727280a1f64ae3862c9ad30034781882b1d0e3a04940896b280e3c0c006882b1d0e3a04940896b27f6207c39a873b0e7a35a47c38f8b106e3e32743c03b103e2094387886d10e64a044b7850d27f6185c74387b71f5650147d44e879f4e50147d24e8580ce14d26b4c6950d3208449488d691e96194c7d38eaf29ae52c47654d698a863a1441b8d691ded3a166b48efa9d030b5401d870f0a06245c28693190c2e3c1404b809303b23a04032820b1e924ed476a4e818126019c04b81e103b2083c10882531d0a0b847438edd00ba3a02743c20b041a3a1a742c20b041a025c04981d903c2019c7428e87ab8a062c1e68ef89d0b3b7493f8ece9d0313f40184e738eea4cca738c2b71e45275e107868f0d3208447a88d8b1dae18b430f81dd13b6275c0184d8b841e082c347869903124b640c34d898e5229f26b4c1e1012d342613883389547019c03280631ea63ce493f8eec8f4b0abc16b82cf1e9e1e947914a7d8b661482512c55d207925c603382cb12e127c615f897183d2025233ac69509061f043da88468b37083c10893b287031bd43cd436b8f86003206ed4e504bd0036781800d1e2102f603181db011d00362cd847d09120cfc00680bd06d602a434c868f009e012c316869b0b8e037419283810b4a362430f897127623b721c0c6990d1e013c025862d064a2a8c1c094491afa362433a80a517350e069d88f712ca61c5c164873b0aaa0e024bac0bb01c125c634d868f0a0615242e38d7c87034f3412f436b817a39d206ec0330d361a3c737804f009a012c2e38ea11f3e3a6474980dd1d4e1ef4a248e931d421a3c34c862d0c3e362206ec2c9129622fc490937e817b3a5c006859b006611f4244833f017a1cfc4ba806701ba09247618e7b068a0dac7a182bb0e8e0a3453b88c50a9a4b047ba825f00b63cb2124c0670e160b542ac873b294d037603384f5064a00cc05d897107023dd402d80591e5a3b8412482c704be22dc45d88bf10a221f443980dd029e023a1c0c54d070125c638582d50ab21cec4b894b092eb00cc4ba83251f060b544f8886d118a23841bf8345144a016476e8e7b1d7e50bca748f3f03b6078c3aa92a31de2100c7b24a258d361a3c2e38f710b4a15942ff8d7c93e31c2c34d820f0d2a1a3c34c821125024b0412f836925963dc42d285650a1525d63a985ff256d1cfe0458130817b00342cd80bd058e) (ReplayFast.packedGroup 6 0x24f44c9436b816e3c1415c8f02816f0abc05b882106d64ea4982871f0e9e02c43b74a53823e00321b5c0b7055e34cc058836a904302dc15780a300f234cc1b5c71f0f6a40bc2418695109102de157848909061a3c34c836b016e01d403c807b00ee0db47758eed1d663bc415e82b1069e3bd477487b529da524c2788ef71f423b3c77c86330bb63bbc3118dc8816f0dac157820f041a003402480b70b3624f45298ee7039e0734203882094a70abc73894c31dd23bb41648ef4927b0cd449e48218d2a1a642bc864e86d70dac02482af1041275e107821114a50dae7cf8f9d055e34541b5807500f201ec73889d703261a5434c86511b163e5c158800493af1ed438f807b00f201d4766809f205d0dae68a8f9f1f3a064c15786950d3202dc1b5811f1d2e39c42bc86511b163e5c00282b113ad3a5e2cd8193055e1224107869509061a64108825327520aa4018837309fa19640028f0305921ed47874d159f3e3e741578e97016e34541298ee29d2f1ca40c982af09121a54241869900ea01e403d836d1dc639c43da902f0cb2001476682b11eb23d0475c8f3f1e963a5c3234ecd8d2a064c34c8659090612241b68f551d763d4c79c8f5b1ebe3a5c1ac86478c8e372a738cecd1ce13b8e2bf8ee31ce33d5c7388f389f3f3e74157872b1f3e09ea7d0c57f0f2e461a7cfc335001a027c244847d2a153e76092800d00f21f0c6994f978d321a3c31686950326194479f8f3d1daa18fc30f81dd17ed22f648d940287cf1c6c1d888bc85170aec1a781df07ce53a4997828a9f2b15342994f91841e0844129808700613e1638e804726564c227bfc2b501253df6041840305493db61ac87430baa4c9a7a2c2b50ad61cf4a5b4e7f8ba23c2a73dc0811cf52c7600a811c950701fc08e4a5f9cfe2a0c7b9482190422c7452f4f2f9f0e3bdc53c8f469e4b12844194f1f9eaa173c7a94ed1a5da3a9691484da94bf003403a81310912120c006807f06de01d473a87c31a2e3a842ff8d1314be3c0a750c56d1e1d3a667ab85591ea52086410812c9d2f17542e88f869d23021ca3a4d6989061a544234d358aa245c2699cf031e1e0af477f4d179a2e3ce416a8f429a2f0aec1618f56963b1edc78f4aad94e239ba554c35127c6253a53ed23f02c9257e2ab895e94f3078431f94f094bb011c38e8aa929dd294e37886f300610036006836b10431f1478f46d78e52013c2be8a7c86d70dac4108f7d00190dae1b586d704a63454781820f04223a5c52982af05d60b8c52e84fd14f1297652e8f751e5a3e0c2d0804106421c749848547155349e42854a5d8d361a54347869914ba2aa49cb903d12461cec4308e6f06d12aa67b88f270e7629ee9fa8e6e94bb15442ae8f7094a71b5c410835702592506269846890431a6c1b586d70d1e094c68a85c1104211f424482e3067200340538a7a90433c34781836b0dae208452e82531a2a083c1088941009a00c427e8a5292833c0c1b586d71042297434d868f04a634542e0800d091211f419c8a7b12821d6c05492b692831a6c34785c11282361c6858aa90b423a641648ea695533dd41648f269283250453f85a1015235f42a3855d1f0529fe7b885cf1ef129ee107821100621bc437f879a94bb0c5449e8a5d155124f6026893c94bb094c68a8a7b14ba157475383211e5929761298d1514f6083c34a86990422297453f84fd0eb600c40258aad06423cb47988737207a0b4c792927f2752194c9484aad9d323a9c7558e9305921cdc30f918494bb345453d820f0422149c52e8e991d4e25041648a611a6a02a40184a5d864216847968f31250e3db2410c36b0dae3c0c1758821062a53b452e4aa99d4a0c848634a7b955a3a82410c48909061b5c3a7836b05d60aa41b982531a2a2084529cf0d1d2e3c2c7898f090013173c2d0800893273bf41628f04904315e44c946d794a61b5c4104a5d94ba3a5a36bca530dae0dac53d8f0b150f15cca684a7b9e060dac7868ed108fa122419c86d71e8a1a6c34785c11efe3a5c7848f0f0aba29ea53fc69b0d2a1a3c34c8ea306420da252fceff06a23c4a529c6d708fa122476883391e1a0dac781800d14fe297c7ac87b51d9a2a9c01f8321155239bc45d88bf10fa24845299397150d294e394804f14a602cc290859912ea3afc027859b28452aa6761834f1e852a9e790834f1d6d297e7818a7f090612241b686d708fa3b4419c836b0416297c37d8a6b13de0c8406d8f2b154e508c9854a5f9e1a3c0c53f848309120db436b847d1da20ce41b5820f042234545548f7f0a8a00c452f8ecd163a0c84793855d1e592c760538d0694bf1a6c34a868f0d32297c95c8b1c9a2b083c10884fb009e00c2554cf0314fe120c244836d0dae11f4768833906d61a6c10786950d1e1a6410885c11efe00c45548ecd1a2a15e458ecb1d1e7d3456766869b0d2a1a3c34c92b91ad22c761588368955302a40538d1294ff120c244836d0dae3b44786836b1e063a8c74d8e911d320ac41a784fd041e084452f859b00624adc0598a5494bf1a6c347804f0b8202a40538d171a26179468a46d79da23c341b58f030912083c24182110dae2aa41b68a5f1d363a4474c82b10ba20d3c68b8aab14f3029c0184a5f89061224554836d0d361b5c23e8ed106723c341b58f03001a1a3c2a78a5f0b8234cc2d08a7914fe))) (q (ReplayFast.packedGroup 6 0x39e476c47a18f42260268ac20d1e4e3b6c3888f790e6e1d8c4b5896f258221cc97f8097017a3d8c0ec8e791ddd263e2f18951811604ba3d0c15b04c11cfe32386e700a21ffc05b873f0126025c03281e51da91cfe32386e700a6014402a801b0ffe0da405b887312de1cfc3d080651e891e86439896f10da4a0427e80b71e223cf43d28ed50eea1d4c46994071e921ce43938f4b0fb21c1a39fcf271e421c3c39e87628dcf1ffc1b484fd0c8e02dc788820f04223e443d085990b7a25444c7809310da21ac94089630dce4c0c7938f3d04a2255401880810e7d263e107821100be019401882511e41254632387ff0f420da427e8f91016e254478885bd0b3202dc4368873250225bc98194d51e791e861b484fd1f221ffc32380b70416084408083150f42252c45f887312a3024c0328efe8f433c44108820b02020cd427e8f91016e3c8c79080650e7a024c435887312c625bc4aa92a5280e1e823ffc36909fa191c0458f1104160844019803b007200dc7c886df0e5216f42928101066a345476947a18e7e0d1473d46df9e4e3b6c395836b066a09fc1e482fa86d3191c0458f110dbe0da4019803b007200dc3d085e30ffe16f478447ff84160844080833512a23c9a3d0cf110416084453f8101066a3c9c76987291a2a14921b4c3690ffe02dc78887a100ce024c4369281131e16646c48a7e931f02dc033809310da4b04788820b0422040418a833512961ee486347a1816e3c4410582111f0216dc09081011d7e0c5419a80611e56024c45c894a86d31ffc05b836910da3a1a1b4c0cd016e3c4434d820b0d2a1a3c34c821125024b044c78f09260616640808315066a252c3d08368931f178c0458f1112a3162c99647ff80a6014402a80cd016e08343ff886d0126025c033806500c607647b88edd1e563cfc778870f29ce39e47b247ff816e3a3c9609281016e3c44387850d0c2e1e8476e8f2b11a609847c483a102b61c9c04b87ff10e61f644b793f91f151e8605b820100ce1cec049931f10d621cc987896f1b1614d2373c5990b6e16f47aa93031ea11b7e32380b7041e082c10686df04a61b9c4c787a11f0e1cdc4a893fb0e1e25ac4b7928110e6143404980970c2e017c03181d91de207342018f6503c64e5476e4951816e3c4410782111ee213ec02a803112a2017ca5b47a1819a02dc788820104160844033873b263e024c436886b10e64a04960930f12de14d46998dc91b163de43d085bd12960c540804d8b8d6a1cec387946d1b16142a6e4c6b50e76033405b820100aa014c7bc8f310e1e523ca368d8b8b1e526a699c0b71e22176c2e793fb1d1234cc02a80531d1d34ce53f820b04221cfc08081211a2f0cd48634a7f8b6e16f47b9498f84a602dc788820f041608440008033000600ec01c80370f422544495873f00fe00c427d8e8f1db60cd4b0081011ef616dc38694111ee5254634d820b0d2a1a3c34c821106d225447b847a1841608447bc89511e611cfe10582111d7a254475b46e78dbe191c05b8f11041608447a98f5b0e761b9c68b8033131d1b9e7a9825300fe1b9c3d0931e8dcf083c1088033007600c427d8f508dbf191c05b8f110416084437380650e7a1b7c7a98f5b12ce3aec39f87a1263e263e01d80391ea23c8c4a8c5bd066a04023d0c1211e3d1cfe0328015006629da36fc6e70c8e3c4c39e8065016e3c44105821106a2253c4c38aa9118e232436f870f062a25fc43987a1012600cc08085b70b7a29fc7b946e78c8e022c05b8f110416084479f8f4700ce3a24790872b06d60cd402982fb04fe04041e585b71e923d0438694108c8f02dc006805f0dce191c03f807d0e7e34cc6c589511d363cfc77580350e76024c435930f2039254605b800d0c8e01fc39f86e71a66362c03e805f0e7a372477d8035006e3a747518e9512a23aac7498e7d131e1c3474f93ab1d593726006807d00be02dc049886b12c64a946e483511ea629e47764dc9801a02dc03f807d1e5d362e006805f1eae3a9c7a18f99006a3d9a4a8cea71d2a3a6c757855912a11cfe78887b90e7d3626387850a92a71d1c4a94d338aae15b47c14d179d323d4c75d8f571eb61cdc2ed931e95471ee47884659902a1962443c56f1b111e967a18f4727f63cf2373c00d0102191e0458126821f3d041a78ec0816f3c441578675016e345c373836b001a021c1578675016e1b9c1b5800d1b16345c03f808309121a5424186990f4a0b547c18ef51d86221c0878d3306e63e6432c8f9b06a6191a443cf830bb617447cc87b91f1d1e9633a80b71a2e0abc373836b001a01fc0418f531d761e942ed85d11eb622163dc8f548dcf1b9c7ab82cf1e451b9e16a82c71e5902de05b8e74821f1dd433a82af090e1a6468b87551b16530c3d282d5058e3e0c7618ef51e5a13d4033872b06d600347538025002a00d405d933304fa09ec1e483cb062a3b843f181db026a503c1a2810f110a221c43d8855125221bc4ba86e71f2a02442cc8f750a8a4b0a3d2c6751b160abc74c8eed1ea63d5c55182cf0e763c8c299872b06d624bc0068e9d10ea005401a80910f4a076c76b4d8b9b160b5c16a8f4e9b173cdc7ab436b80a60daa699c4890906503caab93a89a2b18a44128f329327205420f493d80a204a2410c1bd03f10dae395833504f502de1b58eff00f202dc1578f03001a) (q (ReplayFast.packedGroup 6 0xcf27a1c33b1e830ef42454f3f8d8a13444244f3d830608aa79dc80d0e0d3a263538e889e730a4c05a82fa9e6f0c2ca454f338966496a798c91509b53cbea19814d0fca18c2796c7af0eda1f2a795c6b704693c9e25b82349e430a0420f47b18f62522a78fc7af0f913c4e264848a9617099458583d29e23064c0fc4f0f86161df2756c4ab1d593c360d18f0b8d6e08ca77fc6970b7d3bee0be86309d8f0e4c7634341890a0d0277cc4ab09bd3bde05a8ef584ca0bf2779c4a904e60c1c19d47a98f521eb43834ef1858e5382777ce7b2b0504362a3810c9d2b3a4c74a43f58a960fd2776c2bb1e750a2e032828a9dd7082cb154ee9892a58ba773c4ff2bdd27c603289f092e3155c4b84ee5892e569a771c2c929b53b86023944a9dbf1ceca364edd85ca51e276dc55d21493b6626595d09daf0284afe4ed58c1257b2769c1192c193b3e2f395a49d9b1adcb2040bd806e02f2765c4992a413b1e2549540842b00fc10a4ec3808a51321fcc14507f1216633c943a840f01ac919413f840e04fa303c20710b10e4627c86068413093c1c840bf841202fa43bc24f10ed22261278888860b09341824ec1893a58f275fc4a104353af6023948e9d7701cca714eb98e5e58fa75bc5632745234e02288d29d6b01dc9aa4eb3893e56aa757c4ad2a013ab635395169d570af4a174ea7892a4912751c5db0e820d4c9f3481f903e4ce2750c4a7044d16e639585b892cf1cb44b34e9f89fa3e4274ec05b28493a6e17894ec9d3315fc8c349a3810e268a74bc05b26b53a5636292f5273a48d43a888169d27130cb0d4e79899e39e2747c4db24b258f2746d2c3265a0ce2744c4df0452030494c4e87894222844cb92472a7a50ca73fc1590da3128492346a185264d5a2fbc6a10bee1b4273dc0f52b9539e614b87ad24dd39d642682189ce303dcafd4dc98416492a6c5c48108ee0cea699c4ab044d29f605d803d14f9346635b819b0465345e26394fa9a2b163c3434d13836a132420a4b0b890a11e4132833a954f0dbc1b980c12a5d2a8e24a951a94ff120423b8797067d29de0e8909894db01fc9a34a618d5208a252fc4cf0f5e210a529c6b9108a2104258879d255a08d22dcc053066a09fa2d7c5af0b721a721fac03b0e1e1cec1fa809510da21ac940930f0a1a197c74243f58e7600ec38786770cd6455428643f387ea11bc1f942ad855a09024c7c0652549260694092c125b5259e02c90c492ab15fc9f54917808e1c74286486180ee05040f681d28f4b3ebc1588fac8d33413c82c82b51f61166e33f867d0cd639621b4c20f04220da2241d4130519080603e811c80bf080402f8e74821f117417a405f80be02de03a8a5280bf3c443d2859b00f2027403b807b00be1b5c442405f8d2a1a64328848309120db42a280b71e22245c996805f1f02043c779863f1a31017e02f80b71e22153c2b38ebf1d463cfc7c180bb0f6a3db47c3459b8a8a2184006859b024a4cb495b8917922e3e042ad8f70922f15242a78f72910b3c242a48f0a8f4b218405b820f0422245c00681250f4a3ad47868955006213f473f888492ab3c0c75a848304a658b4550834f1dfd1e96430820f042202cc4aa803109fa1e924aac48304a658b452a8eff1d6a0d3c781491789121a542418699041a01ec04f807900ee027404d836d0ca2344c9c48eed1dd60d3c75946758e3a19d2443c1991dcd2216107821116162c340184861802a012400646df80e61b7a33ac0470ce91ffe0398966821f043c7aa47a594c23c347c68f0a8f43011c38e93088e7f0b941b546758a1649e498442019e2219d410047398c36078c9bd88be8dcf173c76546df8e8e4be2323c71d29cd186e38e94688b6f3a3449142019d4208021b4c25100a600c2100c2011e1d0a3e94094a502010806323808b1e22082c108836909fa186c1008033007600e401b8f9114fe1b7c08086e71a2d080630d83690c8e3c442db8201051e1ffc78884fd1f2201543dc8f72851f191c1b485b709fa02dc1478f9100aa01440298d14851f191c1b4861b0b6e080405b8f11041e084414792cb0dce431c7c98f551e821c443d0428f9e7a1cfc032828f01251b9e39494a0851f3d447ac87a484033c4453f80cd016e08041058211002a017c04380810202218419a88871e4e024c79e828f1d7916de30d83690c8e02dc788820b0422140c39c86e7002a017c04088610b6e1ee40808315066a024c7c28f23154e1e92430cf5510c23d02373c7390c363c4437387ff8f723d0403287ff016e1cf45518a7710c33b0453689548fff221478846e78e721c3c281861b06d213f432380b70dce3ce47aa80650ffe01449c58ed68fff3c442db80b7041e082c10880310202094418a8f851e451b9e39f8f590dce018404987a590d621cc4b1896f254a1e92373ceb90dce1e8603289868e7f022c08186e702421cdc7a0806514bd1ce6323836909fa3e4402980510e1e186c05b8f110f421ce476f93fb0f723b9239cc0b70e7221b494089168e73079404b46e78d361a5434786991d8e04847c9461b8c8e02dc3ff86e7002a015402880530e7e3c0c4c7861b1a2a1c3c3d093fb280e3cc4772873929ce3e9c7b58405268e0d1448b891d1246238c43a88610706025c13084d303b24af23d0c015041a25ac4b79281258221cc2868093012e018c0ec87a11d9e) (ReplayFast.packedGroup 6 0xbfc44556718e4a0cf2455c8ab24e549162f99244acdf58fc34b92f2acb3596492f43af9142265c92383af286559b63a78f86acd70ec4a19566989320584923556d82c255b2b33c90d2ccb12cc26d526b894222844cb926a9e1b12ec78656638dd61fea935cebf24d620cab30d5db2ab62122b2fc1ad073d228e02d94408767228c47983b2aabf068c35b83f12abe08cab2ec7210ff5596eb2d8ddf086e384ab2dc425085637aab2cc99f10ce3b2aa61c4a129863afab2bc05328c9595628084fb0c55594e029805107a559461eb805707a9593e02582f4a79b09ac9e656478a32061494945c78d4a171c34b8632a5534aa4b23564d809e170aa66c4ab2999592e9ae804d07a553360ba94cd2b9551e6a3c867f0cee395aa3ccbf90ce62f9a954d2a928f1591e9548e12863b0c7441756459d3a170a0cec19d03323412b21c6fd0dea205ab20c6092c7f1444949563d84ea0f62b1bd5e910861b043ac8816ac5f020c1b84365906e0d92b16c25504a60dbab15c6c1109158362558f3d03065332b00d55f07d94d761e995a504f50cbe9ae832e852f0a5c1b8436586ca105aafec6090d4a144431541c5838a06fc01855efabbe020c1b653558efe4d52aefc37306da57463aa93aea5931a9496455c789464f6aae2c6771cd94ce626881c926714fd6255817f27e956ee24884dcab570a0420a4b2d841649443548b2ca99b5694a6683d2ab4f2654a8d55a587a61cbc1eb559d895605fc1ec805304455136264944ca4670e4c9194f1387263c4a9aad3551159566e4598474ab1b127ca8d532785ee0bf403c92a2865b4c9c196428985120a1cacd558380fa0732abbc17107ad55be2629264aaaf490c26e5551a48650caa25c393289555062cf8ebcaa7b1a942df552f82b25232a90c6c303920912a8bc3931db1215e42b8094a8e30a0ca3842cd859a4662a61c8a929850faea6a83eb0831501e3d39406aa171a2431654e58d8a494279ac7491e69459e92c84da9fa73f4c8b395511fe93f4e7e982c3059e4542a09d41329ca34c2a80c49329f7056492354ed837256721e1c48507860cea8c3d1871a6211245ee54e79ff2467415a916e9fa73f4c15b8fdca8eb12a41389474a9cb10cc2248bd0a9c70b4416a82bb2341538614190e8a9b7152c80554d79fd63fe415e9016a9ab0e4c20a538b89424e2aa42c0cd2909530e4d08834a97b090403e922ca97312a40bf80fb0445410686a904106b243daa5bc351228d52ce3fc83d4a9631d9c38354a9905220c2a52c28308664642a50c485067150bea178feaa9371d2c421548f829a0f4aa46c4a1248e22a4ac6548b8c4229f2866d0cd05960afc85e50cd9f7e0acc7de4d13836a344c20c87592199521e0a681faa90b219c75f5479886a2f72a3ac049067151c62199332a8db556caed8842a8d301e49d7544d838a55ba779c7951de5512e0e48418a89306641f84f3d8d4e3cf2a1dc5a3106550c6aed928d054a020c32a542f9fb60adc80b5427896610b426d54258d4a2422a10c35b08e60fb2a09d413088610b4697541397a210ac5c850c58d8a13448625411892a20c2a06c8151091501e3c6948aa80b05f41ec540184ca0cf2410c44f10411ece3d992e0a7f31e5c19e53f584d60f4a9f8d1912a1a47029f3c7a71e8d4f8e081835aa79b05e41e953cb80ea01f40fb53b5837614e432a53b382fa0e549ba53ab84ae3e929d1c307099e1ebc52f8f950eb249ba9ccc7af25e94e5614f926ea71720cc9368ebea7131a24abb537f8616122a9bdc1b3284d3e2624a8f8909b93e6e07f8f9aa4f31adc93c5375835a554a991c8f511b20a0c2159322a6d318249b4535b897a08d29aac99710654926107839524914d3e250932b248d4d1e138817907b14ce640a8418a667417cae99190a19b344c0da90cd055123f647e89a0a65749b4a19532791ae2292991d53b08e60d6a98fc7e510614c6e2889626a617020c15453058d8a48d2981c4b5259e0c04aef890aa6031aac34e52ff8ff20f5a97cc16d02fe00c296cc7f907b13bde3b68ef6a57b1ae497752a9888e10bc5e852a5888a10bc697528f890a0dba943d25909b949fe25b84471d4a346279cc76d1e7149e690a84dca48b14442e1523f87b23a74318523389564d3a90ad2290469461e22284471721461625a84b7197d45c6b148240a19b01fc82a50c592ba01fca0050a5819a3afa841c42f19b54166242847b09120442827cbfb03462df281ec48508f60f527d7c16900613eb6120925303a53eae5e88e290336336a7d4c3970fc53e9e35c8b3a9f4b0e540184eff8d4a144477f862a9f434bb425e95ba9f3f227c7ced22704693e6e354822a9f330dac1ed4f3b90263cea7cbd31b21e53e561b78f8706e53e4e2678813101a04427c8c0550b190446931811109153e3e25b84b319b53e3602994549ef312d47bc4f8b83260a041f94f89921a265c5514f8780fe4eba7c1d25908d53e062338f7b84ca0be27bcc4b31b613dd61cb848a9ee7068c1174f718a261fdc39949778dde1bac40b434186820f6a45dc97711753db6245926306161c1a7a1c4a91e853dae041895c9ecf09cc19e4f659d4a4bba7b1d22909ad3d7e02a85249eb7009c0e94f598ff245327abc2831f823d4c86a4f558b1a50842c14f5380f20a927a8c47306b93d2e28885be9e8f031c1894f4584e2))))) (q (q (q (ReplayFast.packedGroup 6 0x58b45535549895a55229ddc1932775432603e90c8912f13cc44b545b8926516a1cec20f0739323633e8c8caf23127c418578f893a086abc6c01f002a0402bc5c66f181d516e8b3821aa32f05a4a2d4ff39fe60ad48cb57898fda2842936d26d25d55e1e25b8d18a44b3a1c75f84852449263625b898ca5374a6c3654f5f8b7a3d7a188c3110ef95e1624992e8af071a5c346862eaf031274923577f82ea07fa7f1c2b1058e3f8abbcc2512ef15df624283931f293cf62558f3ca73718349cd53c39f8243cc16190d4a6830e5c9a04f13841a3c4a747c49d1d1d3f9602a863085833f94160534786a24f0a1e1c4a904e24d1c1e183d2aef7124c10d577984aa0ceabbbd4ab0b855dd63bf805ea8b71844a2d57738cf230eabb8d2c30a3a4b9439683d8aedf1d9c951576d8cfa2f7a9c1c72727061e6a9e1c7432785538e91495ba8ce319c45ec86671c8519c6338865b17b53fee332866f1a010f0e25483c29fcb538c7f282bd05a63f7a7f2d4e31fca0ae47fd4e8b8dde3a2abb5c4ab27560f5c1ea825125f15da624a8a80aecf1b6c32742ad8eb21b6c156574984a25d22434c6b310d208c2bb2c52100361c1abb1c6791c615d8666f8ca11d82301abafccab0f1233dabaec0f300615d6e1c99759899610529cdc3952735344625e8d10aeaf1bcc380879aa8b70e54a2d43818dd60e02baac4b709b95cc61e49730aea71fdc1ea53418fea4d02b18d6310f355d460be93caae9f1ca43e553ef9e7e13449f78240aaef1fd4abb4f6d89523db2309c1af0c255d3633c974b8cca31ca7d7c0511f5d370e5518dc2ae93094c17a530386f24c0a7e9c37b1fa55476254951cae8f1ca428e4f5f8e523d7aba2c47f08ee0f6aba1c39507b55d0621084daad43132c40696a0ae7f19f4b9f529ba53608ca90ac4b724295cfe332866f17ed3d061e28f40a83f0e4ca0f528392ee4a0a8ccc1f7079207f25c3c67d0cf22e1a7fac48508f60f6a160c2c12322466416b8fdc85835cfc7fa82c11fd95cfe16182bf23815cf6332866f1c855cee1ca816902955ce60db8650ae6f1c94817573580fa01fca6a5733856642fab98d2c3079618c2b97c4ab04163e969318fa509155cb603d812ea1c70d4c1a790e2ae571acc47657298dee1bac3fc54b384a2095ca5957278cfa19bc5bc5557892a555ca084f7784ca3dda530c0f714c152ce38286f329655c96551849524b55c8e35984b72e431b2c94d8234ae3f12ac10586fd1e8e3dd2b89c67d2e255c767528234ae3710bc64f57198cf219bc717553b897254eab8bc66f19e95c56345814aae2719bc5ec4c8d8cca2e82645d713191a0de4645571386f60df464d571187ae1f6497fd5a525fd5c3e3c48ee8ae1b199433c8d369eb7007c7ad560b8f12127cb05570b8e061be440b57098d4e3abab7bc4bd040a5bdab83cec124b256eab82c0af025d5c0e2629544ae0312f468c56ff86ee0c041ae56fd81061942b7dce9d2b7e4d8c2e155ab846e064cad556f988a613bab54c4a11142265c75f8833019a5aa2b7bd22711ea23fc117835507d95bd622291caade74d8ca7e8222ade305dc1154fab85360bea0cec19d1f55512625d9448addf148431856cf8fde5b3a76ac6a71da91ce601d87389173025445c9308a09f5b8c245419d833a413ab2dd65b1a5e34942118d30addb03ecb75c17304455ba62038462adc71034b7156e783e2090298bd251262d5b96392913eadc70514b6f56e188b609ac05582f4adbf1f7c1cf555f8976557ab6ec25b1a613d4614184331ea254eab6dc2a51ea6020c0fa56d98406081460956c98d5205ccb645683835e5a0ab6bd243262545c636191709f3712b47cd56d585864672b4dc1572d355b4e3619380ada3541cadf93631d2e171ea7e85c6ad9f1fb470356cd84b642fab65c35923395b2607e8224ad8f125441956c591e23b9444556c39fea15547f856c1868e0fb2a24c8af11f25122b5fc8ad2d7b0c0424b888aad77129c14854498712109ca2456b9802e009c0c643a7905e235444583a706555a1e24c9686acd759ac9235269a4d2243421d846aad6f09a419e56b582c241f2a58c76b29615ace0ab818720e156ae23983872b560d6ab58d3a51d955abe21383f0ad5b4a4c200862ead570964b54c77f0679544e25c95128fb71f6c3fd5277a4ee3b2ab53cecb0972229e1c488a6876712640ab83b31d951e66134879906795a9640a9380ad4749ac486528fad464a3c6f556a3887610a470956a18736105ab4fc38907695a763dc833c921f0a4c263926e906b0e2441a46138c26052a41ac423121d0e761ce848a83571fcc0ad9546834f1dfc3f28834801706ac00581a6ad37056c6435699acee59a2b4bc43922ce3b2ab4ac26701560bf2b49c25104a60bdab3fc473070e59fab48c39908315a3e4ca889f0932491c1d49432ad1b1ebc1b755cf863e23fa4c8c5570e8e2642468d5cf11a15a2e2f9876d0fa15036265940caa431db4288858ca51f10bc6ef43a589925482194c3a506510d961498d1706e212141b2441b8462064c20d86a1106e4a3ab44c28102060db2b43d269121a5a1621d84da875f12841d7568387321a829f3c48b06cf0d9c9f3568186de11ec273567f882e0a041ae5563900a558ab3ec29d06d959ee18392610676014cb3cc72504f959de45489a124e559d628b85c6ace7) (q (ReplayFast.packedGroup 6 0x188cbf2820b140a17ec10586950de21c0c40197890ff23c5a311c4fd09f6221444e86230d9a13f42ad862b2f911b3627f85010d9a1b3c34e489d8c4613f42a4912c8c473c2427e84fb0a9e44420f5c1eb09fa13ec311862b113a44442aa9114913b07ac2a481eb0c4618ac27e8561224518ae27e862b22421f1c896462b8c5615142a688bb22723f4437886f921fa1dbc3e182af05e60bc417587bd228a443c86990e922921c5444e48bb8c5615342a286f90de21dbc3dd82af0f8e1f048998fc921e244c417982f105d61c5488190c721ba227602380731d025f0a315c4fb223e1f1c889462383d6151437c86f1113a1dbc0f5889d0c5613f427d87bb0f8222ec2af97ef0a8e44947e390ef224e1c5417982f122024aac02383230c465f0a45dc2af113a13f427d911121da446488b85530b9e1d043b88fc505d643640398351130a253a44ec4fd09f622748888551222922762a3855d224518ae27e84fb223e151c896462391764eda310c56529b518761c984a92afd17f69368ec083d707ac4e885fd168e5fac797861d291a2d1c37887030c461fe489a461d8bfe18822fec1eb042600bc00e862109fa13ec2fe8585016206242c197eb1e5e18744ed86d909fa41dc89081e703ba440c84c87c125ba44c486e871500e61d1c33591551d8507ae7f88b3b13a2128427e84fb0a022c2445688f7121a18ac34481eb169a193cb19881503262b9c51d8a4f097608ca315c4fb0a0218aa0f5c63709f62c244c5889d13a2188437c80250bfe3e8c7aa962114d21d7c04581ea9677274425084fb1fe22c2447b890d1f4e2cec5a64fa78d5a28ec7d38a4e957702c42c24a3bac66064c28084fd0c9e2014b9c81c913ca2b9c268843507e65eb4583941702362aec25c828307e229a41c4922315a527467978a3b2fd2274431084fb12b622844cb8ebf1e4a03343bf85f30b855fa6bf597e912b622844cb8ebf0b4a3c92bf4cf2f14771b2c35686b30d5e1ac427e8501147e2cdc33e8a3a93a33cbc4e897eb09f6256cbf68b0916415f7e35296549f4713f427d8fa294775ce44ea49d18d961ab427e85010d96199433e86b3164a2744b9c8a3a9e135fa4bef84fb0d9a1b3c7849250afd718842ff97ea8b4f163c2d357eb9e5e5fa627d911296771ad459d57e389a22134be7c4a309d93cbe3108f2f0bc61b644258f2f8bc613ec27e85830eda3cbcbe7898b113a1d7c2c2808b14d25fa45a381ebafc61124bf5814d0da207ac45481930cd626845a694332c661f943449654afd713f427d85010c6218b43f28689105a2014335864f16995fa6a9797e381622792be7c5e309f622844cb8b092a7a3afca198f25019a1dfc2e187ed16412d063328b409e5f178c27d84fd0b0a3cbc337867d0162276aa9ec4a11142265ca1d8ebe9e5f178ca9e85e309fa13ec2c28f2f0cfa02c44ea4f2f8bce19f405889d0961322844cb8f2f0da11886be78b192fd62c44310895b2fc61b2c2f1953d1612179c586462bafd218aabf7c5a10b3e4e2abf6c8a1132e1b443119432afd75f3c3378b18af9f3fc458887ed1fe22c44378870309f650cc4cf88670da21fe4be74ff189f6140434f8ff12fd318b4bf3c7e5029a4d3a7f8c4fb0a023fc2bf2c6bd24a15f8e3588b0cafc303349c5461d8c3a187c9a757df89f6447aa9ec4ff09f61404352862b2a7a17043f2877f019a530a310c997114213eca1986d10fca0534310863116215f7634b953c8a1f188c2874f9180923e4245cc71711715f6e3e1833c87ef0ff41fb57d980f24fcabebc0610ad6024abeac0630072077c1658094aa171824a85953eafa7129ca8a4a5d8b422972020c7150081425ebe990970c8244aabe9c63f0c7a4272be8d7cf20ea187483e57cf8c42187c88d57cd8e2e5f0abe5d2c301f23a72be4d7c9225e155489057c98ace153c89157c78e220b2476f57c5808e1432be1c323058a4c2274fc05b1d3e531292dc4a124b63c92705c2c30e7a382abe0c351131d520e15d80652906251abddc06d0ba250e2020c0412f755efe033803703c602529d3c9250a610f461e885b8a6a31c3c2b293a69c171d8c9a889469baf375c70584291bc15ef601a8092af77169428546df86a21b7a918c7470562081c91887a0af730c8c98457b7894e088abdac7490eaa0be282bc6a520ae18ca241c73d090524f6025893cadef12dc247838909ae5bdc48557b3896e1acc97457b1921a5ebe4508997032250cabd6c42f2cc95eae01d87150a195ea6021871b04c522e619182c71171595e1e596568c6b01dc0258634af4f081c4ba887d118d5e96159919c9eff00e47bf494780ca0aec0494649928e192299bc747266d468e178836a91cf169402088e727c923964728ea2a2b3430486b82b51f853ff6943921a9fe31a7c3154fef9fde15247f84fe78d2e1a343154fd7a2b23f5c7fe82b31fcd45668d182cb057e45628d1d177056a468abd1c6a50c5545c62619170af431a7c9154341895209941a0579f8da24e94119579d9d964e9468c55318726113ca98579b899e210abccc74d0a755a162479684af2f042c956579580fe27b2af6c6a72bd93ce622a8f3887eb019c1fa4d3580da34d24b8c03912e13b6e15e8eda9ee712ec7b9568388aa5a0a9bac16b26e91ec618787b0af271294148562d8912017c3bf847d067d578e24f95e2954f) (ReplayFast.packedGroup 6 0x3f2c15d90de95970b5415e8fbe958b59a46544abb886e0df42354ab389265eb2545c11b2c3d293e08d84cd25292916247843909b528fe36186cc8e730b2c39c4a358996211a515c6c12a7d28160818a04942f4184b6591e086b3439c8a383592095284690991b706a2478a502d0e32081280607a83388c4750bc15a82cf23610b368ab82cd058a0b2415891a0859b188c15982cc93f7453486787c521f20c8c8a049f588b258224f2c4c51085239e38a88e693bf15442b5900093b7431c7f18ff293ab13241204965a2a6458415d8fd48c47464415b91c0803b0074311896493a33d8cbc349ad89460a42225c4a308951c0e8b7918b057a457a37fc505240119668048659202119d619186748d9b046c36646f9819a04b2378c8a12f1d19662a590168c571274192821a8a03046ca0b44ffaf0e48a454044fd89265eca27dc4952f6500962ac9002803b009427f801c80571ebcb09401d804a007401586a70cde2c82015c20b24a21b043328b24803b00ac00e8025041613eca7286a71666125455189a1122a1994bd68b372c462b6a27dc01d147e1acc25b84fb0d9617ac33e8b0d1576275227dc49512b625844cb89151546504493997ad09b62ccc3f28ac515b610849194305860e04f626789e480570094015820b29ca04f400e41eb86fa56ea09ec6b10bce1b2c4ad89970b1e13ec280849515465044419927325d61f943f38781027a291451581830c6504f635886cb12c22454bd68959244e24d410284b72e465ecc11992ed150223b40828445027a0dfc4708889060a11d2015c02500561a9c2f386b1003a1b2c4ac895b244e265c0f58aa3282213f44ed8a451eaa2b2a0f5c01d0d62179c365895b132e504427e8e7b159500ae01286a70bce1ac400e820b0d96256c4b08997122a00ac0f58acb282107ae0f584fd95464bac54541eb892a2a8cbd689db15c2111c92584db096a2aca015c4d10d4e586c3378b40804b07ac0128665142d0096012801d005627ec27d84952f5a24344cb862a80571b0427e8501005518ae5519273282228444fa87e51df511f6358802f8bce1b2a015c1bd0cb100960f5867d1359007637f86f10e061fec4e8822d0df21314426928b005e17fc2fc8025003a13ec01584ef2a8a040423e96f92a1e2cb43d7811d024e4fcc31586312fa22c4223ec6f927b611f450086c113bd280637f802f0bf21be4262884d25161b1c9288b470d55274637f802f0df2131442685ff0de2009400e870309de551413f89d10d8a4e6497a939d1d2a101c15694170f7a119409182f893a319e451a46ffab8e1be601785ff0cf22bb2017ca01109a13bc50084c5109a4a2c37f862b0df200bcbf18a4f1fe11be64268ae6805f280437f86f9005e00940e68b188dff1314426928b157618ac4e88a048df3280442684c50dfe1be4378870315f2543c55d954509d61dbc3fd87d12fbe1e6a57cca01098a213494586f1005e007438184fb0a022be45a681870ff618ca5a6d5c714012be650084c5109a4a2c57c84fd005e00943448845168e48840e6953f2e152d1e378802f003a1c0c27d81870ff618c257cc4c5109a4a2c37f86f1003a00ac10697e329ca1b14bc9840709de1a94080879b02621f44b7382f308c9280627d8501168e3cbc57c862d030628025a3c6f10e063cbc57c87fb2ca928060f58a00965b21342628e7510861b04b854b1989fa1404784973e960f463c8f282b123712b9e97889de880f132c3628241273a101c2774ad3897a5e72534c4c50915277e33e866513bd293e7d18abb08c92876178876e92cb2cb4583896503d628749db8ad3149e3ab45a34a4f965a2c1c58c8a69088a1254a8d89a1122a197cbd68a81169a2b9cb118a4e96333e8c3158b18a76f10ec3f792ab892a49ccaa389a108de3cc2899c7f320f9445e3fd87ef21f13e861bc85c18602042c7d044ff89fe13ec35485f901ee1702596c1eb2b6e287254ac0f71e7927963d7837292cb44cc88b89e5029a1bc438189650d121a9c3548b2d168e056c56984ab0ff21fb454a5243a4862a0254ac6ff0de2088c07a8a950f3645024b2c14d222e27944b28b4702b64aaa4b2c14d0a0213ec35386330de21c0c75687fa8897112c4b252ab9df22b4a866c4a321994a6e268961aa4db1b1434e52578d52579a7d1c5ff1f45469e15d90faa2b31fb48925155871210a4404955ea26707ac50e513188660a0c8d34fd9a2d6457415d8fd8a24f11642775125892a55c288cc49b24ae49ca88bc62b15762c6286cc0b103fd2b2e3f68acaa19b0e4c22583d6a13314a48965077892a509a54ac78915292b2e3f78aca9fe307ac5024fa7a19a45627acd51f12b53d5634792ef25da2b849258ab29e5f3cbc50086a715f32be49a9866f160d3cbe9a98b070c56274255dc4fd09f617fc55d4f1785e209f2784c6c10ca12cee26194c88c573cbc2a78f171e1218ac59d4f099e5e155478b8f0909f61f1c88a4f2f89f63c5c27e91109e2f15242b0855b09fa18ac8914f0989fa13ec8968549223d3a0638b97b8967713f427d8b3b23ea159c8f94b3b8aaa153c8fd4b098642530a51dc3230f410d9626583649317155c2b6856323e92616360869c917715242aa9004913b128cac248858ac24032367c6b309764a6a366c4cd2459188e0f586f10e06212c311869f0d465e247ac462383d6))) (q (ReplayFast.packedGroup 6 0x2b043bf87010df61bcc382845d0ff641b47ec8631275a3d748f1857d0fa141b637987050ff61dfc37d825120620494058876f0fa13d7677e93c109ca043c56085f908ba1bec9d68f498efe1f4277ec8871582095412b848b04a23b2677e83231e05221e9e08255004600b412b8ec908b2488425189b314e6122c1068a21039a221a764d3c1021e1bcc129801b04aa008c382825720da122c00687fb023e0db4b2496cb1eba3d241a78ec8a0db1bcc38284a709ca1fecb659035160e294422e960920f940d600d802d03e6061a583c25304a22c1a818d031064e0c948b55031a0620c8c81a410f958221349a584ef094e128c087907920f526c6016801b030e09444f48a571362055c836507b8de6094c38282510ff6271c52891e50646463a83cc25304a25b2cb4b94e706463f6c15d915e821f1bcc00d802d0e0a0944087933d0ff641e4b6590fd0646434a83cc25123ca463c83c908ea0db41c4191906ca0f30c8cb044fd98fde58a27ebc25304a20b343e08fd6938f3f644e3919b056a3fda822c11b06d92b0602f8ac124c51c0e12982510e0540de8c482bd22b93fa68bb91c3064240da560c4a31fd22b02811cfed056a46427f4c25304aa09449868fe914de408c86590bf0f6a0ddc1b78a98a04729bc1288253261a006c12a802d208a0ac4190837721c2408c54c87b5154d41161288253261a43d43e090fc9fd31bcc38287fb0fde2c26129825121ca43e415890ce9583129c25186f30e0a094483c8ac113d2295c52887fb0fde2c22560c4a709461bcc00d802d0e0a3fa4272933d15821fec9a34fe984a6095438282512d2613bc7f4965d0f82047c87a9107219643848a0836d208a0eb41a78a989583129c251801b005a1394179933d20f629bc0598ac12716094406696532eae17e409687cf29a245f419090f121e615448774b09a1f22c24867507b8de61c143fd8251210141e625384a309a61bcc129801b005a1c14128907b14de29444f582f505f2043c99e87fb20f226ca83dc4a709461bcc129801b005a1c14128913305ea0be4272933d0ff64d1c83d938aa68f0944b3e507b84a20334b2987c3026141e6129825126ca055c838906f20f201943da934720f544ce25384a3091a27a452b9133115226843f79306a267086c76080cd14b617e4098410f84a609440874fe989de1f0438282512052441c86596532cba29bc1d69140961f095412b84a52ef25dd424549c7858e0ac47f4415b803600b40c686f30e0a20044e38ac1161e056c8995737815e5d22b33d6a92ccd5cce25984b515355cbeb9784270846270ab97c9b9085a2afab85c7ef158127ee4fd9134adcf132c93156cb8fde29bab57c7ef1371582653789b302ae27aaaf3d5e72c115a5e3f78a56acfb42044f95675a42a11aab2ac2571db1594eb1a90cb064243d2b1ac327064a42fab19c25304ae5d62b14c7ed158d582612982512182435c15890eaabcf094c128973321a956d61c496ae91273cec449559990222102acbc0ab04ce0bd2abfc7af109155f63a693fcaae30a4c96855679176400291dc1a30852202425d923a9d4b3a9411954cf803e0054a67555f8726113c1eb5547896a0de4b835545899a046c11e54fb896e53963c49440a45348a497654db86f24c4aa67c6bf22a6045c11f54c982260072a58c6110382194aa51c02700424782a4cc81110161c1aa20c4952ace1372573c307252a0db49308ae70671509e913921890831b044205423891e5a5a9f9c6bf26e2007412053c3888e4eae24a84fea49b22844cb86d1249a20c28b3d79725d93ac68b394fa928f3a5c74e83cb05f5249601c85531d6102b63a38e85124a251a051c0ad014600c29ccc2bb129d25ce01d855f00ca25ca9bec32501c116de38a855f0b6e142a9bdc0c100a200729b9c56329454cfe91692f988ee08a294ccaed2ce94a5e23490eaa5171c7430f97c4a4a3076c7844899810214f2444ceab265e53a21f1c13b07c6222444c81a8a497170c74b90c6a46726544cf922710ce08d453ec6d114fa3afa917c1af03722bb2909d41f102d007600e922ea2e300748b851e3803a5d928f0c01d2ed53db600e8f6ca36f00749d54fa5803a3e928d0c01d2e5d3ebe00e8faea2af007497c41c5803a07128a9c01d26f5044600e8110a0b3007482c4f3b803a3cea871c01d2b313e4e00e8f929d1300747444aa7803a2a9a86fc01d2b2d1ea600e87a8a1930074b145061803a4a5a80bc01d2c69402600e92989fe70074abe4eef803a3bba7f8c01d21913f8e00e933e8e0f00743834031803a00c27eac55f2a813e8e17797369eff01eca114f6380ae511a78bc04d1e2d22f645e94ce9eab52642854f2f809e147a784c03900c602524c0c14103da012c4c04efb922a108cb324e73aa1219425a6c7fd080218b24c8c1e913212d1e00e974929611aee02580770282074c35d818c96831d3c17594689237085448d97bc966f01947bf4b33ad7a2432596c73b29a52c9621c84fe9643007426383070726492c92482112c5a594c01897352cf92c66262962a9623128406d95b4961b121423d83d295f3016c74e945f28812ab6164832115592bb600e80e92eb92b6e00e80ef26f924f600e893d006203940c346718ce22b6a573c01d0e5639ca1b4c01d06d20032570c01926e52b6e7228e470cc22f72565d3c31596) (q (ReplayFast.packedGroup 6 0x26c637d82530e0a0944b9b80af08aa0be43628817134f1eec42448e189862af21c2c7c109c65a4a123c9b3070a091a1d1c9b120d20d3c8da4385894a5de43bf805f04aa095c53442479366095412882472ef20cf490f84ad019a063c587818f019a29cc34f4247900226cc123838508ee09541288339019a1dfc12a825114024e2c34f43858efe09541288a010d3e4d4c1c28ab727163c94066899f0672219c254818f20ba45f43328a272c362ad21c2c25504a2280425a869f0926080c3bf825304a23c9492d8995133e108443389f70da2063c1d183ab11fe0d1c1a5915f0f6e456a143c4211e61091e3bf89b3048e03349c580f513f9091e4d9825504a20ce44d984ad13fa1dfc9c5880109522afc792899f10ce1b4476589c30f2e2bbc06886f302a200f454e87050ff61fbc58489a704a6091c1288a59070a5cdc05782f911c211543e0885515ae0a1c8dc4b0f93fa29ceb3b8ebe94df5aa4a5d49a988b626a2500c4ad140126ce0878a75136629441bd8a6e93672c3c12989b3221e5a4c86b87bb22120d44537c80114d526ce53789b326a644ca537c10f14ea115422d8a7320da29bc08791e314e92c3e2108b0f2e6e26ca587c447021e29d256ec03f1d064c22502ca052082411c1a8903e959f27f455f801b005a5acc4e14a29945226da381c2530e062b3c8ce82b723b92b3e15882c923612b361298251158f259415882c71fbd2af6587810e95371ac4974480184a609544004a4189263ff2514ca2703322a6a4d2cad709722a724c9c7b906e1221e0f88652831f063c55f4801899e5a320c7c69f0926134c128818f14262af444390312cce12ba0c7d353159e063c4c986651599063e34f818f0c2e4d4c56788011052221e9a98acf0d3e063c30b8801110e1acc25b89a50926091c9218f5128b63ff4b3a81350cfa01a4a454801934a124c123934f282226544d09227122a1994bd68acd157a264c51484b70d6619f411a921900d204d4919418fa6a6063c567866f158d063e016801b031e4d4c34f88012d322d0a400cfd90de61c1440096b50876124c8be908f148212cc56e866513262cf20c4c6f3003600b4382825103124b6283cc493211d3d46249825109b6423c92d945b121a0c94b5496ca942710ec2178abc941b5aa445649f7895227da504c44d2ae127de12b825113e70f54bf383d293cf080c485890d11fe228418d978e9353095c12891888d3f283450989e7132627dc259820d14121af44f589a9088e1c0401490790d3e182434e93dd0b2d279e5068a1314121af44f589a9088e12544f384b720f218244f98a811216489c25b8ea525de064c4fb88150ca52836504865f2b3e28327a4c6bd2be528264f590e5135127ce35c8a0893df0ac416491ae93d743844fb84b3085e41e44f5929b13ce27bc8be89f293df27bc87089f704a205f41ec8a198fca463a4f5c9ef21c227dc21786fb004600b43828a13102e20244f581d71e92279a4f5d0e113ee10bc4f786fb0e0a205c509880923e228641288257219605f41e984a91e7e27ac12891790f6e450c19191c894331bcc38287fb13e61fbc8f649efa1c227dc24a86fb0de61c1450c8a13102e2024bd6890b244e236447a8f0d13ce1b1481884d11e7e27bc3fd89f30fde452a4f7c79d21c227dc259845b095227a44f5837d1ea255fc4f74a19892a43844fb84b3085e47940c981b713ce490c50c81ef085e12cc24a97ad20f22434bd08997263d490e3598ea4a3cb43848f289f322fa4a6c4f351e593ee463c3f287ed141a05f437d8a2b0c623dfc0fb518f892a463ca0851e3a4e6463e4d09177922a5eb2870c6f304a60954382825121c2284c0de917713ce12dc8c787fb13e610ec3f791e308aa27a4892837d06f62c1c4e389eb13de131c1b6836f023e1edc19e51e3a1c25954509518f84a6095c128844f29aa11dc8c4c3d302fa52ca8bec4950876490c9395177a1c2588c50950e1a1c2279ca92866514314386870844f13e61fbc210915d892a2a048a0d54f1219438635b84952c66064c25b8ea5088a5cdc4f450cb93ee284c50686fb0de61c143fc8817085e20243f691eca15f42bc22d842104a2438485f846b121a22844cb90cb21ca3afc7928327226719f454850e58cfa2862870c84b21f9432e12889b313523afcb1a8f24a15f43ac41490f8a053594c8109028a143094487590c106465a4c88787c1220d4086b1a9021064640920d5c38903553b861908ee0a11f554426d5031841a40c2758c4931d6141ee5488379156d264e264825304ae07244c943e98d66136ca2d890b122603349138935046a1b2c08185e302550c7e26d890d132e0c7c93989f2863f136c48689971142094c128820324b63afc92f862b063e0c9c55e888b22a20fa48505079ae4a2832822c25304aa1334822506d891e1244537505d936e3b2c4f750358b0a0bcc2c1503189a2498a7aed39f1e7d3d2e3d783709e93068c85749bdae5e2af456b843913793bf6129825122de5e948e54ac184b60ddc8b749b18f3a285c1a9835120b9043e262810e910f1fbc51444e58be63d2a087c6f30e0a2b0408793c1110e3bf425184a709ca3d743fd8251206a40c40928f4905e62c244d85035a06a1dfcb578fd90f1241b43e885f90c0219f4594506d8df60bcc9d686309ebb043c9e08efd094e128c81a84e5110e) (ReplayFast.packedGroup 6 0xf14a9340bf800644f483f81e505aa3c6c44490e7017e44aca6282e1123502fe05f854505aa53a4435930f049251cc8349162817f0b54a74886b261e222487392c3254e44ac1249069228616cc89b4003a0fe02fc82590fb000644ac2b889551f9e00dc3d190e7040e0aec868805b258e52ac0428617213a076c09a828b017a443443682ef111e502cb3c4003a1f602fc825907f000644dca4f857b205600f40998e9925863f3c06e90d08267527c81580bb0b3216cc8a1937d10f225f43de8ea3228d000e05f904b00da43ec391907f0ba2000c3a481330472172c8738207143a43422e5c7230b9508e605f82388267149c78d85450afe3f3c01b8f6f03ca439c048886d10d64b0498785330a621b7484b808325ba527488690d1058a519a001d0fb017e412c83f9147026615142bf892b1f9e000c0f29472826702fc2f181330e4608e42e5c2eb28f508e62f1812e826743ec873820721a204bc09682f10afe5f2a05fd07f017e01f403a808100fe42747e7912b21ce43ec01b82bb14f102fe963912b21f6231c86887091f9e3c6ca4e90e7057641fc0f2803700ca3c6453c94f10aae427431b863b0c72025443589632266451c55482bb00ca0254435930f2676258c9d083df1d760d149f08239068e13d4125805b0206178c2e587ff05de07fc0e981330262215c06680bf12011ffea2a9679095204c408983311f491c2678d949d21ce016c1788e9b12aa15fc74c8725024644aca5590fb095244dc2a7870928b24e6c7f195268e132554895910d05721ffc3849146918f41fc87d88c7226e527ca3e902b225629ec06ec2c703ca155c06e932e918f41fc45b90e721f6010c46385450afe15c47e7912b058e079403386e711724d1a463d0fb04b2231c7e782eb12aa047c74c8357225640ac4d991470a9e0c842e78d7e918f178c021808b058e15a40f28131012e4cb4436914325823a0245bd0fb040f081c89589731f9e22dc88e8955227a231c8258a87228e0d4408f8aad2055231e4b98fcf040e44ac45b911d12aa44f42b982b1069e3aac55688c72056238c996837f0646450a53dc1231f9d22de4b98fcf116e412c53d905d824644da53dc8b7209625cc7e782b114f629749914a7b840e44ac4b98fcf00f615142ae92b9227922de4b98fcf040e44ac03d88b7226e3b6c9e9913c916f25cc7e788b7024a40aa45bc06b0e3a25cc7e7820722560ac419094ef017622dc56e89630b42253c89b898fa0ba451a4b9c207225600e453d911d246244f44b9855f226e51f44c7904a92e748c489e8a7b223a1c7401c820722560ac44c7904b28fa44dc9218973228e167c97c523194f6447438e80390aca382a8b1d143228e2cde3dc913694f700e4032820722560ac453d913d0e221cf459b894f1d56451c82594d10a8a382a59bc039118a258c960933d1cde3a042a2902b265a450a53dc03900ca081c89582b10ae229ec59b904b069e52bc436886b2582258c740828d22861b74996946b20552cde103912b29a2490c8a34a7b8ad229ec89b498f869e0ac459b8e812286263c89e87b50f86451c89b855f2485263e158873d0aca263c4b1933c966f019445b88bf12c621cc4a78eab295e451c89e855f15531ef489b4a7b840e44aca3e904b0562527c81583210e2e01ac5544207856201cc53d8207166e3f3c2a9854d226e4474a4f902b06421ef45549146966f081c918854f226d1c5e3de9146840f081c7e791632695081e53d8073166e44dc103902b1a221c5c9219347a2861ed48a34b37807229ec1589275228e2cdc43692c12611081e01c8a7b0562081c45b8e81265f1f0c8a142078e8e258c103934694f744f4388935714f63f3c01c8e0a94f744f49ab874722c644dc53d932ea6af44f42ac85511f9e4d2e9189136a65f44f4997855924623f3a997d02b0e8e0ac49978fcf267a258c4a993478242412a99ec71127214cbe388874705624e4498fc963023e3aac82551638e8e0ac48b1904b263e44f453d9323823e40aa98fc2b124ea451c3dd914ea6133a0497cc7b5228548c63a382b1024a048c815904b064200fc10397a7246223142cc911d25823a644a5913c8fff49d43ff91370246412a96cc655212e34da921cb37265e44ca919c73704a615aca53876300c625bc84e887326f6025c0f2907ea3e3209c886491b9056443239cc91b0e7240ac9bd907ea3db082c36086090b623b528f2c23f047a1a2497c51e3879651928e4c56327ed46e600c801503a546d6026946e94f70b2453d51af841e3fccb16518f9146170a573c4c708f20e641cd8ff315cd456e360915aa313124c485890d244e228490c81dd248d3cc625c8f30a2f339ecaa444e58d4a1392764cec900bd2c962478b248a1f011428748bb8aae22ea310c55d0c41456e0de96a4a26701949cc50e58d8652c2870c4cf2afd432e00c94a2a0db0b9cbec50698aa25eea82cc72126b13cde1d897a89e2f120482c47258e4a3c5a3c8c7911e6d41762bb941c8513092c1445047855e51c27d6d4bd1f594106237967e9fbf1264b354f51899e58da798c37b26453bc614093ba878705e41e14e8388fe5df241ac48f1069344601f8ef08c8f0b2c3234b43872e55da59ec6c527dd2c3e22d93cc96131b04a4c8844956f0e6c3f14ab5a71a5324a0b4a69896e34424fbc399035e4d5a4d9c0f927f1)))) (q (q (ReplayFast.packedGroup 6 0x44742a6803b295e21ac98793d70e2d025604380351f9e4434000911d1e3601fc1ab8f6321f6451c2b890d1012a44dca3e87c32256450c2a680670e8228ec9888534812b0d5c8a38001223a00ec2af86e701b9021e01a8fcf221a3c6c04a912b0aea021c7b1857121a2000488e8fcf226e4dcc11cc86d25023f540f4d1430f82453a04ac0351f9e019c2a2910d0002447478d8571012a01fc1ab8f6321f6451c86887410e3a249468883c5226d025688680351f9e15c42a2904b00da00d47e780670a8a4434000911d0bc602542988927125e4a0443a8eb712e2452ca6090d0812b07a40338001223a00ec78c85d70bb243ec1689373239221b4435914b25024b0498794c11d0a434436e88b9122e53bc30c8f5480db412c7e780670002447401d91370ba24e9c049403584a601e402589ed068a00d431a81410a8a16042bc8031022a44dc89580b9209601b404a403580f227b41a2874f28d2131c78d945721a2012c88682530002447484e946308320e6401880b9006a15142c08579226e44ac03880952096030487d902b058a297204ac5d1279214c201ac04b04a601e43a79469073200c44f68f1b28ae4344000911d022a2b9c06e85270a92195469b8df304b6360a000c0351f9e092489e8001277e439a000d0fb012a0004124913d006a3f3c2bf82390c6a425c32a909d040e4344a49910d05723bc211cc249227a00d47e780df85e20ff204ac0351f9e25542b98239227900d6124913d0ade427401a912b010a4b1a01ac001049244f404a90d12926443478d80590ade427476e90e7057e0194125814103d209440a68f1909ea155c2bd904b00fa4dec00e902b0172032401a809710ae2644a78886d10d618dc31c887b12c64e841ef83e507c2075c303823b0c4a4b8c2cc80df01c2127418084748af702548688249227a3c6c00080590ade427476e90e70aae524c88682bf03d243ec4a994df119115be0008249227a02548689493221a07a4045819303fa15bc8958655212e257c87382e5171e15c616890fa8adf0004124913d012a4344a49910d0ae23ca41d6c82922950256124913d012a44ac3d18132812b15f4124913d0aae019c01c83ad213a078404a886d10d64b04987901d0e82451c98490fa875b22dc87382530002092489e85570ade166401c805902824b74041910d006225c41d680b910da21bc8a5887b120a3ca42bd91370b66412c2e885ec8b67094c9bd90fb292a40aa2b7c1330002092489e805928ee44ac4b3914b075a443439185210af644dc29286170a8a0ba496e909d0caa425c2b7857d858e43ea2b7c1e100ce3c2469e886b10e24c3c4a485310bce1a021d6c71b007225c41d682cb29950ff645b90d085db42749bd904a849300044158825221a452c1e686290ff908e60008f29006d04ce45b90e68003000487d40bfa54e439a001c23912350006001913d000202fc8688133047313c401b4133923644f201bc8252295000605f90d10002412c001913d20fe3f3c01b8133047244ac2b690e71f9e44f412482ed07fa1d4c8a342499f9e439c89e8e0b0e1a1c2c8a59143128e0cd409842399f9e04cc8738003227a0b5483f80370ab2092489b92751c16451c385823922850926001913d0ab204cc873907f006e0ff48a387b90492450a1fec73d06a2520a1e2c12120550bb62b786d285c3451c11cc7b7229d04ce001913d017e434402d88251056452c88682e123c502f616a80370ad61b9c05e8097225642740f194ad221902fe000904b000644f483f8043040e1c4416490e7017e3f3c1e291430e5204cc4b592c11cde252c81583150b7a04849a691372466451a099cfcf227a0b2411c8133225508e610390e7227a0b2412c875b05da08e43ad807f04a60d5ca6e877505fa0ff494887b716110f167e7820721ce44f4164804304b23a0445f92c110e625ac099912b0eb60bb4a6992510e6e42748a383571d525372176c5450da504ce2ac8b2c817f081c873913d017e4b044b5813322565f1c82e413380fe514205fce6f26450006001913d0002434438882c9017e04cc7e785730afa44ac89b9069270e3b7a099c0bf0a8a00048688003227a0b2483f804300c252bc771813310da21cc8159143258225bc39485bd12960c549a68239a6de451a05fc00121a2081c8738003227a0b2483f8043017e450c74092c112d6000c89e80dd0e761554a694133800644f400090d1059241fc0218e81117e21cc2b694ae817f0004868820721ce000c89e907f008602fc1a991470eaa0d1416487110e524cb481580bb1cde0c8456e88bf0b3221cc2908015009e0aa49518fcf05fa02f4201909c817f2ab405f902a81bb4a9c89540bf85924cb48a18e81064629c2000c003227a41fc39880bf000200f401b902b1f9e04cc8738eab119224b406e912b20d244dc2be895682671cc402d81031e360b8c03c8e9f06d6510c89591430eaa451c2ed8ea30472260c2a2892d287102fe398805b0206000c89e8f1b017e3f3c09982e300f23a7ca21912b0eaa01b48a385db04721514a1c8e77125240ac4bf836b1d46450a11cc2e325865f2c2fc812c826702fc7e78731000644f48738eab118a232443d892d01ba44ac83491370afa1b5c96189572286166481580bb26f90376001913d0e62016c32b85732586246c03d82ed28b209ec13e939b1fc6) (q (ReplayFast.packedGroup 6 0x3c8738009227a000402690fb05a64434278945920da425c31897d10caa395201ac009227a000488e804900960134815907f21a2187c770401d817e003e004913d001e0af487d400f80024474004913d0e1e003c8a190fb003a44ac73e9147166e002489e873d000244743878edf12d2289498f902a803b43ec004913d0e7a000488e80612096007401a406180024474004913d0e1e3b6c0359137130e263a01ad02b144a417200ec009227a000488e8125023e44dc87d8edb2095003e000911d001244f439e870f0ec625ac9408041205625a498f90fa8013002487383fd001e41fca498034801f003c3a49147003a3f3c9e2912b00c2018c89b8123209643ec3e193d711ca450a031c00f0e92451c00e8fcf278a44ac030800921ce000488e85cf2676249c940925d0b3e16848a191a32055003e00e8fcf278a44ac39283a11d360c54030800921ce000488e80630b0244dc032949309e241fc8a5804511a6246448e891f261e21f44489337286e412c08f902b0b420384007866b27b10196886801d1f9e018c2c09137278a44ac030800921ce453c3dd914721f6173c15c86de806b443401a94c10759018e01a947e80c300747e78001223a15142a493eb225500d600e8fcf0012037c873401d800244742b1800921ce469c000911d0012439c00e907f006a019445e871525f1007600e910d0012439ca4983fc806b002487391a7228e0074886800921ce019401a90d1292641fca01886b12c601b200ec00921ce000488e803b00c20074464887313e1018600085632239007600490e7057e0194000911d00761f4c01a90d10012439c15f80650002447401d801d2256018c84e808525763adc89b914b00ce1b7438a828d00c2450a036d13321f5019e000911d0a163b0c2cf85a120fe450c1e8902a80c70074895800921ce0afc000911d007601bc37187430a16451c3da91430b3e44dca3e90fb0516412a00ec00921ce0afc0328001223a00ec98e800921ce0afc9d083e107be3aec1a2894d213a00d48689337267618dc00e91430f6a0d6479f93e0803b0194000911d0076092c38a97ab0a16007443689f080c3002487387b5296e43ea00ec6b5213a0944000911d09e63c642838ec320fe018402b88550172041c00e904a80c3181409f8d14806b04cc004c001223a00241758fcf0ac600d483f8001223a002417290d10e3a0bac7e7803b05d2443487d82af04a6018489580671a2240ac036886d25825f340319143226e1ed4373914680db000488e803b295e5f5417640638002447400482e521a243ec1758fcf00760ba488697cd265d0186000911d00120bac7e7803b05d2443487d82e521a2018443692c12f9a07a2030c03520fe000488e800905d63f3c01d82e9221a43ec17290d1055e094ca5797d520964274a3e937b226e297481540358002447400482eb1f9e00ec174910d05ca434415781e3006a22fc43994e920960184895947d226e157c32340618a9a5efa01ac2cb0c35002603680091f9e000488e803520fe011487d807120960184031892310ea158c048406380c64cbc0048fcf006a41fc0008d51223901c6031806d00123f3c000911d006a41fc0228f1b00fe0d5ca3e9147225615340338071228622e447390d1292e40aa038c7c300c700247e78001223a00d483f8f1b226e157c031910d0c8e4344038807f2122511a038c009025d018e0048fcf25ba42740318001223a157c036803520fe0114048886d2502234c8a580712056595c94590d080e3000488e85a1042a1424868861707961ff2036c0091f9e00d483f81e303b6443496e909c801300d483f874f1e36515c868806d20560024825812d0b021f0c8a18327000244742d2804512ea21fc45f93791e6e452a004c06d2056000488e8f1b28ae434438e80790e9e00d483f835721f6451c00491370b021f0c8a185a527ca25e449093790a1e452a004c32100024474004808680db049408f904b00f244dc0368071010f4f4c8954071a13a01a4000911d1e36515c868871d0e9e51a41ef803520fe149c2a39097112d01b60248001223a3c6ca2b90d10e9e51a403c803520fe4b7488694eb2256151c000911d21f60b14a2740358e9e094c0008f1b006a18dc03680711f9e01e4a34804b110627b42639097028207b475a840900623fc4916830d0d221a24349848b0196087449e83cf25f901c603691370002447401d855f00e24274031808721a2524ca60910d2296077c38c809110da4a04285859f0b42450c39f902a810f15f4036913700e242740318001223a157c01d8239012501c601a86370e9e020c0389291225501c678d80831ec6434496e910d0ae2000488e806d226e157c12980670e72021c8254035806a01b63e3914e806b000488e803529264344038979513da3a4403c912b1f9e15342be806c80e344dc000911d006a524c868871d008e4b7484e80dd1f9e41b40f985450af244ac038810d2096174429889272502550428693192286185c8a587c1079a11a4be9818a821b000488e8357023e451c81585cf0219037689b8001223a00d4a4990d10e3a011c96e909d0e9e3c6c031855f010e412c7c3836321f60fdc1638d1101263e14815886d062a0304028821d051d02562cf93252a81021e0818950806b00d404a812f012a412c04380351f9e44342b880dd0002) (ReplayFast.packedGroup 6 0x19c3e8811d025a03dc3cd4067ad2609541288a0100de1c04379801b004600a4033846309564684530883d2c1d019e128825305f202ccb49842100de095c22684cb0286107c40a885900cd050e400820b0df6006c011802d0052073c360811d256e04b407b8ee70d3a1824be4815a80c700e4021806b00de094c011802d04ae010417982472142018c4de84cb082a105c40a81ce80c73ab40314141823a04b209fc25321ae410c84a834f145101060118029025e200408e4039808601ac37d86f304a6006c3828251027e01043fd80390d4e089c0bb936908ee5cdc0578e7108aa0be440b876d0f76148442486910c6500e6021806b027e01047ec86f30e0a1fec0ec82530036094405782f90eda1eec3e387c10a4605048b591df1fee475c8e780390b3e16da0a0c25304a2091c0a091b3231a406490880391dd905061288323219d04fe37980230e0a00a402087fb027e089c9b484771002047437d82530e0a0944b9b80af2e0a115417c88170f7a210a09fc0411fb21bcc38287fb229904ce1bc9118820f17d409840dd84a2451487e90d30646091a037c10f062a091c252977921fa0e1455e406b81be01bc0838493008601ac06e801b004600b41288133030e063c09f8247062a3b2425790312dce0734509831e827f124c12890bf20e20eac1d8908e8267124c9a982510266137448696a909264d4c09984dd121a265cac890ae8267091c18a8379100241ec33e89b6820f03749a98b030cfa270a06ec06b008603744fe973708aa116c56b8abf0712041a086c8670435041e55f849904061bcc38282510ff6497c3f7899521f2433c47f8317048d037603580432e6e27ac249845b0842136c486899724be063a05fc6fb0e0a1344362929b246a205c4d8884480d7010c05f806b021e2004b9989a480d7043c37d8253004609440358801153a12f451796230d8a2bf4948923515e6037422682f70eda2ba429490db069a43ba06ec9c313fa094c00d802d157e2b3c0c38157069a41ba035c0dd100201aa06ec4b520621b1491a880114d626dc223810f095e113485040bf817e0c5425886fb0de61c1412b82471e063db488b818e817f12c455e4043821a2964021825504a2411405f8a55096a041c4f48a0114a2037418095bb1e0224344cb92eb14b6298407b84ab20420e9c52b4107821a2964021904514aa12d40868a59008609440838a5101ba56ec85f9441121a0c9c378410d91c2010a05fc25504a212442498a51140227a2021ca1f04aa09449a98a650086296408780bf094a033419d877f271603d44f4404384a212dc0838a51008627a4086944129f6408407b8a5a808712dc0838a51008604361bc880114a9010e24a84b704a242fcaab84dd1ffa279cbd89189008604dc1f34107892a094418a8247288213743bf890d2ef25aa425689e881bf54a408740dd94a229641bc904514a902fe12a8251279e043a05ec5e925d102e6440897a81271e24577409195221e24594408789562982038d229259d01be34f89fc80db0d0c111406b896a12dc51340679606292c4f093ab16910196311942f22be0b0c8c540638de6006c011870500521fe48f0818880c312d4024c7ef2aad011e2229158808b12a4a0f4041895626a201dc25304a225945669022806f3a7402b8630806b189428d89d6803b0e2421383b2801f09c48db4009881e10242454003826a01a44284001801244f4000911d0ac2000c000800f001216342ff800e8007002489e90fb003a439c103800321a1007687d803b001e002489e8001223a3c6c03c801d0e6a1cec8958577226e00d402091430b3e19d486882e328861cbc01b4041801244f400e873705c10076000911d0076002489e801d0e1e1d8c0209137144a40ac4b5928112da238c96090fb001e160c4128ec3229641fc03390d104c226041d080b100924b6c0a180b327a23a442638345083225041c1404180024474004913d0e1e25ac940850d0c2e25a4987803b001e15dc89588251d8640748a5907f213a07b44c081411182434200ec009227a000488e8045008e41fc86882e32982452c00e91f08077002489e90fb05aa0b241698fcf21a2443400ec4f122960024412913c801f000488e800f1f9e01ac8a58061250200748a18041205600ec004913d055e0b5c167910d2cae434201dc0652256018c000911d001244f4387876312de21cc030928100d6452c0078fcf00764d4430b94af20965ca4369401d803a1f148a7406b801e3f3c000911d00c24a0475b40638012018c89e401d803a453a031c73d017d00760078fcf00024474004913d007601849408d89226e168481594452286018c032912b0b324d44387806b228e1cdc3b1896912de258c43997d720960204060801d21a209442dc8053066a040487d91572f8241fc05e90e6803b4b04000911d001244f438782610fe200748a54063801244f4157806280d7000488e800f1f9e00ec0309281001244f489b94450f6e450a032d0fb001244f4000911d001e3f3c16a83f480c70b3c1b590d080c343ec4b5886d000244740078fcf0076002489e82d527f652bc8a3904b29a20fd4895401da5024b0475e89170f42166430b83152705003e004913d001e439c00e82e71235007687d803500c2002489e801d25b2516448d4061801244f403090d1059243ea030c2af003a))) (q (ReplayFast.packedGroup 6 0x111c5728ad12a2e278a2bec0932da515ee2688815289515de2bb8ae48af320548704577902a438455c4575a4e615ce4ca88ed0d722ce22b8c4f509ee1ac42ee456fa5d60de4b6b45658c2207040b6917a8a6b1254bd6436b89e613dc1b596c68a6306bc0dc81cc8a4f4dd428681410479143e28691e4870713cc27b83831445105e11484770a1a08f499f81b3082e0502286c117022600b2285c141271d142628384c90d4e08f491681bf0d26073414584e28a0f045cb0c446d88da23b2278c7890b5913962f38b3089c7016c9e344b18f5e243a20bc6930515103e0a692568813064c9c743ff85060fca1fec0cd02610fee2c8803087ef460436843f5921a5eb21f3cab3137d0f96a0b94d116790f869c28ead13b10f468f695fa879f01bc01685190c590f3632883c78eae1b4a1e2c99525d50ece249843928123b2a1d8c54309ea44b21d6c5152c4d0eae0e488152da50e9e1c9844f1db10ade28882b70fca3bfc7f3877f2fc24bca1c2c42f2e490e0e51c92eb0f120dae4ce89330b590d663f288330efe3bfa1a6d21700610d0e10284f909ee1a1c45a8232866b111cbb4433191da569a190c0b103ed0c7e24a820509f213dc476890b132a0bc654082ed90525042175c0b103f50b8e361953e85c309a43b582fc85af0cc47a042d38fea00c2167c67d17ad0b3616691ff0a9a4822166c5650ab247e2165d27318050b1e27b84f911d10b1626395ea8147144435281772bda0374842860d0c1601ac07680a3057f1d942c642b78d4a4d3ca19814d133e521484242b3895a03d4930428f885e10d42148bb8851b12547999410851707349bb80ca84c3059c0e6425f8d7e095e0a1824084ab4a1c10d42539f462112128cff9057e4672125c4ad04510926267926e848f046c1b8423b85c646d200dc01b235d08e600d8b088443006c55a421f80364dea10ec01b299d085600d88928147006c0514207803648ba0f4c01b2931078e00d93f283bf006c94c41cf80362c820e6c01b15b5071600d8aec831f006c8b8418980364c5a0c3c01b1f5d056e00d91568287006c0e241418036454a09fc01b1e75043e00d90e281bf006c74440bf8036437a04ac01b0f51024e00d90c880df006c830406b8036405a02dc01b2011010600d8ff28077006c7f8403180361c1a016c01b006100a602d91e280472f1c5cb8379174d006e09f802300360abc01486fb0f820944379876f0a8a1eec3e390bf017e43c487a90f70afe15e4876809321dd00a601480df008100a640082530036094416680230f8200b412a803b0052111421f8449137201ac4e1403b848e01bc18a810e8053006c157803b04a6094416686fb0de61dbc2bc857f0a8a008c3dd87c70f8245848e191bf238a46ec01480938b9e0252035d21f021d00b600d802d012601acaf3409384a6006c128802d059a008c049814102b6043a0a0c1870126094401686f30e0a095c1e983d502fa1fe2049c2530036094401682cd00460abc37d86f30e0a11dc55e8189095229d43e0876f01623f5c04981430ff205044e3418988ee2af40c3cabf04a6006c128802d059a0abc37d86f30ede02c421f803a82b71f04bbc414382fa03720a0c7ed15e901be035806f153904fe00d825304a24c32037c01b06ee091a016c01b01be00b403740e3a2d6466c15b91da81bf008c2718abc81bb139434b963e80df01bc05fc01b04a6094485f90d5056a3f02048c223044a11dc344824080df006c15786fb0de6094c12880b10ede4c32035c01b06fa091a033c2c71fd5018e15d8fda80871e9415d82c72099008e06f80230083006c016c24706fa0ddc4008a9c8047006c15786fb0de6094c12a82510046010c016804108d2119c1e38f610e06539c1fd93b90ede15e41ff86548087008c00d82af0df60954382802d008211a41e683c71ec22c1c909881b23cd0106011801b04a609440f994e6807f17ec36c402d9dfa006a014c01b04a609448b29195056646f2011d0870036094c12894e71dfa1c0c8ce916f055e1bec3798023005a1dbc9d685450af247448ea928b00e61d1c48c930f203a14d49c990a90c6e479c0f893bc8037010c379870504a201ac037801b005241140208247007e40c425587fb00c60de45508aab153217a43f789fa80c719e457440418052006c021806b017e1bcc3829031007e12ac3fd90f92d5e19ecb85403f84a6094401c40298036010c014959300d500a605f825304a200a401cc76d1d8900a64f0867f1629006e035959304aa01ac1288a010e021bcc011802900361e6c40080f70bf2050200dc04300d601bc020825504a22804129801b0bc600e40a180dd02b500e653a8a9109f6288200dc039008601ac02090f5041643c401f801b00ce06241109262807f010487a8251217e01ac1099025028600fc12f85a301c5006e12a825114021bcc00d80f701221db429090ed0b3e19f44e6404184aa01ac128804300722804037820b0e021bcc011802d0e0a095c03186a90d4e1e6c12381430442087c93196e7099e07340c3818900820bcc08f92ff137a04fa0c4c7cb107a1f420c3c25304a2061c0adc12505f1018e021806b00c6056c0c3c7c301bb1f1c06e415b84aa094450087010de6094c17c81250bf21e6c123814384a240a2031c039008601acac9806300cf09541288a010e021bcc01180291002) (q (ReplayFast.packedGroup 6 0x1acc18f416382c6028a21ac0a30cfa19944ee44098ed21f421fbd61b02c50e0e94885430683020482a4221800e080c27c84f707ed077e24981a30d6e3a920e3c28305b1028e9a982211696001c0518b0507061344b0d89e32a5e2d14304965915a21604250843509b6423ca2d925b121a1f94066877f11421b440a683411e7e3ea43d587a700625b4c0e081c703be2cac2fe8f6715250d069a9846d1572001c0518b05070613441108b4b2c36278c2c084a1086a136c48688a10da2053492d877f28b6033484787e52cb22b4420488f52a5e2d1440a8ae5271e2014304800726a6064c1f993ed05062cac53385fd06822a4a236d35301462c141108b4b0b02001c1c184d12c36278cb2c8ad1081223d436290e102361ebc402881520aa0dc47c58ae4886b4d4c1108b4b07061b140518b05096a12cc2bb4409800e12849a9889f12162654bbd84db08d620cc06684b5064a1dfc2048ab884434d4c59c822107074d4c5268b390d720e0a204d45f15250e0e9a980a3063e2c12051d35301462d2c1c1866b13c5088635a840904410e0e9a980a3169610d41c18ae4886b4d4c0518b4b260a293435b845326a608840c9866903fa02c458b4221800e13dc27c820311da26542508221103620c21c1c8090706293435b81a304410e0e9a9938f1672064c35a8221800e080c27c84f509ee1922051d35301462d1411089e322b62b947498a4d0976001c10184f909ee2ce435c88ed0686227c4ca81930da249cc0a68ad108b207e2110d35307061fbc56886c1167210d445a8220886b001c27b84f904061a1c9a986b92fc629321c1c00726560e0a1d6c1570882493a1c1d3530d82001c2508ecb15a220c44ca922704434d4c42695f12fc62ce455c92ed1499028e9a980a30cee278a051c7ed000e4d4c9a79699029a2b4422c867321b22c5a003d353000e0884582800726a613140518b450cee278c1c1926515a10e0e9a9800701462d1432f8b4b0cee278c94d8a4d040a13e427b857484434d4c00380a3168a197c5a5867713c64a6c526820509f213dc2b98aa28147001c9a98a1b04422d2c33589e31d422c140518b2b2bf64a7406685b281474d4c0038a1b04422d2c33589e30cd2028c58b4221a6a6001c50d822126d23a84582858122b60eb45724221800e4d4c3608a1b04161a9c304869d044229341c188152c2e2ce40c986b9086a2c1425b8581092a3a9221ac38307c321349784383a6a6001c1108a4d040a278c33f8b170d82286c10586a70c121a7457284bb033210d41c184a7098a0f840a6818315a20e243f7849b076e23bc47a88ff2b6a0bfc402848b2c2e193c29c92a087c3001c9a9934314350e0e003935313c62b9421a8a1b160a0e0c2db83ad8fca0a321c1d353000e278c1108a4d15ca10d40cc867f162e1b0450d820b0d4e182434e84f309ea060c231838300b614e488043838d82007c2ca929f270242ac28981e88443001c9a989e30cfe2c5c3608a1b04161a9c304869d0706088400b80c90ba10e0e36092fa85c712b407a822a815702acb4180a10059098e2fa966e848b1b0c0498244800f001c5058263000e0b8c2f185e70bd2281c50180b10cca28543378a0f06d71824288963f0b0a05ec0b58539005a07142c992f285c7001c358826309f213dc365895912c24a1448a85710f3a19bc3328a0f142a456c36089f91cea27fc23697ac85af123cbd64263800e19f44d540fd81da03f401642218d4e071c049805b0759001e27984f7000e058c3538ead0cfa26ec11086790cca49cc9e384df139227744ce80cd095a4c6c49989b509e2273a110c1631d5a13e427b89bb0cf2199493989c913ba265417189af040a5caa0b1c67d0b9500462688220800f13cc27b83830cde0dac75695cb019a001c4ce893309ca16a2003c66f06d63ab40ba84ab07c2557c56f95cb070616640ec820b000e4b8c4fa83d915ee108424a966512262cc449a847c800f0e842798011000e1b8483a911b02c6217445f881b1052447c975800121fe2a24131883b05ae430a1f0c66f06d6572c0668ead09560e0c2cc84f30fca0f847838607282255bc57b460789e613e427b8995133a23b449986c90b510dae1b587e5070613cc27b87fd253a089cafd848d019a20c44ce89330b5a25143c48a8486d70e0c27c84f70cca0dac56483d124e61fbc94d899f1e2a290c35988ea86d74a7475095fb26d2033457f8a8d0f120daa1f0c05526890e0e1c183d125360f8435985fb8cde290a1f0d29b03b213e427b866f163e0f845648a430bf649ca1e8c6650c0d0e0e75095fb07062bc48f68aff0cc6028c5754383844e12340bb84f909ee0e0c10286b3096e0d0c476819312165d040fc4383abf603341138477253a186cb0d83d10705186e11384772bf6186cb6480ed0cca291c36281410481186e3328b228c33089cafd847908ee03bc0728526814717cc0514417a4ae03dc35496c902ce105a303c66f167d1816211828c8bf70814ab945dd82ea465cae581cd0376176604d81f681230244b0e817302ce14322ebc02f14710b8e361860902de06042e88eeb012600b429c82e28ba31b0c30486a7041608fc99f93ff0125172e33789d88b7b12b4a9c4091836e586cb0e809108fe11dc08b84df2e2a07322dbc6a7245516ce1b587891525167e22a8ed88b034d4c210842f0876) (ReplayFast.packedGroup 6 0x3f8c19c48e38ed600c2470c4c50471234e03781fe91932d44a8c8b8c8e3f1c7cb3848c7890a052c7f148c18d82503245fcfc921e20aec86e4897809e012c316407b80ee01eca9f460f8c1e225a45ec6db0ca1022629c8088917339cc38748b78e9a0bea44bc80f156d224e17c97b5254522465a6862e911f09a417c48898d82257494696fc9107524432741e780fe01d417d41d583aa3ecc0f38fc291035ebc456420f841e49ea43ec265207a495215cc2b91fd51cae19f872b067103ae01680eb019521ee938930690f315b42b0900290eb163c0858a5290e7042c3a348718d8257c2437c17d2c8121b6408880b017e12a4132876d06763dc418581e890d70c2ca03485f89522c2a3abc7570e96162a3c8c8370f211c2e3fb870a90b7182432780852701215e1d38cd290ab2a8c67d4853896612d46d6485181264e3a41ec66f18fd20ee33c866f18e11e463c881e890571ac42c785e70bbd2006afe97e72c811ffe7ac86ca8af31b042bc47f9a2fa31323f8c67919d51f8e329864f03764ec21e6c3cd282d1f4ea55833c879b06dc36183cd26d51ed63b587ca8f53588c231828f221d1cbe39794108f4b12d4b4247a388b63bda3d0c37b00e11de69138775892a0bb204cc30701311d8e3e382c08eb70cfc19e80571fc51d1e35997208e6b0a3c23191028e3b1de40648596851f1cd4147871c8e871efc978473f8cde36da39ac28f0e691cf6132921e8e771acc6794739892a136a39ac44708762eda397d273092a1fb4bd68ddc8e4b0d5c32c471d978e11046ea471b8fde1fb46f3471989a21e3c3ca81e904721c5e3db8f3e8e2b11141bd846a8e1b1c3476a470f8d165182386d55d26d119661c9841e8b1359e44518588804b5854310802523e50b3616686588e17145cbd147098d1a032a383d2a729a249ba382c60f0fc5028622d8265014257fa373c961122a5a1207dc1bb0dcd03ae07580fa8e07126caa747018376194403d81f68df719f43378bf08de71204a5e8fe28de319bc67146e9aab6576c58c46e7836200b2371c5390b091b860d8816703f106ae21381aa80cf019c8af46df827e297a36ec021002a063236cd73f2b8a2fea36bcf832a01095624982548653235424784b506020ca4b5e40fb81f600b20d4c67919dd004e0d4936d002518563ee81470c291b262478efa8d3f131cad84697871210a4ab64687856e33ba340c0bf0f9119d63f787ed1c09195e8be8dfa81571dac055963a8c9312b4b764647909a57c230fc7fd21f1106e359841a8bf717ec30f463b8d9649f497546399142489231ad6a91219001e0a5802c8007001c0014629800e29f2144c0070511004e00380128c4b001c42f4623800e214230fc0070dd1186e00389028c0f001c42945fb800e216a2ebc00710a9174625b84b51979172e91392ed1cb916de3cb80ff271116ce3cb80ff248916a63cb92448b0303fc9fc45778d6232022bac3892a7515ce3588bf28ae33dd49094513885a3d9220dc6b119f90d661ac883086cb0a4c1b281030835020eae982a50106174a12fc4c904be03049b844f9915a22bc44588f92d8113de141842b06f6464227ad44925dd13ce2548265072627ca1ead7e707a913c642696ba89cb12540818f9d05d9129e976846da44e0bb6485899505da136a21ad2eb24fa00ba1fbc4b706f2538c97643e784ee541c01b43d1913e26543158f2487631fb437f42c791ea2364259837b05065082110c1cd2dd5058e28a962081471a940e285192109001e27b84f501460b1c3328679000e0f4421a8b13166a058c08189370bc6179c08b80b12c4214445914163a82e0b1a003c2c707620eac051867d09a2058c00384f509ee0fdc3588221126e1b2c081896125ee24541f389c48443028c1fb86b1058e13442f3961b0762028c33e8221139d0fde051867d058e1344b0d89d28763028c16384d107ed0e0e3ab8382868707a42be431f913e25644ca8ebf28761b2a110c0070942028c10184f909ee23b4110889f12b226540a68ebf0d9650cc41980cd0bc61f943bf9424858f0c7c05182c70cca291a163c31f02c628c40518007058e17ec33e8ab3135e456c51642c7863e001c051820309f213dc48a8a3d0d621a1a0b1c163063e001c051820306863a4c2fd86090cf228cc51e86b104420b1c0a6895b2c7e175a1a1c343098a0c7c52386c52b660d0c18f8a47098a1b14120884d07610d0e33280a282c70c7c05181630cfa26ba0b1c0070146080c1a186b1058e256c01780070942028c10184f709f20d0c35888eb133e20cc3bf81630d0e22a475f80cd04420534a1987e52f060b1c4ad86cb0bc64b4c4e781572fc62b0a1a1c0a30cfa274a18fc0a30d66001c10184f909ee0d0c250868711d60b1c45a88a9133e256c10d943310661b2c066943b03221dfc18f85e3163e2bdc9c4884d166257c49768ab08687001c10184f709f2028c35988eb133e11b4ac8834288db028c359814d04410d0e00384a1000e080c27b84f901461acc475899f2a86001c05186b309ee13e410186871152086c0669783058e256c36585e311d6267c9698f25000e028c35984f709f2080c34388a904360b1c4ad86cb11d6267c2d1831f15e20d0c25d8ad9219a11b21a1c00701461acc27b84f904061a1c454924711d6267c1a1819303ba273c0fc845908db497c561431f8146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x862481c67d0cde2e7a397c67d16a5086633e8b9d0bfa2d7a056c6b1127600ba019c109006617fc42691388067042431b895f123e254430492f10432257426186c3167609040e0913921fa240c286812321d200cc7e8835122925344896855701590866084895f12a24bc448f8609045a1acc25e89550d961d1c0c9895b0206042c4cb86c1098a086444488452a7e1cbca8487bd12ae128c27484572e6201945c34957ae06255a4b1c7951ecd257e426810892bb19e433e8b7292af4bac9398d5e92ab19e433e8b730d9e2f223aac7552615254e3fb81852c79254633e8679175522f60c2802c8c9f22f432747658eca1f3a48fc67d0cf219bc5f148518cde2ec234cc851123d03ae7f180ea858f10ac16341df8976077a110c0190441010e02186988807100ca1848e1909a2382473c5e711cd1ed63ca87b4875b12641d6494d8952561a4a5c3071a2d251e2638a08928b124cb33486d88465bda35dc345208d194e21d95e289ef12dc75241ed83da1aea0e7c4a9039d0d0e25a84b7196d042627b865109ee0d0c08485e92ed913de08485eb0686179c33e8be0868713dc1a186518cfa2fa21a1c4f7068625144a0867d096e2eb43bc92ec89ef19f44a283430212179c5d78b77127a2e7424a8baf096a0bb48be866f244e2efc5f89219032618245d786c10ca6194440a886d251a2f345c5846709ed0d0e4a389450cfa2eb44e584b5092a0bb433788f517d60eac5e5842f2f5a0a34774890d0fce206c3f587ef11422ef42b2834316ba2e6c101945b24360c043c188ff01aa033c1c6816505122234981800307e5251e08486c30bc6251c268938f282e52f40e081cd0a1a02a409849478212251433e8946929354f448649478bce2ebc5af84b5092a54f448696850a6a136c5df8bcd084215ea494c42d12510dd61ba8e350bd238aa1bac5eb06e9055e0ab979e871f0e3c1444945821219f432649198512245e1ae85d506b50d0e42883428f4b02a4049464d97aa179c5eb45fb9d7e3c9406b80d10f021e142fd44fb81ea3cf219ac961122a1e92084c9170c9a042419a86b30d96258448a895b132e2eb424a863b10622e4c3f29769084212548be97ad088a2e945d38ec716fd0f8e9788e188213245c3268109066b1acc3658961122a0cd2084c9170c9a18dc25b86b30d962564913823312c224544ad89972e46042410284fb092a20c4bb4917d0692241c3f383e28c9b193448c89418cfa2dd248cc64d123219f45b54919922e193433e893d12322da249ec4b51289246631b8b770d6200bc48c866f12b62d3c5bc899701ea49cc79e8b6c925f0c241858596922f245c33e8ba892434bac6b349178c9a19f448b48c989525aa446482d092371ac43598ce0922f2f5c5b88873897a21ca464c26508cd1a0e31d92eb0f121a0ca81485397aa18ec5cc472fa0ce46b41a791d88c9b1cbc3268853175a370435886cb12b625844cb891520ee36ac1d58dc290a71cbc32688530cfa12d45cd8be909220de454d48538e5e193433e8851096a2fa435884950d964ba44ad837b132e247c5c4892104ca2d7492f8bbc8e5f24f4326872f1282245c48d8d5325d626842b289152c46214c464491b8d6200bc4ac8961250a245448d863b125d245e5c98917175d250649e864d0e5e19f425a8941173a25161bc94e492831ac4017895912c24a1448a891b126e2e5c16b8565172924f632689210e5d232652290771b311ce625482d08e5f1cbc39c892b1192354c2fe8c3e91931ac4017895912b6258494288a1122a246c4648ec1125f41dc6a5492b972617f45aa47398cfa12d424a8637125e1ac4974837912322d4a397c72f0cfa21443378bf107562f34217828d0fde0d0c5df472f8d6200bc4ac92851236258448a895b114218dc397873911923b2c428892b15660d0c6cc48c9a0ee30da39cc91916a91cbe358802f12c2245439784b5088e1ce2397c6b1005e2564942891b12c2245438c84b512b6265c42886372d0a1c54397834312322d5a397c72f2802232249bc4b506f256ea497cb5f2a8e2e72496c4912f5924ae55995011b5d24a624996648f5315943d4464d8cfa1932428c0f101ce21421a1c4a90e32247c19f827104e60c24185834292371b0ca0683a50f3a246a493d40108cd2466101858f0d6219bc017895912b623b445089971d7e1b449398895a866035c09c81650fce22541c8464d97ae2f542689417271e044c049864d12312496049824092471244a6d4921a71e070436184d1297a073425682230e321d6a48fc719067924761bd80488adf12542b74709808249522b2c6c30aca1c2407780e50a1a024c11f47098d8615940bf850f01261434384491b8206239a0bfc4ab02fe088a48cc6b10b1e4bd4a0b938f0f3a040c08985e1012624e44cb927325d62ee45cc97130cf2061413880f117a602a428a805c8c9b1b04b89867917a617fc05485150b0a163432689a6922f1ac431d4709a45a1204384933e8b2b1ccc01843118b2a0c4231cc49b20e50b464cb8638857301340258b0d28e9094612891cb23520aec7ff425184a20b4415c490f8206064c43444039d22503c2018654920b013c2924639aa8618e2481d28d2ecd0cee9618e8d06750b5616a82bb23610e761ce80be91c31e9c47049018d4a145c31643a38746285a475c7972d15239e358953291cb) (q (ReplayFast.packedGroup 6 0x2a0c20a42c7858e2722266d5451516133408d81ad03660dfc02089fa92970a4cb41894b08aa27fa4fed417271e4c148628117022606b44fe4a0984460534ab24a07ab96432cbbf959d01ca280e04d802c94030e4ca6649ff823204544fed5970059028618380a08eab132c96894890eaa21224fdc0af024d023e2eb808e93f305a40bc802c8e13064ca4340a181421c224fac09b03f50f5613983d52b4927ce0b4802c93e335ec06d8c6a93db10bc0ef49eb888a3492126c24d049e23fa4f4c12f13cf04c4bc680c102390cc63018330924b2a0c17c45098d6a57d225fc4bf109a1ebc2848a5e8ca712dc10283890ca51b0e361892493c7046476982950f7e0dc24f0d59b25d927762fe8b94909f213ca9b49d993b210ac5c049d9970610dc5db49d7ad465da24e9cf311393242c25a837b1391273e250924c939b25dc3b749cb8f4e04fa4e4c42b09ad21f6132925510fa5f9c58649b1936214ea4e2d74725be1f424e1c4452e4905b62558ef902da08a60e6822883434d4c0d049bfa44e4bb45eb41a1834254a40d08bef174656dc2fe8b6490a71594429452f896a108c1c48b33124506865f7852f03421d445ee8b7d22fa260c5e241a18a5e2f745d184910f1217f4975805f16ca268448a97ad17a2131c0d08b7d22fa5da45e28421230e12ac4a3839305264ca409f826d0ed60bda297cbdd176a12d44e289bf174614bc5ee8bd12552272414687ef178914be5ee849513862d94b438bc50a5e12a41c981710e4a24345fc84db291a1084a4749c397ba16f44e1814d276e2f124e2cbdd176a12d45be89bf174645f45e289c513932f7424a8bd125525eb4b92890d17f2232427d8b64938b2f745be917d178a12d44e18b6517ea01c4976837b141a09945c849c397ba03d479e897917f2461cb9249bf97ba24f45da49bd827e21224ddc041025526e617d8f7b08c526de8fd8563202526d695b86d32e5926c644c8752935f262cab347538ea64a9c1b849ab826a18a2206c40d1f25261eb5892ec92af54ac4ab4313930e0c4a4d4c97f0b2d05fe9c78507282e06fc0e6817f0a1908563758214934b19bc71b46578cae33da10ac7ab042926464268406931f0c340164989adc652d24bec28f08c64252284d51509de11ec202836e8343046c0d040df8a0e142408980df09c6016c23c80ef039a050caa94853895a03d44be817f04463abc0b686890a1a214a4c2c4ad01ea26122fdc6c521c21ebc08d824708264152297c7252d5114b6297852d0bf5261e1b3897e82e31c940b84985a71e505c8dc803b044526064c0802e9307133c9248307095204f4aac8115003601046848fa4930323244ad497fac863cfa439c5e710e51d463d78a4e8e4b0994392417189523c4c18484cb072608349bf817107b61fd43fb8f6d027e1eac79f4171830a05c40a1850d20a91c962548f130612132c1c9820d26fe09cc138813f02863cfc39290548ae31d442b84973861a25ca4bec0f5095a52e4111850702da3f8c789497981ea11341329255161a0c240ad809d053255ea4b6c48508f60f5a430d2eb1aa9214e11f8861024d0686264922d047a1a240d0437f823657bcaa242a18bce30fa0d0c5070a1206fc0e68989024e012c11240338066133c360837f12da19f45ea89cb0af21ebc51f8bcb16ea25e421784950d6645f427b97252ed20bb45de8193033e06845f58679121a489c9cd953f17be228411a85390bfe040c314885306e20a845ae473b92160f44add46258d621cea115c30d08f61a9c11586250232016a4bdc609130925e625984b719a5214e183804110a6577a4bacc2d156635aa1bfc37f0d861b340194853816604aa238c79d11810cb6248970708e20cb23d6c5ff0a6b02cc098437f8cfa14d4019896d16e215e45b7842f09660dfc774878916d11cd60c087350c491936970956306e114d6019857912d61acc33e837f0f5a179c5ce92eb13422454326853517991936019896b0c991eb6365885312c2245431d8535172d0dfe01986c121c2204440587af0af225ac2678307017e3e5439e846306fd0a5e3d6829692e7131c99a47658f5a1d9246fc4c7041612b418380f524c21cac96a80bf012a4e523cfc1810e6b05bc372c115023200b2150cf3d2736073414a82a108ce3a0cb0642b3817e0aca312c4c706e2589414e805a86ff00cc1838315068a1b0426787af21c204f41b7880b10223e1c05f82af0c4a0a3c88390eb22121dc41bf88df12fa1e7c37287410e6e179c880910528fa1cd24b8c47d12df30342fe8ca68c4b0c1c779873d0f1e0e4636081e921c10e2e312838b07210c7e250831e82af066425d815692db00cc4b5c6c10c8d09be426826e92d3036c2c785e712bf1fbcb05495789720a0cb7f432d9d82036c1964955893e1e2476080db113e2294a6188ff11ae54424a0c3772d9909be3608e7511c213148628241167613b427781c1285609bc2864219814e0be2084c377247900ce01989570212086426186c32c46090459d81c10a1a213473a88e12fc64314277846504df029c137876b05f1194606782888433255424f810900661944360884d1cea23844a092ed26aa08642f185e90fa21da4bb649578cfa2eb24aac109006619f4a948b9a87c719e472442198d6612f43a386cb021625645f49227109a4bbc1f1403380660424adb95290bce) (ReplayFast.packedGroup 6 0x3afca198f25029a03343f2877f12112af63378c66957306143a24aab84da5d4a204c5f308112aa63329762924331942f48c608d1b24847064649856e3942122c2450c921a3494d89fd8cca368a430c67d17491926122868d0c924e3c0d686c509a252f494d8861039a57ec33289898cde3812430c66518a11926346938f282e044c0a080a5035a1b1426894bd260a4a6c25a824509a6084c249864910c21ac44c480410262178cbc286cb06f6258448a8ab309b6347421089fc931319946fd95471ac521863328e008c934e3ca0b8113028206b436284d1297a0834324857d038a2aa425784e113111a3612288610d1a2a6601989d38cfa274a346c5f90d1a2a3607b92570022012c0984861848a19f4430803313a719945e148618bf2194433e866f1782200433c8bba8d1b19f45ab46498afa12bc4db40eb8b7a3abc32481670d1a03aa2bec5f901f2581c1fc457381f21e5cbbb89b2848b09142b9857d02964a6c4e9457d8ae619f45aa8ead10a115ce2be867b282e044c9c78141014a06b494d8a0f0ae621845598dab0bfa352a430c90d132e19944308dc48cf700cc33d457d8cb2021c2be867d16a9274e3328c428cf719f4331c665176515f62be973f0afa198a155ca85273a3cfc3d587b707f61fd4155457d8cde17e42be867d1761199e45089971519198e4e985f50cce198c5d946678cce19ec6de49d393a62ecc15b86638cc62eaa4e9c6670cf60adc6de42458d8a1344122929b0296505c9c794bd022606b40a089f9014a15cc4e98659153219946184a998cca07fc63d84210add274e9c781ad282e044c0a080a50ae61b1426894bd13f2040c982929b0cb2274a2b9c6c509a252f4020857314a1274e54c8493096a19940ff842108b641e426d881b122624d423e8e1b13a634f254cc665118f363c49e8e5c8cb34e3ca0b8113028202940d686c509a252f4189c5f9038a04c2122c2450cb22aac33e831310a62a62189d41702261b1426894bd0cfa231c0bf815b0d8a1344a5e938f237246dca0b84ab1d5a5c7c18992fe956b09944d94ab195524e72555c2450cb2021c4c0c67d118d196601985f90cb1230e05381308cb300cc2b2867d0cde15f45b04245848a2aac461867d074a134c332973f0cb22fb40b88980955717e4328c859056e5cfa122c0330bf2091455581c90066124c10184b50d6219f4337857d173e2f3c39d8379060210bc46c8a412f0a555ca2088ff28b600f448b87130fce1e0c09b8650955715f437d4aa98bf23cfc3db8aa1ac9a04c254ec6650cde3212507c4c90726587c22781b51a26141c5074a9b86f23e2254cc033118f19945b1465980661994646954717d915ee2fa82b68ae704c43e287b925e90916254952706121e5c52880f912c621ac26881e9048a439428643a58d5e15ca1abc1bf2735072626883a5118215ec40a81c90cb211341ab457d8d8a083496485930b22182438581e90afa216c87281850145168e07c84a90f2e231a12ac49304aa51042d192e8952317e4b82414ba482572c07780e50295061e0c3817915212a4e2fc96072c892a460c381b7014a07da546c62b2d8d2a2609b828886b3265c1ac44f98cfa2d7a1a4c205033213e4117834f069256f21fcc5f901f21e5c8c789b280a301440258126862708341fc83130915274625b89d0936f083426892f5273a505c4db938e863704bc09385f902010c5e18b831b206517261c484b92d7a1722543c5f901ee04b2542c813101a29f603583fa94f712f4aa6431d8712125c486831d11e25a7a4a6d5fb02ee253253cc5f901ee581a53acf1706dd29c639d925b2b9e516a1e7c6a5079d29ae103839903890cbe3c480db065e4baa18ec90b121a23fc4cb831c94cf17e4b7d4a65909a1ebcbcd84cf09de4f6c23d955927520dba003c0a503e6001a510d05926b21c9c3e4475f944245843af941b29ee0b0252ec1a32c023dca39bc1af2d210d763bf938884af132412b42d9850a0d7439b82d887f7170c969851707f5296e00c801503ad2966257848a936f0d9c827487994b221e44db4a598ab6159c2b4900494af404c2aa900a8153005c58e409f8152027c0164a558e4e58143cd4a53ad9e47ba528c0f11e89293e0c28010949b46e49af4a1f83b2287a523c92f0d391b8e04d85ff0dc5231e19e833f04e212041848141048208f4348811713f2231a0dcc1b9148d292e0188b471f55291e0d78040847f02940ff4187ac3a465c286414b82821a2c3448241047e11fc08b850d030e052a522c5ff025d290e0fa80af2c9528f61c495c31c8128ee08a962487330e640b59552947319cc7194a338eda163474b82fc946331f464185e518e928be1be83791a3528b62e18e97205114660e2851894534d8ca0d8126944f34941c48d2e944b02bc91c47218e4245aa511cdcd0506350a510d1c129f2458250fc66b0db1144e2598512943b02c42fa8128943717d428896208b8b14a489145198b86171428c859300590ca64508329042d285e35b86b91cd527ae21d89ea942b3b5c18489f88a13163c2844a1384b634ba507c113015e28364fc81f4940307a49da49fb860e27ec8bc450f889e2802266c307099903ae07a850d0a1e06cc075416988b605a24fdc4ad0c9203d411189fb1417059c37249ff82e608924a6c53103e905a60508169129927260818126882b))) (q (ReplayFast.packedGroup 6 0x28047f1438d892a5eb448688a10da200f425a842f20f21f9c92d8713121623d446c820306020de45388783019e0e340b28289111a0d6c0018607100e0fca253c72f096a00cc25387d7096a19bc33c8c0f19da1e8c64a8cfb06f61ac412a47d7806633d4b92842f10ad1cbe2ee80328c931ac42f3837b25d1129e25a89190cde0de467a9707181d11b6032802919be00cc37886170bba301c0ec84a10406338448d858f08fa0c7c476895b1142265c10d8895248d064625088808053064401481630e5e129c3eb85f9097a125423692ed190219e432444a7897a125425386288faf1b1c54a93850db11cbe0c8802902c617e43978c69094219bc72187d71c7d04ee30d813b10ed1f5e97688ad06b22aa2397ca952e791bee18083772b7113e60be8820832301940b1802903221b0427c9197074e1bec39784a90f2e549c07c886b14a2258c7f185f903d206ec9da93810ae51cbe0ec84bd059e1824352817d10de18bc3f2872f2aae0de433c8d7e8e5f4bb4456899728210b3e24a84bd0d661cbc11a92ed243220f4167890d0cde2284597834c8e5f125425e846c8df74e1427cc8510df618243528ead0e5e4bb427c87d7126e273c486472f915a489c4858937139e1cba37dc90307ee1bea3ebc67d17390b3e49b8974832300a40b181911d5a1a9430482cf10de1f5c42ac6791c591f5e25e810b25da1d1c45689cf12410b3e30482cf25da22b44e7867d16b506460c884a90f2e549c07c886b14a217e44b1857303d25c4c8cb93b51fc506460d4810b25da22b445892272e2622844cb88db074e4e1455e84a1248e086ca1981911c1e35dc4cb94331e4a1c4c01e84bd040a0c0406783d111161e0c1ad87d7151106a63378e3c8053058c0328028831317e407c81070ae500a60148ce5031212d42fc8ffb152a30442498a4109ba053448688a1132e5dec06681a7834e06a20c4c37b06f2325c55a8caa805321543048861031205f443793ed0fca00a425a955706f214de33c8ca283131a94304895d0e1617ccafe85110fea14dc0c44855ae4e465c4d588610bf227d448c8379074e215248cc66f195121564dd8495096a4b3c974890b121a2364450899710aa12d4a2095570e261254414866f0fce303c6548cd704062904bbd8a7106021e0c09b803d019e24624fac4a90f2e549c4d980f912c615cca2e83090616280496549bb896a1ac467d8a9b194d2146254952701f217e442849aba70a5c9a430c861180e1bc440089518cf23372430d3850cfa2dc2428c3090e7f04b4a9681308b834bb445688a10c561702384cf1124311a0e4ca899f244e219c11987090da118a63378e66848b19f45ed419f815e064cb1c416382c654a4341416382c6019465786b3048a366c25b849505da19bc9139219046a27f40348da1092a2a5c0ec915b1b325eb4217819f121a0a3445087e50c524da461a468382c635243418c350bfa19bc6cf8da113fa058c40086791b391a0e0b186832b6e366a341c24502c635240328caf0d6612dc24882ed0cde489c6d082351ce257ec0818d9f019a1a0ca7d85e306fa5c1468741078162041a201c0af2af50fd61c984ab02ea572c2988a4282c70914ab78162805318248cb817d095217e4a9389b30f2e1a9494993ed061209c41328519005209e607d89f482c7019412288510d66058c25b849505da19bc9139219046a064c08186650cf21cfc1fa817d10c209e420182eb0162022421083e91885100e33c8495048a0764bb98a9f1b520d3492c97ac81134e6c0be82eb016217fc3d18403011121860be844f05d60e9c6de4279848a1acc24a866f096e0bb49139219046a0fd413c88610bfa353c6a58931816210bc1f44861986e3084217970e87eb12540ec8c41155e373c1a683a711420fd46d7473f9a66199433785dd1b9d058e032824510a21acc33c873f02c636cc0be919710de36d42ee8c390bfa0c7c6a692270f4617fc0588861089e06f417548619b4e50c425d8233046a064c0818089811226ea428ccb3092a21444308c010cca19e465e8cb5074e20046588cb72f5a244c49a847d1971218633285dd197921463378cba869b01a44d5924684f307641a68279188615ec6de434d80d2125461e8dab154a5eb40cf890d114218a213cc60902fa21bc9f68a191b5109161228860834f144492281a720ad09be22b9584848b19ec2fc867d10a22a545aa82b712a10626035834c82c719946dc406584de4e3ca0b81130282029498290c525361b140b18245041a1b1c32c89312a5256dc4268e75273a3a54277950f0f561e9c38e89770fb207bc13c81890d5618c428a902f00ca5c32498d29b0cca37a2473c6f72cc509be561941702061b140b195b7109a39d4a9484070f3a09bc566867d177e2d5c5ca8bbd0f12036c47389311d9d2b3642684070d8a4e3cadb8a4d273a39d43d592bf2e7e2b2636284d10d4a5e0c7d64ac382c6091455fc67d17712a362fc8a8c9563007c00a809b022e0c6a3f0c7e1073d2a86bc894331845058e1228aa12fc6058a270c38322da3cfa0b1c4d1271e505c08981410d8a52f4052961b2e7a2aa42ff816286cf505c36284d11e8e0d9c2708f3e95430914bf18aa10cfa19945ed4aa18066134436294bd271e07040e2941702261b0c2fc8ab11022202c0358aa085570d5c0e282aa92131a9445089970da2) (q (ReplayFast.packedGroup 6 0x2bc41e868d0d660f442fe8825111b1b2c2f1888d155120962fe849d2b92185c0ec83a112b2256c91388a1132e086c92388311066033406a80cf0fca1dfc09a940509762a4c70643d1849e1944ae48d3308b602bc41e868d0d6605f430481fb032617f4367867907a11b3e25d85171c190f462fe849d04661a0c45692271062273c1e88829104a1a948e0876d1c550f2e4ac895b244e265c4e782330d4a0f2a346c6b30ca205f46b38c270eae12ec0fd819304661b3c33c88ad2a7a1a324e1c495096e1acc1d0865102fa185c0ec923f0fca20c449689c3132928664ac895b244e228490c84b70d660d34176488d856e199471c46238cca31a209ac235046601a409a8165111a188c56a81a315f5280625b86b30e76270e1a69426925b19440be88a1115224344d09769282210844fe491984660d369138205046a09341a6483d88b60e4c149968329da5b840168115061a345a3abc6651af11a366b896411ae518a6172836e849f093c28089191ff50b3e22d84ab07265a0c34694ed27ea00b2127c651049e0fd441e8a01096e286416786651c4a270c69642cf8d66199450c865102ea495c3ab86cb0c52179c167475792b625844cb8915125a1d5a50cc5dd0ca1280632895c92e7a246632885dd049d20f60ba95a290770df4a7d47579546364a1fac44f07e90f8e066812a849f140412783e31231172e0178c2a87c7093c50086512b9225c425b84a10d660f8c05883e908421a0ca54424f8a02093cbc5824f0a0219442fe866f19ea17e47fd867919da02c43ab424f849e1acc328883b016220f454e84350b9617fc3abc3a70d824384405875700d6218636090e110e21ebc430424f8cde17f41d08651093a1acc10281d9143212dc39d9227046608d4081813d05fe23fc127834d114222a448689a109b628de4149432943357243d78e372e325cf42fc83a70d8221c4870880b102201ac430cf2d0f961da443043d393f20f4a500c66f185d0f8e33783e293fb1f9491f49f5892a13da4ddc1a309ed26be02a955c93574f449d7874f0b15240e9e88903275d263e1c087c893171b047ca836f0eb243824b9c07d2c5d1a361088972879712ec3464037879600da4bac6c521c125c63378d768587466c7fb82c323b5194632883a11306193a42cc1d1213d1946328867d0cca1c2e01983a517da2e8421a8bf28ca325c4756870b10b217cc32889808e1725c41d0864f0c121c2c3d786c125c2202c40881e91e2e501a4b8c3a10c9e5cfc48f85f30f5e1b04970880b102201ac3d887cb0ed207a228bc7af0d4a1b04970880b102201ac3d881e90fee145c944495d8bf224224a9c6b1083615e466a4945896e12ec5e340cb861a04542c980e9019524c62fa92f288371abc20d49038eb21952463d46906e122ee0e285c290c3133c41b880b10c109d626097ce830b061413a8ff48b7f1a94bd18fe70b7e2256305806a910b26bc4c588bb1109160e28885f50b05220674e97dd0c6521be95a93fc90c33c5c7ca42d5a9ae0b54b6a91dc90af1fdc1e0811090a3263caef4821a68200c2169d65112a60b4a403d2cd15911f5e135964f16191e8618384a91a11021604284e08e5f1824b23415b82b6088a327c665005116a607c85a88c9304bc096809b0389172e3378c7887c719e46c04279a32e05d4ae580e501de09e40e6438d869a08ca168c7930fa10a1e0528a0284df087c0fe4029ab8e00a212ac4a304dd00a6044802902c60194168838d07c60a1c43986490b9621cc35984b51902095433c837b1ca21e8c6a045cb90e6172c324ce7b118d172e64095471b1d0a1e25a893d195639ec608828708fa33f21f1c67d16f621cc5f9438d8112058c168806519ca21cc71f42d1811200a40b1806519ee38e425e82cf18f6124c2e582ec859f071c699866f1cc1071e33e8bec8113071c1688163005200cc167872f071a21cc25e83a70d6619e41f180890c9238541438ab312921b2a324c49301621e8c1f4842f088a34aa044c6b318b631bc217849505da13dc9138193046a040c04443e38cf219bc41e8e1f1c9e124c498438d892a21cc019893d074e30b425e8d6b085e19e46bf80b107d10b3e0e382d102c600a439782cf071a12f424a82ed244e00cc25e86b3046a48649768103032602241f143fda51a193a1c6c033059e185c24a8163097a1acc0ec82ed244e08d490c92ed092a31dc58d8d87069a496449b42cf82c600cc16783fd0cde0e321fec7a30cde396c3d08d3a859f00cc1d3816303b20b3a1c6c6791c950b46014803305a2071c0b1838d07fa058c3248873097a1acc632831f0cf2489c71682350466040c0c980888c9321cc25346078cf23182253cc650bfa35d21fec03318c619e471580b10bfe38d497688ad11420ff475f446d810254fa1c6cd3300650b460148163038e1cbc35989a50cde319c18f922725da38f20e3c06502c600a423680330e5e0e342538495096a19e4324828708fa125425a86070fe25eb421787a3122241e44a28c93119e209412c837b038d0a1e254849512b6258414382d08c9312d460487a3181a19245fe4607874e3352253c93d006612541d38c9f2f5a244c49a8970871b00a4019806502c611b4253817d0c2e1cbc25a919703b228dc60583a719a610bc92d907928b61dfc3f280cd0c620e3465284a914a2258c19f85210616) (ReplayFast.packedGroup 6 0xebc2354a01826a254e33c8cc4817b2ffc6008c0d181212d41bc86b101790bc609a802b0bf218e40d987af06e2254c50e8a010d0e2284454890d13420bc250ec0b10a220dac3138584940304d48be86791891254e2fc88950d0e2284454890d12b626844a986cb0af625a63f885e924e633124a9c6b112a60b5c664489598061fbc332860512d103762fc81b3016214442c682bf0eda322c520814d01ba2254b1f452f994e32e42978cd4882f19e46d940ad815a3b021b5c0b10bea0daa108c211082d27fe2bd8d5a93fb02c428885f52c82161429c806e92d330448ad8c048eaf02bca0d402b826a00ac3378c671aee25a471b87571142256c23e8e3c92d304d44b449f5897a042c2f4874692d317e46f389691c5e02c409589c3819a29ca4b4c5452e31257e976847d1b6925466f1847d1bc90b2e0d986f0805700ac165917d026a24b63378d60859745f416545ed8cf217b2165c2cb03b219bc24984b70d6604d4500882511422a84486882915010b2e8be82ca911b12dc37342cb826a19bc627402b83662234165883b005619bc67a847d19f50b2e44681b3181604d4165891988fa3032446c1b31076123cbc58203005619bc6548cfb0d621b2c2f48ced111a32ec49b8379121a0ca40668a1c911b3fec2bc87ef0c0a335a41dc1b3026a20ae3378cca8eaf3b04bc08e3702c2378a015c95b005622845624717993a331c2fe8c028df302c452246cf8df25e3a357c4cb083d00ae4ad896111422454b3482d7157624dc66b8c95005632ea165c95b132e0b2a343c6f92ef5196e057812a80bb1454318950700b9189638b939c836b06d4b2f44178d4a1a742c983ce879b18349f641b3836618640db9417271e4c142808113010a01940a080a50cca196420b83cd1c4235b44b48e1a879b06cc30c81b7271e199409a85010cb201941e6836703260e2425c84290c4a12bc426939d100a0fc4a8f88f68c4b4e3ca0b81130282029426886c5297a01bc98281ad041a26dc24596e3298e3cfc3df85779fca04c220bc67918e617fc28a8584879b35546218dc512d2372a145c58f12bd06deb0e8117022601bc0db83210c120f320d9c66f0aee105c9c781ad09a21b14a5e9305282e4a6c0d9850d039a01940b997b70cca390c6c98dcf1cc2189471241b38d9a551408d86890d2606cc0d681cd051627fc01645778a024c1494d80650aee196c10186651c4a364c6e784b90602255432c8e608cb715dc94d8665190915de28080652d324a6c2bb86590cb630c4640843518f51896211856e85430a8461e462386f201222bbc6af0aed181e0be90d88b97296cbc692af020113e62cb930087a3489c46c95ab11fd0d36065864902320714aca802c849f256c4b088a1122a24dcbb0419faade194209ac3a10c9e04d4328824f02fa1404699819f17fe303435884351816145c3328c10833f1944127819f09f20d3409a85010bfa0f2c2fc86650cf21a1a1e5c66519ed067e1a6819f0ca2093c09a817d0a020f2c0d3c1a70cca33620d3c49309662acc2178e8f121a516c4cb80cd0cca33dc2fc81a68797093c304834d033e04d428083cb09662acc2178e8f121a244c4e789351dd21a24352877f0c4a438433c86cb102233a42f18860879719440be85fd0a2e334a1a6c19f0ca2093c09a817d0a02329c01784f905a50bae296882a805f1ac4249971b193e0b4cb32828d0c12244c3f293ed126a00bc65242d38cca32aa0cfc1350ca2093c28095c91a66328460385fd19be067c3328ce4833f19440be964112a104d6328824f026a0d34169819f089e13e424884b70ca234cc0be82ed244e48640c982eb2e99067e328824f1a660d341e8819f026a0b4c24884b70d660bb49138665046a317408183ca87a31944127817d0a2e1acc09a84b705a61244328824f1a660d340cf82ed244e08d408183cb182a20ec62c43cb8ca2093c0be842f051a1f943188e9d1fea04f20cfc651049e04d41698491096e067c17642d3869a04d425b8651049e34cc359817d092a0bb49138235099e1ebc081837106e6121423d830f07963094227883d053e0b4c9ae43cb8ca2093c699834d026a30b424a86b3096e0bb4913921902fa5eb40d18913186224d428b85ca833f489c0cf9218869b04d424984b70742194412786b30c2e07641e589c308425da44fa890b125a0d321e5c135092612dc359824f0c2e0e8432881d9015e0fa418fc825295104d6328824f1a66572409a84f90c46194412795c9026a0f4427c86b3079617f44468651049e1284227817d063d0f2e328824f026a572427c8756863f256c4cb89fd106104d6328824f1a665724359817d026a309c311831f0c0e5904632802f18c50c7e4ad899725d6145c631413587421944ae486b3049e076418f87570bfa22343ab849d0d66185c4ac895b244e228410d924701aa033c09a84bb0cca384218fc3a10ca25724359824f02fa185c0ec860909420c7c2fe86cf07961b2c2f18825106220cc3f2877f0c5e4fb4344837521c220444304825932a267c913886712310f2e25086170796256218fc4a10c121acc30b81d91ace12ec33c8d712c8235cc6ba831f005e0f2e4ad83cb0d1b22841a643d18ca2093c69995c90d6605f422d80af107a1a341e88c550c4612ec0fd8193046622b430389972c824bac63143d1849e1944ae48d3308b6)))) (q (q (ReplayFast.packedGroup 6 0x5b2407b81350bf229e401781030dca093c37880ad1c7a13f46db40ad8fe649cc4ca899b244e23cc11a846f14d2096c1dc40a38006298423d925702ce5b2407b8e710d5206cc05184b7015a040c37287470bc6041c098809b2aea0472056c5cd005a026c09340a38006495c0a681b3026a028c9db8c9c814706cc0018e7114c211ec246925702ce0534b6480f7026a17e401786e5276e332c0b189372ad62432017c5cd140604a2001c0a3005e06cc48d80ad0006040c09a815d05e20dd4456895b12be0646456895b046a11f425d8e0d0cca15e471c40a3834e00bc05685f903220d6409a8003005e064408a811900de028c55486c10c124384480935927d906460d3802f0366246c05682030006040c09a863904c60644b4c8d771c7a36dc25e92ed0602489c459968f08e9098e09a802f015a000c08186390e36098cb4c8831132a19949138e43046a15e425d8e0e84c700bc09a824f8cde379a0d3c02f0366246c05681351986328467082cb093217e415b8cdd0bd21b2c4ad88a1132e5e3c4198fdf019a1dfc92541918d66379c0b1819126b502b60d9802f180e1acc61380ad18c610d417840ad805e04d40d98c070d66311c127802f18ca04d40018c470366301c05684fd187102b608a8119157a01bc051d641021900be1a18003005e028c3598103096e08d4913890b115a5c8c09a80ad2d0a03766ae85e71abd02b625b849309ba263421088a1026a3b041be96850bc637dc69085e9015e28cc6f640a38d66040c25b8235115a228490d814d244e242cbbd80cd2e46028cb4281351abe17a46ad82631259028e25b84930d66040c11a92271216137433388ac805f0d0c0d9802f014602b406e81b3068600bc05180ad13fe17f465b40ad826a3274663954702c5028e0d980a3015a3294653847d12c2245416b8c9f0af20b4a056c1b3014616fcad082d7157602b479c85fd192102b666980ad19a9028e09a82bf127614ba017c343036604d401780a3193a037664d80bd896a5a1a051c0a3040606cc09a80bd0836037448689131142265c49a921b2ef61b2c0a680cd04c625a206ec93701ba456c3328cbc817b02f4337843b121a248c65d40dd85ae24dc65840bd8926080c45083af243659a465d84b506f202f4aab40a382c60de425a8493036604d466486b125d217a441d80dd198900be1a18003036604d408a811901463274653866f276e1994654814d195615e401740a38bf217b4ad085f90bda06cc16b86cf00de069c1cc80a30059069e0d386792c823342367c2d71ff615e4b4c8cd68bdb06cc09a866f19960adc4a94399835e0e621a1c00302060d0c35983cb896e0ea63bc8234868706cc09a88952f1504360588a1a817b0ea4538402b9bc621cc0b1400380560d0c05e86b3000604d431c810d12b60dd64cb83cb24e63562086c9510d96178c1ba80b124e604ac4cf80cd02190f2e45089971d8249cc6f1402b868602f4001802b0bf20f2c1acc359056e21521acc2b706b2105e20b8db309fb22ac976441793ea105a253c4bd25da0e24b5f43cb805617e43d78371143a4a9c1a18003026a0f2c33c83e38d4a19943f78e31269e1824360814d2d5a50a21e5c0030bf200ac3d78371143a0d6609a86791bc10d0e05e86b3000600ac09a8c47184e319424b8343086a318a1a1cc650d6617e41a18c3913ea4bb4630835911590d0e2fc87af06e22874127c9210ffd02f60d98003180e3284015891b19c20d0c12785f9056e02f21a1c1b319c2246c65087af06e217f466f85f9143a02f605e85e919b90ca61c484292ac1093e6508cb319be3384127847c85e3129c71a415d9942337c76088a112b611f467040bd8d96256c45086ce800702f417883430796000c8be87f080071b9c0018d8713ea4bb46be88ad016217fc45083e32ef5000e24986e7096e1acc102813506f224dc1fb84fd1482242c4868df7163605749138329243208d40678003127e17b2373d17d02c50f2e1a182f1017a0f2c35986e710e624f461646e7854218ec61043cb985630f449b890b244e4bb463b434385e202f40d9888d068606cc09a83cb096a551c64e8ca70dce11f21e5cc9b015a32e21a1c1b3017a0bc44468493040600ac09a8cb7198e32941278379126e243419480cd0366329465b8937121623641808379068604d4663841b19e61b2c2f189170cb632441418cd322b60f2a446cbff1816300412789188fe304d40b188732a8e357a343c47d194d0bc605e802b026a18e43d78371099e589417880b10bfe04acbc6810100aa3e44b10876d22b626aa178c1d90c2e0bc40d985bf0fe212dc359888d0d96178c34388a1121a5a123f8c6b3026a1fc450c86cb08fa17ac6f747f18cf237b22dfc1350e2e16fc4b78f5908f916fe33c8ce885e306cc09a88950d6645f4178452f998e11f466442f1826a308c625843518990afe64e8ec1198d02f601581350bf218e417880bd0a5e02c4288858d057e16fc3b487e50ff6182cb1f814d0af61fc421d92aa8fe304d4611816307ee3132297c0bd0a5e45f43f849ff86f249a23f8c13502c619e46f783f713fd14be33c8c3b18520fdc63740bd8bf206cc09a80bd0af6225205ec1b3026a02f41018a011486106c36589690fe226842f48915196a24dc651441b8d62106c8ad852e9487256c4b088a1122a5dec066865b1916) (q (ReplayFast.packedGroup 6 0xe7625a8337ab425a12150c43b2e39083e00184030bfe02c409880e701e203e437c8103041e31dc35895290a16318c1e58c0a841f000c20185ff016204c407880e70a1654a437c8103041e260c3d781190dca092419b82a10cca31a42bc80fb12050a8615085e70ff2303219bc4cf060e39e4796833707390a86b91978b073226aa107c003080617fc058813101e2039c285952901f21be40818a83023a0804040820f0542305c63285e713b6106c8cc8c4688370e8433288a30dc631a2150c41b0bce0a846068c1b0d6611141bd967488375c8c45f8bfc841f1db42c541458df2046400d85ff016204c407886e5060e1294260848b041e05140fb4403800619e42018c6d07eb1e5c07c857d28020fd2201c0032a5219e4630841b18de179c2cc8c0908065c8c18381030279106e94d974a882b02bc3a89417271e1b142689305022e044c0d681411ed6010413396072fb60be20e7c44f039d1026247837b2b1d0fd63cb89b30686062407c85f907ea4b4c2d1812d0262164ca9a4403987631bc604887318d90fd63cb89b3068603e4a2f43cf8376084610883ce806f09c401b43e989762972122c03304890f9e3528518865f127c19743b981d626121d7c6b922cd071e01981c6873f116c201437589721bea1b2c5f90ae50d663c9840886870fe45334321923e51e2176ce7b07e906163fb818485af03c43d042319516283a10ac6b3142d06ce37a82148353058c6d2415d8742193a014c3a1005105260a487e0826b133c1b2410789260fa206ec3df0d750176266806480070174001815d1d42041c09a81a9016206cc35985ff0df204c4081978d018201bc08081f70a2a064c318823110d21f94456870301b906ce0d480b1000601740ae8ea1036604d464e8bff0bfe098e4e1813083530174001815d1d42041c0d981a90b7e2134a878a6504c635fc4398d4e84c7000c42696f9098a543c532946d21d243f402e81b302ba3a8408385bf0d6606a409a85eb07ce1b2c86989590562489c68592ed1a0d06a633c8d7c820f000c0ae810704c606a4352805d0cca19e46bf8d830c12273c45692ed12d6353a131c05d03660574083853683530174001815d1d4219e461481078bea1be408380c104c501760ae805d00063a840d980b10bfe1be409880c1035211741318a65034d098e058851113fa1614abe858c80bb0174359800305da0c8422e80af04c6178cb0382d72e090c8602e82ed093a000c359815d026a19e41a183e7064222b44ad86cb0bc6497c3f7899b133e4d3c4798867029a5e3c066812d020608c411a819308de12ec0fc842108a60ed412d8d2886870bb402e85fd0cf2000c09a8ded14ce0c844568def25da29940b14321893a22844cb978f2c6a20ca176c0032baa0bb2178c5f91522581c074820708290bb6001815d1d4204d433c8c191892096c21f87ef24e6266c47983e7014643042298c5685af0334081978f113e489c118819303f9098e35986cb12b62284bc0978f029a03340fa890f024d0176001815d1d4206cc17680b10bfe1be409881a908ba01743328a65192e0dac0d3405d826a057417680b100061be42ff81310352117402e8453005e3a840d9826305ad0bb600181b3098a2134b7c950f14ca51b433c8cd1191e538465a405d84ee4d8ca7e805c85af300c2bd871685773a5c75c95bf26c6171a0aec15d0cde04d400187fd026a0aec6b042d3836206f41cf42cb94b607d20aec0032b6e000c0d981350cde057405885ff0df204c408180cd0352114c22e802f26c60b2c1318a7318390b2e6278ccb1bba1acc25d8f9f1d7d05763378003026a1ff40ae82bb8fde21348a6426f815e581cb82826f03fd098e12d8fbd217a0aec85f41a9816209bc86c41a7816217fc4f386f882bb19e46f84129816217fc37c8131018203bc07d81f704c21b8c29c85250ed2162a017c07f1355002e21093c0800704a4005802f0006199433c8d79012e35c2094c00b12e200be005802f000604d40ae8177278e03bc0d381291551057600581b30de2057435984350351069e04b870c82bb002c01789a4825317fc0588177278e43640fb853108c21db42c5858d1d2e189c7b440a3892e096c051400b8252002c001917d026a125425b866f05da3584913921903260b2c3328d628253002c01781b3026a329464e9273133e24d4343409782ee3b5416593c70a2a039407d400b834e000c00586b3096e4bac094863b132a178c9138235020604bc096809b04c1002e00181a702ba18dc01781b303b204d413192eb133e268449a891508fa2aec16b82d305961ff464980af19f61fb4336909b1f9a025c44d800a85a706f466a42cb82ee182411393c703f207dc23c80e50136001a15fc3b508de07aa131d2eb133e24d429741a782ba00bc00181a7000604d40d9802f02ba098c8be82b78cde37e2131d717034f05dc76a93c700aa039438680fb064105760178003036605740bb81a70cca4f1c06681292ebe4bac4ce89331d9e33f2094c4b70251069e01781b3026a199432b415d826a0574332917d131105760d98ffa82534bac3c489951dd2489c2108708815b19bc33c8e5481471094b4f402f800606cc09a925702ce028c48d802f194235646ba9273132a267c913893525da1b2c6a685e3069900be0018e71014606cc48d8a6108f6123492b8167029a) (ReplayFast.packedGroup 6 0x2244ba880500ba01dc3f7927308765a1c934899b133e11bc479886310ce0ed44168aad1d7d0226019800300ba008c03b866522fa1fbc21d820f051a15e45b74077ad322f64332867917b620045e94023800600cc0118b5b073a2d52011c0770066126c00186650112080c0019273132a268448a802304a62e62011cab3004649a2044d69900660224b4384b50cc60eac5d8408997b20eac5ed4077800600cc0a8808900ee02f40a240898066000c0a8820309360e8405b8463051e071c0448945048e20cc92d899504a72ea41f18bc6848f080c87580230c560c64453415182a22d6a05bc0330006071c04484cb074212bc33285f9138604b40988a2d016e1e347a392d5083601ac3d588c0838f000c5b4800322fa2e620cfc81b0001028692f9513132900ceadb819f109a131436381c7048e0174332899109de13b4a15803301421b62123d7930005071e42681c710e254a400189d3109a1ebca9480032be21ab43498a5f100a21c402e86650bf21f343bf87930f1a1b7c129824716c613d462e42478cfa017433c973f27162f940668930838f071c3328029109a11f433e8bc2838f199401481c7048e094e1078c10848f213402e825300524bc401986e9068619f4123420facb22dea0e3c84d00ba094c01484c50d6612344c092f10d8200cc0e388450686201427a820e891b01742fc86650052213420d847da5e200cc212c46509dd106e337867d17ee2fcc33192ed082f242445643e38602544a1d2c6a72de10cd64ab84250ae90c7e9b194fd04490b4626194d88067543cae6803311c217e43b582d085d71c7434e42b781f6576401642a1a7c207d2131d50f14c9094e25285f9032203e43cb89b314fe4e243e8825309d1093e13b80a91451091e5b48b6f16ce2dac123802f16d2096c5b341c796ae071c5a7424786ee0a0c8a842458a7a53cc040823c847f01ac3e6420f986e30945608c14838f08145aa8b5f16a6129c5ac415d82162efa0a8d17d169d041e07b85f9150e01d409840a1909a13bc2fc8065271e264497a939d100e1eac96b408996d602845b8405d8052199402e867d2a521c2a02ec02900ba1994122405d805201743288a9880bb45f4014867d02a2140402e84f100ba00a433e802f0ca200cca94884d13224e3c97a939d237229343d592bf210225dc13f405d8052057402e802900660224083405d80ba00a40aec67d02a300cc3328b7a80bb00a4328867d00ba05445ab8bbd0ea227720a8c11b0cfa00a43a887af0bf64154123807703260a0441a8b9716b217f45e5405d805219f402e802e828b24ac5d6407797aa2e642fe8b5a80bb00a4a0b81030cf601dc332805c80ef00cc33e83a509361b2c03b895912b64a144508997248e054419a89c1048a2f5ca1987e905d62f52083c02900665cfa050c4b50c450226353938f01be505c36284d11eb6045c7d684e3018a26a203bc0331301019608b85d300ee04ba02ec0330cfa2fcc2f381c6805f05740328b6c8053000c0148089028a01740148003011202c43d785ff005e092202ec05d000600a40e780890bfe15e4015973c80bb02840018029096e1acc27283048057131c18380b1073200ac02e40a1800602240148145000600a426681070142260c66140a1820e000c01484cd041e028441584a9039e08fcb518ab2847f19bc66b40a1820e000c01484cd060e0224058820f099e08fc12782d702fa492437280a12bde07da127ccc10af62acc973852e847f000c266915b039e199466641078052000c33783a1099a0c1c04480b10f5e17fc09e8249020e00be183813d0f5e133c017876d1e5a1ed42c5878f072221ba083c5ff0af200ac3328d0080bb04ac1b6829d008100ae08c8115016201bc1cc86e50a2a5884318858d037a589c82c870e8053000ca94805d047e000c04486650052041c6f2802b0b52093a083c0290006022411f816300ba12f410780b1020e1084217844504c61db417082a1063e1ff44c482b703221e4440f88231052483a18fc5a91bf6456c6ec42a18052058c4398e011bb619bc8ad8dfe84c70fe469188731a4101760019529047e000c02e826302ba330a131c089047e000c02e82630cca00a44154263841e124c001805d0b5219940148ccd0a5e456c4b09177198108fe04485ff0162098c107419191d60fe2056c1410401022633c8003011213342678307041e0764a948983027a040c38380ad0d6606446f08493096e5c74337831e83231acc24c866f047e38b4717925f07c6265c0c8423f8d6612dc15040ad99ba331419b8665096633bc2bc8cd08113000ca9480ad0d66083c33c81d9047e105c0b184bd083618dc0448dd71bc211d6250898d09ee5c943ba84358d1a243220bc679015a000ca94917d082e38b211fc23f08360e9c8ad866f1be1106e33280291be508fe337917d1c5e19948ad8e30815b000ca9480030cf202b402e815d198902b633c80030742106ca0b938f25364c1420a8117022605042308665015a01bc11f441b99ba0e7465a440385c2292a1e5c6c1270109463b1825084fb049c19e80af014a09f2107c003041e3bbc07a81310bc60f2c35986cb12b6265c4fd812702061d1c25e927302c50f2e1e58003041e3bbc07a81310bfe03ac33c95888797000c10780f51dde04c42ff81270206178c4fd8e7b01d65c8c33c8cb5198a))) (q (ReplayFast.packedGroup 6 0x3c5c1b941b584ca12a492a8a150e89069e23b943c834b12a422d969507862c3c3b38397017d05267f48323064a40b2099c6a31df10016001802b18d602dc0998d7b1b76339c1018e471bd60014709928f03490016001802b1c82132c6dd8c6b016e04cc6bd8301095e339c25e8deb0932080c72381490dea1eac409884924be255434a89951c76489c47f85f914f60e1c32f8193083e10642458e4505360aec0618f47038e00140984149800600ac63580b7026612bc0d38e3b000637ac09984990406391c0a480030bf239042658deb0fde36ec6bd830119ce12f41cc864927fa06e40b18d31038e093c0da837711a23c8c86385cf070e4f9c8b441b98bf20e6432484cb015e11541789607090a0e6c5359407168e079a0dac0031af636ec69881c7049e4fa20d3c003005631ac05b81330b32069c06e4133800636ec6738deb1c8e04cc709928f147904ce0018e471c8237ac3f786b70406497c4ca922714f615f471d858f026623b437b86eb0f56204c32186450ff62844313920a8267000c72381330293197c7224133800637ac3f785990732037405885ff0df20c440dc93fd002a01fc9e58d310b1216144b389c681bb000c72386691c6502de001802b1c8e140400193051c2637ac6dd80b7251e1fbc404938f282e431420a8113015a34c423080a522620a0c1609059234902de00193051c2637ac6358499040635ec18080a08157068c91388f5016d02268c893d1237900ae001802b011202ac7048c890876497c4d08915131a248c68285011ba502ae044802b062a02ac06e81331e921744b4341338bfa4f746fd40dd98a2304425b804906f23d24621408980560c549a984af011208343628501260a13449c7941706ce26dc32c8ab1035a021408980ad091602940da81492dbe531c37786fd1e7e165c27c87bf0f761a7403781310b1616ec318408981ba0224099831780063e3cb43413380063e3c21d96d90922304c62f87ef24760e2489296c511ed022606e8133062e000c21d84910fde497c4cd89a111e624544c6808900ee326218bc0030876304c3f784b700ee307c1be9124834b20240d185c88267000c8c281a5000610ec0998c44834b000c8c2968681bb000c0ec8ccf18a612dc35b89ed1bbe380c1fb81a900ee0372055c4af109626da01fc08122d900ae01f802b000610ec9a98c891b2e497c4d08915131a341426684151ba610246a3402b807e00ac92f89a1122a197c9a981a5000602ac6ca84cd082a37442048d448157000c3f7831709a24e3ca0b86c5260a52f40c98113024601bc198841501550cc623081fe862f000c3f784d1271e505c3629305297a064c0d68113005a029418880ab9ade202405541a5800610ec92f89a1122a26344cd865f10c623cc4ca8203195a340c0d28003062e17fc3348cf0834b000c47a87ef0876123c7c78cdb009220241c495ad105a250c47f83ef0e2219a416481a5068e120a18bc4cb07320c5c3d783072ab228ec01680a506210c5e0018cbf081206e464c402b80064d4c6198003005613349828415188a3de448e8c1e8057000c2478c13062e00ac64380bd0312320c2c78c7c862f000c2ff83168057000c25b92730092265447a923b18be000c198802b188a06e41bd8c1e8663000c18bc66918e903760b18474807f000c06e8e090d7a180442588030bee00fc3fe8e050cea27146fd86ff1be50376001831726a635941988ccf099a4c14a0b84150352377c0818d2508c20dec06e433180061adc25b849303b215f46fe83a9104a0cdc1ce943302c6207419880011c0617fca9190991be90ea60018493017a163c701439d80061adc25b849303b22094a19833702c620744138331000217fc3e395231c0617146fa4337896e124c4c684f7086a242a198d6072e0a03340818ebf274a3caa18bc00318a61af4300884b0daa17dc01f89c50ffa313c62583b1189106e6b0381b914490c460208130859f20dc18881e8858b000cb67861e841f230440a87ab041d03b60bb93692bf63b544d796c903ee45cc07680fa81fb1a9c0bb86092bf6225c38686e103f206ec07e42bf80064d9c69c428f800628e4722428d8d82133c870836f061e07a2129c5b5297d091e00187fd14a5083e29f8654838f000c6bd96dd1bd5058e00189eb1bd610fc698415d800638cc21d8df482a30b3c28741458966449205ec6b7040a0cc205bcf732d120fb2055c003093635bc4a1954f11ed022621d825b057d01de3d784cf0526115416296a106de204c18680ab1e2d01760018e1322aa339a019c003142635ba017c0031c8100a623b82408007000c0148650800719f4014805d0cca00bc2fc800317861b042bc90e11022202c035867910c22eea017c00302c600cc014867d005d00ce019867d0d6612d4014800302ba0ea2019c029000600cc55f40038cfa000a011c5f907cd000e0018023243a0172011c0290046000c02e849b0fde49cc19b843b133611bc47983b504b226ca011c05d006601dc5ad400380ba008c001840f276d000e939899b11e626844ca87ef0cca008c02e80f70936000c1d0803317322f6c0448a3f0af22dc4231828f178e251410283892d3e0c5c483408980ba00cc0448a8d16e102264df8ba88047000c019802301122d6c332815116c61fbc21d8975102a0a345ac408980460d1400180330936) (q (ReplayFast.packedGroup 6 0x3dc094411b829a5e0a08bc5ff01661eb43b6812f0f9e1f4408d81170b72224a1d6d277075902ae102838911a2028c17f80ab11dd0cae267809514e9097624f825d0f0e0caa0d5c1ab0c3d1d4e3a9853e800f026c0034449814e4242220c0cb1da60714461802c887f4ad495b406780ce110421f853880cf14bc22485d280c70b54a7c806729ce0ac4031427784ee4d8c02681309237239c9bc4919a26a44a4383913a917b596437f47458a2a120c2fe847c8be317a425285fd0bcd0f5e9cd88bc86d30e4c263874507ae5694b8883690fea04422d0c5a1272e414c2f849178e9a5842489c2f905fa101453648e38ece238a0d5c5c70cf606ac359490f8fde0c8a0acc1590ba1019e033919c8d2f171c27486b30d2e19ea45fc2830351218e43185bc917703ac2fad29b000914d62fa8534914f5a1c2e944378ba610dc29c4567914e15a42b3854f201922de1d483b10dd21b3c24a86b90a25229e52b856d0aae480a022c467008a11a231fc9d926c22ee231ec4cb1379188631e863f216d009645380250c42277a455c4a904e22ae2453c025114e157c2a3900c914f40142a991f4914719ec32f865691371c3c1d484bd0c45225e08592ad14f52256085802e911b1224523487d8c9e17ac17880710661002600495c08c3b0d2430e48738fde4572099c4ab29ea04cca0b821f271d0e3635b838c90df1c241f69423035121b6089941690d3048ca0b486380ae004242ecfef0ac6155c8e64855ad86155c2b691d28fe31ce4486421d843a1afc351826102e6143499f4425af9e10923e9d7470fa51c6e09090388e2312dc93c46a1836205acaeb44eda6a613b230ec19910d90d5e32f8686855b0d1c31c810b035108fe20d839d084e0d1a0dac5f9047d06960da8265034a18740738ed713e5054646f8150826b11140438a8b098e108409a85790f5e01dc01585371476120c287839313061adca76851513f21cec91382350466040c0c9813d291211ec24495a51f2504d604388df02a201dc3f8408785ee068430f843b0ba6021c17b861f0876174c0d087110e3610842dd86a10df60d5c37f84b70e76489c42a86e7073a1ae409a82ac90ab1c4417b861f0842068421d85d30b761a8437d871b06ae1bfc1fb839c86af068435086fb072651342fc88550bf61b9c1bc8f8928821a1c3bf835707cd215625a85fb0dcd1a8607c887c888f217410442f7888e076438d84410b8e0e4c21082f72672103217bc1d90e221c6c26584470882171c1c984210d420ea43d782f68d43111c31181d90e36132c22085c70e22108425e86a125e2230440a802f0f3a1edca4492d10d72042c0c98281046e22c446d836105fe0c0439e857a8d43111c206c66b0cad0ab615692f109960e4c3d786a12b6235a4570847b00750ab62fd82ac85ef1a842bc95b115c211ec244803a855b4e7497a89cb0d8a0e4ca26876b04da0ab417b403b87261ebc14986a1128e15e4206837100765692425c76d05f520ee03588ba904b1c8c39487d0801f12a42458fa5001e03c441248358e1e1d1c26d482d88661aca415d72926f120a61d482830d65209e29b84830a1e13f44f684f4904b11e4a50400783e2001a411c003103f1254ab4481d888a145240dc09b015e0aa2403c53b134622da401c3a925da00ba400c6fb06fa14e23ffc0f90f2e580a2bfc57f009e148a3fdc8410a75000e00191848ff3000cb4d47f1800627aa3f4c00314611f860018a268f6b000c51147b3800628ba3d0c0032105068600181a08f23000c4f8419d800606723bcc0032cb51dd600196ce8ea3000cb6c474780064a3a38dc00325511c5e00194128e23000c8c3470f80063e3a385c00325491c260018f788e0f000c69a4705800638a2381c00315c51bfe0018b7c8dfb000c54746fb80062e8a378c0031aad1ba60018cbe8dcf000c5da46e38006397a370c003164d17c600185f08bdf000c2f746d5800639b2367c0031b611b2e0018c5e8d8f000c6ef46bd8006387235dc0031c2d1ace0018e128d63000c72b46958006398a346c0031a051a1e0018bf88cfb000c713467b8006391233cc0031ba119d60018d968cdf000c735466d80063962333c0031a0919960018c888cc7000c73246578006391a328c0031491193e0018cf08c93000c6094645800633e231dc00319b518e60018cce8c47000c673461f80062f722fbc003160117b60018e3a8bd7000c71945e9800635922f3c0031bf9174e0018bc48ba3000c70345cd800638222e3c0031bd517160018bfa8b7f000c5e845bb80062d922dac00317cd16a60018d6e8b47000c6564589800636422bec0031b1915ee0018d7a8aeb000c6ca45738006298a29cc003172114de0018d468a5f000c69245198006346a28ac0031a19143e0018c9889fb000c69744f5800634c2276c003186513a60018c6a89cb000c63a44a7800631f2252c00318a5125e0018c86891b000c6a244838006307a23ec0031a7d11d60018d38886b000c641441f800639a220dc0031c45103e0018d4287df000c6e343ed800631121e1c0031ba50ec60018dcc8753000c6dd439d80062fd21cbc00319fd0d1e0018e028663000c729432580063932191c0031be90bc60018dbe85af000c6c2424b824a07da036c06d04950aee3fe870485371e54b5b4017802e005416b811c83cf20443d941b9812a) (ReplayFast.packedGroup 6 0x123c30e41118cfe028e051815d26a617aa051c84f109a028c2da82cd115a0894251844b052204440e7864e844b028c2da830d044a596419142cd814616d4186822511420b347658322859b265c45080a30b6a0c3411286d11cfe3c940a686b1014616d4186884d09460a4432782250b3625acae682f10f3a238419885c104e60b5a0e7c36925dd028e427884d0146193cb7c81110976543c23a8433061a0894166849d0406449c191890f04b60e244688263039d028e1868225059a12744268203098613ac191950f2df20a444878475022211ec051837f11de0f8c178430dab260574adb85ea859b54a416b424d89ba242c101824d24d22434450922727860e34388415da6a6057214ec44d09e5073e18082f082bb0574088842f0966073c16b82cd092a5eb4b92890d0d6222844cb92eb064a17e4738822520f2496c75f86d10fca1dfc066814d284905760e782d709a60b340ec849502ba193c25b830d05e204d4b9284db0d6224344cb92eb064a39c419882250d720a72186c15d039e0b5c269834506f221f20aec2cd151608c4198815d05e1073e166830d05e213344fd864f044a12dcb4383230952073c0b4870b13ad0c361668331092a12d40ae8e7b09520c341128111085e516cb928ed124b60334358864f0efe1b1419f93b314a21bca0aec4b509a60b3424a832302ba5a1cb928ed1044a1ac430c864e861b0b34198844f1cf612a41188393044a3a1c32788ad25d90b362da84950772193c16683b90c9e12dc186849509a615e404382f11da20cc21dcc30d0bf60bc425a84d3010e16d424a84db2e4a243435880df044a508c191817112ba0b5c2b78324861b16d42698111096610b418682251252508c758925b121a0c8ca2d86b10efe03344ae83250bfa0b5c4938738861b16d4088842d092a0c34327851306d31ae4198430d8d8a2a34366832505e215bc16b82f581ea0ee438c886306790b3693f866c857f142444f429dad0e0cda145c4311ba9092e1258443087a171a125c4f5087214ba0acc1590b76174c0b0868682b31fe40ac84a4844b4d4c27241ff96820dc20a8c58f075d04469a986ba812b163cab98eb280a717fc25f84c70bf2178c04a829f05260a7417a80530f8a1efc3e38a3b02a20a2c10581ff06e628a4242847b044e1ff4110802d0a3e059c3098733022107fe2f185f9097e0bd40a8828b00a61efc3e387c5012a0a4c14f85ff02420d8c18695fb25c21ff434886890d262adc112831f0efa4b942ca4151898e014c3df8a3b05ea025414e829313f20e4c227815103fd014e17a8095053a0a4c26387af1476092c4fc8393089e014c0a8c1232566592a029c7af0496054422784c71476025414e89f905ea0a4c14f85ff13620da41c984c7147617fc1b9847b2b4a1dbc2ff81270636014c02a82cd057d092e2f185f9097e0bd41458095053a131c51d836906e611ec110802d02ce06bc125822286d3210c186c4050826181217ac5ff097e27ec0e7802b01b9025625f84c7012a0c1c937894b13f6073c1b687bf0f7a00ac09182d509e9025617a887301290bd6057883d08aa58ec17a876b04fe015c0ff4095898e5a3425f85ff0bf2178c23d8095089e0a2cb7982270eea1ff418689c708ea14dc32e848c861b04940f98222851700ac01785ed0af6171c15d828a812b0c3423d8485097e53b44fb942d050e00b4110809502c61c8401582c1038e53e44b24095890a53b4187830d08f6131c4fc96512b4a0da4b8887f5012a17ca439c5ff0f7e1f1c03b837102462b2c390c4750cd214da302c12303f917ce3ac874b24de167e3cd87c8852f0a5c0dc434386320ea421d834310e61ba21a1c34306320ea436784718fde18121a1d62312760c641d4843b0fde0e84a0889a1122a17cc1a1929b0c32167c1e1434387420c641d4843b0fde50444d089150be6265447a8343015e1ba423883c324761b3c22a894d0b3f197c33c447186320ea400180490dd208143f79411133623cc4ca83430876126c23886f11dca23fc1c383890b3e1b3a238c3a106320ea421d87ef2822268448a85f3132a4a141a180af095a03d490e83b10446049c09883ef0d72053408185e30b1e55942f084710d9d17ce1d483ed0056263494d86e886870d0c378831907520e8445d917d0dd10d0e28c8319075210ec3f783a1062a1ecc12d8343260a1184af0434386320ea400180488633250c37395b707da080ca9486f1127e1b3c1c483a10be61fbc24d884d2a1e1464051825b11de21ec47a877f0f120fbc32c85f906861ba43e687d1097648ec46883c306321c844704943927e1b3c3f795b7075a0fb249fc84d07c25be449dc3c30cd61b9a45ec639117a192249ac4a50d9645543244931938e184627e8519081e1f8428795c30a6d001e1438611000d1fdeaa581a684e71e5413987f72a39215e3fa8856925b103c1a3825b0b11003e00d800e901f4bb421a477b8d7210d21bfc4c106fd0aee3c885ec837b06f4407839b27020aea31ac4e90bda17f42bd4565894218d426c40c390a612ac2b2938f09a2248428091b91eb646840ad80c30ef625fa495c495093e15ea490d38f00fa505a24cc4990b8e124c2524499891e1264274403380661b1a2f9c6cf085206a205ac5f3016a548207ec0fd01d9247e28090c4923b116c7bb8ef500fe5dba449c0970f5a))))) (q (q (q (ReplayFast.packedGroup 6 0x235c48a81eb07520aecafc45058af616a433a85a303be13b21f5c4cb07260faa21ec70b087a13d2260c59b0c821712240c4a1093e13b2229c67b0d1a274436a444b9f4e54349b3407b8af61acc31183a902fa00bc085837511ba22cc7b98a7b0cae064c36091970c12084403d81f6887b1c2c4164401827e20821e6c0db0f1216aa175d38f25ea4e74a0b857f05d50b762b88846851f0a3c891854922290a3e2aa85612221097612e854f0a9247f212ed1f70ab64812107d353013107ceb9d917508c104ee24084770fed02660588007800e07c4107809881c707349e34099800e114c22781f3013219041cc8657050e00ac07293c6800f02c401180070133192c32086d4800f001c22c95290ac607cc04c86310276038c74c93ad27da1d243488e74827707cc318809b014a02c415295d128d213043758a3b0a420f3414340e3a8364c3204cc563000e54a422c941b11ce51a4058891b2619008e00384592a52506c04d80b10ac607c40f989030132038c01188e702764adca85413b91ce10047bf865481c71ff43ba80e313de40da04cd41b123609743ba83490276026212ec6310c124fb474c413b8ffa1dd42ad854902761f1c95d920c82774f149024099a2fe473c15891aa8047182431786891171001e230800701360294058856303e207cc254825d004610f49cd974310564c32011c1f10ac602c404d80071dde097425480230bde006c1de813b2736465ca558999271e026416e828f06f60a0c8ca854923250b76367867d05b70dec023428f87da1ba44f683c284bb260c152413b8162158c31080a50136001c254828702763f8c020833f03e2008c2f78eef0ac60974096810302261dfc210828f0c9210d424e86b92ce90a3e210925a84bb1f0c3e2913e82773f8c020833f0dca264c22540238136001c00d80a50162158c0f884610952008c1de809904b202c4310802f03e2108404583a910520b6c4669227271e4bb43114023895210f49cd828e800f008c280856303e21084230813b0bde001c2d1849106fa011c26c868d121a4e6c4cb828725d6032c32240078162158c01184610276001c04d80a503e210843a986410c9609748cb89030caa214441f837084bb0e840ec8215066e1b546998664800f07c4280809b014a1084081811f022a1b94ae591b7000e4e6c12e82858cce197c346425d842a59d41be85a909da27b433a413b88c2008c04d80a50162158c0f8862102763d2c08a86e5236e001c9cd88a2827750645a0890327a2141432b40238162158c0f884210116008c359857b075220a41bb862105ba233446c8375271e159a011c1f10ac602c404d84610842022c2f7858b0046097409d40238de2011c33c881f27361dfc3c4802307dd09762c582830bde125426c8911119e188416e413b87421c0c2d486cf092a011c180862109b215bc33e890b121a244435e8d33273623544cb88cf0d96071412e94331e4a0b7c16e82030fce0c9c3c1828511fe04ec80f464f8eea43e22f7d38f0e1d158e0f8856308c2026c2f792412b960734345973a8bdf07c42b18461084213d427e84b3271e143c1d081d909065c9419b86b9081d158e058856309063a84325848c8ac7116429787ef016254a428a87e109fa07c421097912ada265424688f5271e143c91d85370d8254fc3049509110d15162a285ee8a67151429940a38ac6028a2b0c561014517962f280a28c9719cc051455f8abe028a2aec55d014515a62b480a28c8319a405145598ab2028a2abc557014515562aa80a28aa7154c05145518aa2028a2a7c54f014515362a680a28a97152c05145498a92028a2a3c547014514ae29580a28adb15b4051456b8ad6028a310c761014518160f386048a0b1884282436da56a0db231fc6b9112d189e300857a834b11540d2428d8f5e0a322d0c55d0b411876a5f87d282b712ac0ad46158166212a10ec167043900ae269802a8c2703c44614263909a098a01bc26b006d088600a82208aff192c30a43498e4615fa0f3c6c103cd04a625c8348812f025c09446058af221822fdc2af0ebd17ce24d887a885b10e42168d1c8bd7276431f8b848b83028c42e92df10a9156e2ad80a28b6b18e437f94230c91165631185c7005e1acc30f84e90d72055a2c6c3430351162e3d986f106f614522c3c8b70dcd159e44a86228a534e0430488828a13182442d938103620842282d0b30c82481a279c69b1e1d13ae301809489cb1dd488542bf89d217b401786570cf60afc75f44cd8c463afc263d3a5100512761f6837b09d1123e7c0846288eb087c0ea4433814e027401640578dca0dc2028c05708660142225c0410dca04b221ec04111c907860f081dd03ca3eea013c0270042047221bc481125e494a219c0f1258a02a20f0d06b03c23eda218c8790b1a028a1f1c999100d0ee64b68fa4871b1834319437f892a13b42d184b703b245f41c6881d06fd0e3625b838d0b5201dc37885891da24bb44568997146d0e368be84b703b210bc1bfd72525620cda1b6c62727fa0db21b4c8ad10050cc629480a2864b131cb4043238a2a2c4423e430d8afe149407b813085e31194033c18b0ffa1dd4033815921110b5e31a842d0d9616a42fe86bc811b023405142cd849610dc30f42918b16159c05140258b0e00940514225910a028a0e7c505014505761c484b70872) (q (ReplayFast.packedGroup 6 0x5e40fe85f9042202bc22d96072e0a129407980c101f60cd60fb814d2b1508460bc81fd0bf2020c27484b307be120c107846106fa011c0978131232e125cba881c483fb020c274842f04ee192425984a70f12194c40f84a506fa116c2414179810613a421782770c9212cc10884a70f1215bc329881f07da12941be8483015e568c3d784cf03fa05e451d80fa8423020c274842f096617e4137848306fa011c0a28497094a05f430486c1232e1c041084277810613a4217808309d214041f683790966124418a82770ade136425284a7121a17e44cb958d092e0cd41e28ab127660714a0b95950a190f1633283418cd616ea19ac6c5041a4b249c789210b260704397802c84ef020c27481458fde0512041c0832b8e1292041c2770742020c1f685010831042610289e0810709dc3658083094a0e24a9484ed097204243a886492d7a22b440741098106129413b86cb085254a427684c30d8a4e3c426884503263c7440285c88107131425184e701060d14a9484ed04ee1b2c22c84570b76120c1a0837721263df491e4083868a54a427682770d96130c91184830106042215fc4bd07a109de25f83ed2a5213b491082bf094e17e413b8451278109de2528315090609dc4a042bf87da166442684350b1e0afcbf192f5273a505c9c7899109de12943ce88050206064c3658421066a12e41c485c909060fc4342811711f61fa4abc42bf87da0c042cc831509020f1421a884d098a489c3a8864914f612f447f97cf094a0e2436592f12df219940cd81a0837313a4017858f0799017626787af25ea21c451d85ed09d200bc2c78623040a195caf886890d22297c02e857b05761e247609505057e530c44f88a50bc617943f2922712661f343e787690eca3c342d68e8b0d66140c0dc832b0fde18cc08c841307ae171a02ec8710cae297c3d792f5099e49bc4c1805d080a171c51084b10fde058c88543418d960664324418b873a10d4b2c834682b31ff40ac818b0eea4222042c0850682138229ad1d123aa15347fc43aba242444c2a5912e85a3068428086e705a20d9430f849f02350d9634387ed0342134c25a8087224a0b6c1bc85390df603e429a836485a34e3c0d085f905a2141c0df83e7038a2a1431242d183422a342dd84a105a2187c1d580850326171428086e70b7e505c08182c70a7219043b6858287570b4430f85010dce06842fc86c509a2083496483ab0b2616fc361938f282e03cc0c9810302620b1c053853885a306842fc86c502360b444268e7500ca07049ce87ab07ce202c035449f8d8a213473a832106b2238213ac73f1e4a1dfca0a411b909a19a42df839d0b8a202408d86e70a021bfc0e8819d21761ebc13a86728237127c08d85d2893f26b433495290df607440ce90a906ee095429c411baa521bec18086690b7e127c1ce85c503420e841c487ef0852570c37f820d09e21b149ce92f50b7625dc9ac87ab0406197c40b95130d0e1f7447786a50d3a046c1db46738342174c51087ef065242e42ea85f9216919a691095290b8a213432f868709de19a42e986fb03420abc12d96d1217e0ddc25f86e68cdb23f491d466988a214e2193c491096e5d54a20890d0efe228475f80cd064e170c57c90be8cc33ab423141078196495c083805a8cbb505439f462f805e49a421a460b84964a5a05dc0bb0bd901862f480610de1167e4bb96430b3d17ae9ce87bf1e7d0c9622882930649159642689e48a8b171c11fc7ef075904a620d8347047e0e2424d81288a67547c49c41558e82173c0aa44278aa63f0a145c5eb0516349c2138d1e85174d8414545279f8a152480844e5a58a11dc94a44719f8e15247e24419926a25ac33243bb8d22182c40b90e086cf1dd483c435fa01e151c80a405d80ba171a1add11b2252152c89d43198ffa1392144c45b041d086e18c81a88413015401241558a664c842a240d588b602bcb0397051da620f42e580c11419033e05d82030e761254269850107de0c041bc893711fe3e24a209557121a1a543c387830fce228475f86d101aa033c0a6813702aa198c33581a1046258d4ad1843d01760fbc1bc820d062a13441b38f4121d5055628083ef06f2182426883ab11121af414490d48177106405d86bd02aa12a421784b3092a134c26d97251216243434a88d91142265c27d84a704365b1c39c926b2d5203343bf83ef04ca09c41de833f034e11f423382ff06120dec141852706b61b8c085864482ab11c42f340e1895a03d450440bb883218841dd84a701765a1c2f340bb88320eec253862f08320eec253898307de197425483a1040618841ef84950dc211140239313224a207c34a890b121a24443f287eb0fce1dfc46c88a1119e54c40d0856528b61b4412c80cd02aa053c19f82ff11fe0b64104887710fe186c070877101760d7a32ec37b0c5f0a7423e43bb8c420eec3178dc912f20fbc1bd847c8c5f18bc322917d0bcd18be07597092c46068434a86610cc5188625b84b50c8a14041f743bb895a03d424a84d309ba3e24486869511e21a9c1d28f3d05c6021c2f3814d1d4e1fbcb5583ba88334d4c2be42e789961abc20c82e708d117be17382e9052115c697685888acf4d4c34645638c8a168c2b786e88ac3200c31145558cf61a34768841e849b15ec33a85a309da125412641eb92564bac3c4899d1342) (ReplayFast.packedGroup 6 0x113c2bd92eb132a181c942803b8bca0cc42ef40018002140401d8087117a15e424c801701e211a403380c9131a24340b4895d034105a64c6890d114213fc76585cc8193032430f40f1800200ec04385010f5e22f42bc80172c2608540818047081a187a023d215131900ee04380010a0215e44c18017008e00ec07881690c3e068437f86fb0bf20c9a078c0f11002187a01dc7af089a1a7c1498f052b5e1f5c01d41698f5e140400b90f702d2188c32b86350cbe17e433d802f21e224242ea88ad1d9905a604384a10dae11ac229890d0cd619d42fe895d0cc503c620680f10a1e4f0c29b40f186fa033e2d193c30ce9011e3d789830366297c88790fd101a101422681b5065643a43a282b1057a5b948694001810e000400b8047019e03c437f917d0ba503c602380170002033c0018499284616342da8ed1068d033e30f86230b8e131c76540c9acb2171a023c2d10002588c023866b0b99011eb2c80168003000402380c905a20724067866b0ce9033e00b82d10a0e033ca9785fd0cf203c41f740cf802e12d4aa380cf002e0b44491890d039217e44848a1e81e317e415540c9802e1284023800309b624344508ebf002e000425080470006033407886e90ac65c9492d85f90aaa1dfc39f812d01924b4a078c0cd002e000425080470006136c485922701e2040c09685f90bfe044608881a081e30e4c2658f27045e1ae4958821503260ec498188151e41011e00080170c3e011c31180f10bda17e4a97867b0d4a200c26688ad019a265c13a40f1802e1e4426640478c3e072420640018002011c31181c902e2228a023c0010c3e005c116952f0cf6103440a88c1099a4d043d387ab019a258c01840018726132c00b80010dce54bc33c81710dd2000c9e1907928b60f0c3f280cd1182183cb1689630f563db2000c4b5002e124c25483a107be080c00080470ca21bfcb92829d24b6136ca2d90790ace143c3bf87131216243448880cd0fce0dec19f88d911425aa4467896305fe0c2c368825911fe10040a782d90f5621dc30d877121ed011e249872514dd00061168017096a124c2548ed1131a0a7492d945b20f22434488877f019a5aa4467833f12c609641858309027e00041ce840f0e7e20641bd85ff011a0b7a00bc08309d205e42768495086a050c324804713060fb400b92ed244e242c0438a80802f10d40a18649008e05e4276898307da042c00b84cb0952020c27484b7089e0694078848305b6127424b905f1e9e0e6445597351fc6507a078c04702f213b400b808309d206942228482808f12940a18649010613a402385bb087207f400b808309d2050c32484b7086a12542bc8ed107d9011e04184e90056129400b81430c9212dc0bc84ed008e012446086c1093a1e9c3d581bd090600c4057845505c1011e2bc8017802e020c07884e9092a1b2c21a81430c921ae428985bb008e02bc217817909da05a413287a308b624741f689b30fd20bf408587c720c503c604184e9092a1b2c21a81430c921ae428985bb008e02bc217817909da03c41f6810b002e116c48e9064802f10d404184e9092a1b2c0a186490d72144c2dd842f008e02bc00b8335094903c604184e9092a1b2c21a81430c921ae428985bb008e05e4276816910e200aa023c483010613a424a86cb086a050c32486b90a2616ec0bc84ed008e127418384cf0f5e260c7ca81e70055011e241808309d2050c32484b702f213b402383ed13060842023c08309d2050c32484b7092a1b2c21784d91216489c0238497002e10d40858f311ee620141e58664802f020c27484950d9610d40a186490d72064c28985bb096e05e42768207015e03c40dd81b10082049c0818237115a265c00b40f181e2020c27484950d9610d40a186490d72144c2dd842f02f213b4332802b29e620241988169073e116c36d91e8840f05e42768435028619240c98483040e040c085830507d9081e04186cb086a050c32486b909d212dc24a817909da08dc16388ad07da265c9398983094902b6b0397050c26039c05680fb02d200aa00bc083028613a424a817909da49cc41984a50efe12a44c18017067e009c7f140f1810613a424a86cb086a050c32486b90a2616ec0bc84ed016217fc37c813101e2039c05680fb130600aa0a1c08309d214041f684b502f213b410386cb0286120c24e82db092e05c4108c0490949050e490938f037e0104a0b81130286099c309833d021e17aa103c2070cca505c081938f032614041f6808309d212540bc84ed058e120c20a8340840f505c0898103271e064c268850107da020c274849502f213b434c96230d861b2c1638267090505e60bc86cb010613a411883ed0af214043328649040e4f0c2dd4207810613a410884a502f21b2c11883ed107a120c1be8393089e53b42808649096e15e43d7813500a610d402391c5237e125c2e786070a7a46f2060c0af0bf22a44b0397350182081c50642318462192404184e906f201c421a4231842212940bc86cb010613a411885070b760bdc491856f121a129c4cb85f92b1a0aac24b421182f21b2c10883ed0af214040fe86488423020c2748379096a020c02484e883fb0e8404184e90cca00ac59285ba82f3020c274849104ee19240bc85bb0ef6144a0bcc1790cca020c2748491085e09dc32486b7137505e604184e9085e))) (q (ReplayFast.packedGroup 6 0x5fe0a5813102db17fc190414b8d8a134410693052c364e3ca0b8921010a06b4089828701d615fcb21897725060c4c27c8029029607343ba87ad0a3a0842075d41702264e3c0d68287124200b4268961b010a17ac7ae820902610246268884d2f9e21349ce86c509a2083420380eb271e02442bf86590b6210943d6832081d7024442684f10bf2101c32c849f06420bc4277808520690246278884d0d8a083435582ea80532a34014404b8a72174c12d86fa8053012c04886bf0d46087499884df01de03940a080288123006411b804b0a0203ac30c814b01223c04099816d21ea05fc2be85890aea17a437886750c06102435a89151a2905fe3c486211f121a520b6ca550c9d04ce297847d081e123428a85370d6a1fcc275404b89e2012c0998019046e05b4875817f0e2d05b60258133003224840b68689046e14040d0842103da08c40f194170226047c0ad42319efa275415241ed8266006407585010461078e86a8fc1011a0ad456585ff217e3e3409841338266012e02581a109e2090c30580f526c603bc28084f103da097c045845f03c643aa121c04b01ea564c11bc5010b1603aa0f6c0f526c603bc28084f10d46097c0f6845f1f86078e225842d0515012e0d084f10a02012c00c824b01d6162c94b404ba6621a8c35f933f022653d423b81e3009655520f6c11f024a090c82881ed09bd08a63539349045108c623e85150ade1462075c4f10a020164061c14b02fe030a02cc4f50af60ea41bb85c7038e42fca7c831f2a0e506ca7b86a705861fcc33d4019895a5c242de8eaf01ea03ac34488530dba5ae417a84c92c46095c00c804b00b21d6c09887c30bfe0914112422f824653443e5422d845a406a051c4710146155c888422da402153490642178a4e155c05191f8842308448038549201d08462ab80a323ed081e22d802a83fb134c0fe83c30a6e243438a41fd8426173439c940103cb000423341e18b0a0a44391830c83bb04bc0b481b5010200fc48b8540839f03dc32e4179a5be05e40e781e1200652442a4900a839f153c2ad90011f6a52440ee8fb8836b06d490290150a9a47f20e4d4352a4621220dec51f25ca0b2a0dac1b523ee154c80341b58abe0d7a0d7cf5b237204020d2c2dd108905e60f280a30ada15a484592df211905c688f80a31fa105a6a5f8f2f026104fe08f8474826f0eac09b91150a8e448a09bc55d0aa2444209ac6e30afa19147d083ee81831d0c46040b98cf6073c2f640678b160ea42bd837709e90026000930500ce03c406080b907be0764004810f8006005c24984dd026e242c913810f02ca15c2087c3ef2e0e1bc2060c001260a019c0788003017207641ef8017017a002409b80c101f317f437840c1aa8e1624b4392ed115a0304a9e834b02a1002607c8001260a019c0788003002e0024015816322b60d9a004c4cb0726113c087800925a2204c00d4009889e132c09a881305461cdc004413589964c2c00d9488821f12a41ea401b821e20341c984cb027e3db43d384f2801312a4227839307d60aa400d80090dee0c247f189f911564bfa07cc001034a000422a80af00ce00ac46086c1037a1e9c20140f180ce00042bc802b107a260c05c8017026a03c409a80f900ce000498285790056113c4c187af0172005c24991c508d624341bf88a11d821b8c32286630baa1c4209ac0f900ce00049828579005620f44c180b9002e04d43a2837d0afa168c4a4976881f315e40008067260a00ac41e844f1306014c05c801701f21d141be837e826b135409a40f9a37e03c640e81350c421e2419640b980ce000405c80cb0af200ac1c9844f29da27e42fc80f08173000403380b901f217e443587970ffe26cc9c487310c7a04fc3d5803102d206f40154169889e06943aa40b980024c1403380030b32005c24981d907be04dc0b485890de25a1c03892ed115a22844cb80c10da23afca19883306061dcc01e937d0fd602e43c5416980024c14033800303b2132c1ef801702ca163439d844f074e489c1e185f91e563c2c081819329125d6c409881b0256033475f945b115211144d0851915460a64535867882cb005c1808379126e0fdc486862f018104de37485a313fe000c37485a3126e0c04060890c819317f42ba40bd87de0de405d406780ce171c00093050c46005c92f8995244e200c2e3925f133623cc3f784a1099615e402980770f5e195c0b18a3b0cbe19ec1cc8287017a15ec0e383b508e60cbc1a685ec817b0c1caac831080cf019c4c1857b0002113c1c994ed074e005c98286230996014c3d78a3b13f202f44ca899d133e24cc43380c901e30d340d781f8819315ec00b84a10bda0aec3c48217005e06e4afb85e50c0e19ea05ecf252a324bac3bf867b0bda0e641f3403b87ea17b42c78d150c0619ec303803a80cf000400b8067017a00ba060c4a1040622844cb888b0da23afca199519007a04dc0b287e7088d02f6982862307520e9c32b86b7089e1284265820302160fd42bd83010bf2030427a8377057e2654a198f252a321f943bf867b280a05f4352888080cf0004982862307520e9c32b86b7089e005c25082030bda00bc085858f017a19ec0be80670952557c3f29433132a489c94288ed14f6181c32185e50bbd019e00b84a100020e9c32b93050c4617b4017858f017a19ec1d4810b0d6e) (q (ReplayFast.packedGroup 6 0x244003c0af000d02460fb817325ca084429d9799254e1bac13f82f9138e143c102813280a717fc2fc8013008a07c4a798091297e147c0938a5b00a602a209bc1ef03e2006c00995cb2482116c34481370bfe094ca7982250f8e1ef44158f8d2e8a211a09bd2410d12572c07284ab03de495c0f88013008a296c097807d236e073409b897721c2009a09bc45b0036004c13d852507b610c4b9496210edd03867fa9745134e069204ec0132c8625dc941809d08c229e405787750036004c3cd80e10a3a548c10840e1815e17fc37c87ad0eda3cb4077827f122502760ba828903ed006ea94801a80d3287c1ab86d8803701a40438013008a006c0e8819d12fa260c3388a1f11360d940ad40698036004ca94809d01c2011400d95291306226c0c4809d002e004c034813702a6108421e80af0f4606f40b84137808a006ca948013013a03844c1889b002e01a410a8153084204da0a9c4a11146052e0af815a826f54a444d8739115a24342b09769087a02bc77a82650d061f0490f9591207903860158696813b004c07a8e7b1dde062409881270bfe226430e80918eea1ff4108401b8026006ca9488a280370274269800901ea004c00d8eaf1dde06243448131024e28d42ff88990f7a024200dc16d013a06cc269800911be0c8407081911f3626cc47583590b6e0f2400d875481c3004c50f81a0813b004c2698009013a021c46f8045000612540ad81591da20a1204ec0f51dde062409881270bfe1f1c44c80918c3a0892011c0030af21c3a009c023013a004c00b813701c2052c022800302b612540a9809102bf3b440ac415bae4a19e20acd725083d054e0228023013a004c00b80e10296000c24a81372282136a0a5c023013a004c0a5801681c3008c04e8013002e03840a5c67b0cee177430f40e1813a008c4c1892b0af2004c00b8137008a1c3c26d890b121a489c4cb814b0ace19f42ba92eb0d2a4e14070868682971c3cb928137884209e40434013826e19dc00941059306116c057891d04ca3bd4b8287bd0f861f1c6c58846812729ec0174013826e02741098009004601140348013010e024c30f40698c4602443d0870f20f1004e8cb84a100261fb4034954f115901a601786b90426002435984bb100608d44c187af099e28ec08182872a3218d44cf85f910ce429409540138426002431b870f0fda2a8c1c2934f132a1c0c20d815302be489c35c8235046601a40828012826f008c04e8213001212841d080450ace19ec33e842f2cca242c9138137066e1ae420f41378ace038695e841e813b571c01140918fda159a011c0912b6e005c360884d1cea23841f0802306420bc42ff876d0166209421840238d82191c73a87ab11c202741f0884d098a1ff43ba80452a52543c27796610046093c4e3848d0a5e0584191409d909a1ff43ba8359064217e4a8784ef104a083c4da81b481231ff43ba804501220274004857901824bc4460860f0f561e9c3dd87b70062038435481ce81c3068404b8169136a1ccc0da8eef0ead02760488045013a04dc23081491126038432585d081c30114048809d026e11840a487470eea052c38781590ace19f410280e10aea194c18e89230d2a19e492b85f902ce11020acc0450122027409b84610292224c325414b89360114048809d026e11840a488930e8e1ff43ba86230cf61acc10284bb0712052c1db814d24ae17b405c815901ea52fc2bd91cf1d663b9498a4159a4ae17b4b0382230bc612b4017857b0f12169c759414b893656a20a4c01702920c5c34b41498e8e171c2e881478e1e5c9209bc7470631030e0a48626813b1d1c37f861f0d0e024e4a297248123076417b80910012118c0ac4091808a1dd40ec80910af206ac19084950bfe18143bf882f1342245441a40918eea1ff417b81d9026e4bc446087b70f76030402287750ffa0bdc0ec910b08d202440548027031a41f492b809301661eb47e680e503b6080484d4093a9a205a41ad4091825e4124059809d28a62462022c04502960b42022d417022601149ce938f0afe248497a87a70f561b14106809109f217e40498a1e8123076402280910f52287a049c1c10126202c189804f1075027e0d483790bd10116048814b010e4e3c490809f008a030c0e687750ffa06fc09bc4632215011609b9417013e047c0908113271e01140498055028e3d742184147813e505c089938f0126015409b821f023e04840a582d10a8600942c28178808b1aac0488009282e047c090811312424e3c0a582d10d8a1344106808503a606bc7d68291027e10dc2cb87771eba011439e96e8826f027c0668921271e02440a580870a022a340e2801700120704451870928b5027e048814b05a205fc434809f151a005c00481370b861e4c3c6862503d2287a09bc869282e044c9c78921010e140436284d1041a013c1a4802d0d86051c45185af0e121f2c83c8837033d027e0bf941702264e3c362820d035a3d743128f3f0f4e056c09b8f2f013e1eb40a3802909f1056ea0b8113271e08bc3d28084826f06b479f87a71eba05fc4349417022624849c786c5041a056c27c8147013e04da0d6c17f10d2505c0898921271e0244362820d0a8615fc41b81ad02b6002427c86ab0dda1bd4b21926d03821ddc219809f0ede1f2a0adc02902b602cc3ba87fd04b906b674c974f1209) (ReplayFast.packedGroup 6 0x180405780410f7a02742ff888f073e1ebc3d380050d8218240f487e2813b010430080130f5e0274b84800500121b0430483fc8123067442c40418c02004cb8486012a5202442fc8009017e0104ac08983099e040c09181210266037c208802b0b8e188c35983290cad037e2ff80de826717fc0d0859b0d8257a406fc7c50f8e02ae19e92c30449010605f80410c0202ac2c640bf808254a430080090a024bd443490c50b1a1f1c7bd4041aa52180400483450082105497a8869218a1f1c4dc4041868a18040099529012217e42ff80ab01be001436094292a7e204440581b1037602fc02081a7053609f420882cf0401037e0048747068a0684231859b21d644241a8835321ae410c0138a6d2b061952055c6012a52002444d85f9002e004c2ff8265013a0684043859b0156204440580bf28020334a2d84cc81572104b1587c51b150276057845b02fa3bd43e1885e803b18ec00e8638812318042ff92a701220274055957b05f651f41b883a30b1903261d1886f075102ae04e80910bfe4a9c0558f7b04ca1f0cbcc8d8b082102ae04880ab036617fc060853a815702ac04e80910bfe4a9c30085f908c6032406f853b0ff6104440580bf0d023e8c6c540df80261d34acc87c905f2001419985b90749032695389fb060e14049378371022a04640a484770da601bc19d88e70c6102ae04885ff2b9a548c4f2409d812217fc4cc9509108102560cc8622812317fc3e28091024a2664a848094812317fc95387c71ef617fc95387c50c0209242c68091024222641e38095834e58aa048c5ff254e281203bc9910026037c00440698a46089201fc53b286a5e644c7401b8f5e133c51d86e50635004e00980690122004c01285ff0bf200fc00d844f08b6116400388a3012a17042c587af013a133c03b8224813b3a7428e92e50dd61cb4ba28ff51f2902560488007007e11642278013004a17fc4d894f3012a05d40fb4091802600942ff85f9007e011444e97710156038409981370192024411289b101390326055803f004a004c2ff8133002e011444e80e1050a08542fc88a3096e04dc341801b12565dc43de979900ee170426780bd2a36032209bc045002600fc44e80ab01c200942fc85ff02665dc40918999015e0a3c04e87bd03fd04ceae581252efd03861768008812302bc1f1822480ef17fc3e39799108625dc3a5876f015e085a012c03f004a01dc048847708f612ac07087af06de0dcc3e581372cd9024601f809100ee006c0098045026602acae581750442039409b935d090a0e548db82872ab20a840974137812209bc0554133804a03843d787cb099e28ec00b8013008a00fc048889d00ee0a1410a801b1256228c09988a1132e3a1c3688831090a121c0a687e52ab20dbc1b983d9077209acb3641338e1e1ebc44e88ad121a08d4119898d0206067421e813d06e21214172829507a5038600b8045002600fc048889d00ee006c495809d1146038445088a9121a2684bd68aa30cf9038601f8091113a006c022801300ee0a1444d88a301c2021c05786d11d7e053406682a10cb50386495814a813b226c00b8285087a054a048c13301210256022889b002e10840098153050902460488017084201dc01f83a10026011414280ab042a07644518147066d024603b803f2b6e12ac04880ab08b6001c0ba9241044204dc097868b03e61b92048d5b7007e006c00980ab08b6001c09781031146162c2108013008a0a1410a967480ef004c03b40258026009403bc03f24420252012c03f015655bc03b80ab004a1dfc01f801b002601140af93852706281a03bc0ab004a09bc21e40258efe017c01f801b002604cc03b838708f211fc24283bf07260ef41e080ab000e0244ae59385248204bc09b8f5f07021a249fe809d01c20092048c421008a004c142801701221ebc1b7837302b20a04081865707d21aca099d5c7007d01de210877f007e006c0098045026602ac22d807702bf005c45181598e1e496a03bc4ab00ed04ce01f8013012b0024176806880ef4e149c180768123108401f801b00260114048845b00d10246451858b104501deae581751f310126a0f84ab001100fe3ba80ab00360244adb892b0026011404a803f0cce19d436a85cd040a12dc551843b0092266c4d0837906fa23cc1e185371dca01dc48383890e0900fe022803f0cbe159a01fc01b007e197c2ba403f812a02ac048803f0ffa1dd40998a79015e197c2e8869508761e24329856f048e47ac33e83430f8258ea099c0950156024401f87fd0eea56dc0b191c706fa197c24640958eea024405595b70036004c02286230cf6195c2bd802f040a085430180950bda5b2453c9257150e282c02c40ab802601a2048c013012202ac426950f00d102ae02280090291024600980690036004c022802b01224f042408009000a188c33d86570b8e15ec27a81c70ef21acc26787f3097602aa048c0070842006c00980450eea1ff402984c5109a5be4131824f28da24c2029c00908c100fe00395b700a604c401f84610a62024201fc7750036004c3fe800700a604c407b81dd01ca04bc022876d007e00947af92e31e5a2492048c00700a61dd400d80130ffa04c407b809103b900fe01f891727f9024609880ef025e07dc130808103c1001e058800680a71ff43ba801b002601142fc85ff00a6)))) (q (q (ReplayFast.packedGroup 6 0x10f4113804d00ae001c4d8801500be554c00d87c9004220e43ae8363024e0154112402190921d64010405f8dd6296c0eb85210c1a089431686891e69015e11380190bf2014c52d85cb26ba09ec875802b0185014e0fa9553050d01462cd81a0808717e426787af14760c3c2cb847b27b6122430080130a0200642ff80430e2e014c0288ead0d4e137c0c0816f0f3e08a4514845f00ae25cc88492a712f6067481d90ad2146176c496405188f64f6c02840538246231a028c7170342119c7e1808d0e89010e300847b007a1ebc2678013003217fc1138015275e0dc409180210f9210444e688428043006430085f90f8e2b2c3a2401580420054021404d899e1ebc51d806f02d605ec021c09b003500f63d784cf0c02004c00c85f907023a2c3e288470d221a2401f8f170e4e1ca401e8632807f133c3d78a3b0c02004c09e95591f2a0484271803e807b18042fc801907021ebc2678013007a11ec09e8f950f3e00fe25f80f0807b17fc2fc94ff099e1ebc3e288470d121a4400c8601082200fc42187c3007a0dc40918224807b1dfc02f83810f5e133c01e840b1f2900f6009830f2c61007621e801703b20dfc3a285fd06fa1b8c35e8645028a02aa00cc01d007a00643e287950f1e1b7c9d14019811e00f4a94801d0c0200644c18052803300643df804d008600f4183860100265604aac811511a5006601e8f1f00a2006400e85ff2901014601e8307067a048409e404d807a048c1824043807a00642ff80430246049411d969d09c9010e300808f0bf2068400b85ff00324a9c00e80430952013411292c300a201a6b2c852e809b00743009529008611dc047803d060e00643de874f01e23e52021c5f9007a0c1c2ff8019254e007419d82250f86260cb3d403d803200742ff803d024a01e402184ad1dde4f7c11140438032007430085ff0bf254a40048042807b18042ff85f9003a0064a948043007a5e5409380f5001100f630085ff0bf2007400c9529007a010c026800880a302347de8fcb05923f02026d2a701ea12b4b848223024e014454180c70e5601a2021d2a72a1a0a941538f53002a1bac2908224807b00643008077123d0066a948601011e00640918041003a00f4021809900121de42c690eb21ae0d3c8214043811e18040048019003a00f430082cd0246010422f90eb0086435c821834f06860ab2021c03d003a17e40d0808f0032049409180410c0217fc021804d083a04ec11e4043867a1ee43e280c8807b00f44348018807b00640928963011e048c020801d0c0217e42ff803d0132029429083150012226c05d843d21d6435c821902721fe0d3c2d28ee9075100f6300808f002e006409281230116010400e85f9000200f41d484f5005e188c414810b207d00f60d0803d0086281445b40438342258c1d087b90f7e1e9c0d38239278607f201ec50f0c761ba41bd8f56803354a400e8043005203d401e85f900320684020860100da0ea42218003068606a479e815a80db010c07a803d0bfe17e400c81a1011a1804054806d1fba0dec2e38f3d0c3a02e47f0406d808603d44e48601007a006402180a901ea01040368f3d002501b600e80290bfe17e40d0808d0c02178c1a3806d0c7203747d840a9803a010c01480f5003201041d0812700db12b407a80a9004e01b206ec37b0bda163c1a883ae808754a402140bf80ee179c1a382ad0c72163c25e86b9046a22c443285df00020f8419885cc8087180401e8019003a07941284019807a010430085ff03b254a400c83a90762010c00b80130012185c367842b0b1a0e8405586e9036e19041e140ab8d720cda021ce7b0b19006630080bf0c0254a405585ff01ba1804a94801d0026010401e80190156037c254802f0c46042c2fc85ff0d8248dcb9880430242027419c40df80121acc414802f0c46042c3bc846105825294563905b015259e2055c6012a52023c0048601007a0deca94801d0bf217fc055801302fa09cc06f8acb0f861f1cbcc8a510a4214d206fc6c1159640bc29440ab86f611843b196f4813b009c05483091fc60804236408f8c0202fa00cc6012a5200f4020801d00ee006420d802f0f6a0dec86a40198c0201dca94803d0082006441485ff0c024a6c1f286570662436a00cc601003254a401e8041282e044c94d850b000a294413887c31fa500f600e86010082146404e81d90bf211f420785ff0bc6004cb84803d25361c8201ec0170406163c2b9850f0d72042c1d792ed115a22c445088e910ca1b4475f85df007a04e4068852b0bae023c4628fc1129e3efa04ec601003a103c020851901561ef43e392f50a1e004ca94970900121c5c04e40ab8bf20684300801d008214640558013109a13d425a970909ea125417b80170012508c26d848f0fe214ba055c5f90c02007420780410a3217fc00995292e12002438b809d0a1e4bd4a0b83e50f720484055409d89ea12d424a8ed080831ebc124401daa5201043de87bf062a18042fc85ff0bc602ec04e81a1010e02fc00b80130f5e1e9c3d5800901be166c3608133264e43ac12c826504d200742c681e910ea04a2099c6090d8201043d787bd0f72118ca00812507fa123a06fc869218a26e205fd7090025027602087bd0f7e18042fc85ff015e02741cf82f9258602fc07a84ad074a049c3fe877529a208b205fc6010026) (q (ReplayFast.packedGroup 6 0x3d7417792bf1fea2b240078100807f134436280450052003403b8187282e03ac9d9811307060a1c14892371e6a00fa01ec0a7003100a6014800d00ee140401e8065008a2134862938f022e13bca8792f5273a1eac02592cd23724b5c4bb8ac92ddd012ea0b8113109a4bd49c7800d038223840c784330ed6112417c403d807a005c03b8045271e2484a0b86190226118c168813f09c500f603b87470a0200a4109803d0e12012c23188a7218a18542cd80478a02431430a800d282e4e3c88183e5022607048808433084d00f603b82130a021acc2e387ef075a17d430f402980ee14040148017007a0fe40238057034201542c6806906f615143594057807a00a428095290be9011e01e80290a02011ca948005036e0b12023c047007a0fe40d0805500ee117c3bc8029002e14042c690c5232220a4141870907661b1a02ac077098611949334047807a0fe403b8029002e14bc27e8047047e0682023c0770fc214bc01e8029002e1404a9480050ef206dcab6848c807b00a4023803d00974a6c05b403d8a02011c03380770ef2003422f91bf007a17ec025805501124fc43839332807b00f429740558a02019c03b8029002e071c0198709076622fc2974047801a01dc2618045109a4bd49ce87ab09de109401fd41702264e3c94d814103e207bc95f8576807b01dc01480170942080c280851509fa146429c83012d4d006e3cb858101fe463a00cc0550261004e2d180db0c8900460cc863e801b004430080190bfe17e4009801b001a00f403b85a9007e17a41c486270846083437884b51256505c9c7892109a217ac090811303265b8c40284e307e2050c25788f7040659cc245403f8022180400c85ff0bf2004c00d800d007a01dc2d486270de212d42be8ead028600fc0d082d71252496ca2d890b121a1e043c280d701a223d445086d1029e4e3c2f58193100a0fcc1c783f0807f06dc3208674807b1bc42c4857d0c4e24ac2f185a30d72042c01e8017001200fc2178046807b042c35c857d0b1e178c75685e9006a0684afd812501da19d419885330bbd00d625a84391da10046300801b003224ac00680130c2e17e42f18035005e17b42fb83a90b1e1e249758301132a26749138933037216ac75680cd01b2034c2e393c72bf606040d080110c46081435c84bd14f623fc476819b032e06541c54035801a004c30085f90bc600d41d883ef0b1e4bac4ce8933079a005c756858c806b24f41bc80350c0217e437180710c8900d6006860100ee1c2400985f9003200d41f780f90d9e1e2497580172882268475686c9013d00d62ff837921fa1f1c879886907ca3f042ac90ee8037180400c85e30036015c01a8501007a56dc00b403580ae180400c805d0b4600d41ef85f90bfe213497a90c510d213bc3de82d50a2a1174088405d80ae180400d80190bc61e2442684c52b6e020c01e80db0d8a4bd491687b90e35015eadb82050036180401a80190bc6020c240884d001a13142fe85890dfa4ac4378858f0216015c44f899510624bb40a886d1115a22c43ce88e910ca57343ea81390bbe14b433a4057a44e4a147b985e10cea1e7420840358036180400c85e32b6e020c01f84bf00ee00d401ec5a3007a0e5a01fc41b0b5200f62c79504806b180404192212bba18042c685f90bfe178c0d0818b130e02fa00dd5b7001a180404182030bf200642be83ef109a131400d86bd00421b14bf185eb0482179c40284ef032610842e440218dc6020c1f7884d0afa191401091272a1e179c1278ac108f9008608586b90342055c97685f11162095446d83750e89006e4268601010617e4203922101825be432285e70cc62b4c0d040138c02004a006c60100261ebc010800d064a584c34f80f1024208aa006c0210f5e133c3008013003217e42ff800d061e006c3e3876711c6104442183bb0fb2014426787af108e1a24208847b27b6004c113804d0c664b0c7fa802b00b9006e2fc84cf0f5e28ec006830f0b2e11ec9ed8489090a00843008013003217fc01f87c513c608a401e801b00a2081c31a401b84524f6c26781e70d820e4495b803508c602bc35082250a36006a01ac85704da0f6c01a8732807b1804006847b002600842fc80190a02133c3d78a3b061e4f6c01f89e30452005c242803d07222aac02b81a10b2a17c4387942280af02bc469403d801a11ec3008013004217fc2fc80190a02133c3d78a3b27b600fc4f1822913620144057806f03ea172c01e403f8f5e133c208859f1085003601087af099e00642fc836f001a21342778f5105d23a2c3e4400d8f5e133c01095e52ab2003451d86010026138c1b78501003200fc3e382e905ca10444218f510fbe1f642458091280a12ba01fc6010032133c3d78a3b00265564af284e30902005c2ff843f027a048c08185010bf200fc31a82250e1e496c26d92c32042242c2d1922725623c9a021c06f03ee568c1698a58807f10844698086807b140400c8601007a189c2d4842f0a0900f63e285f90bfe089496190288043133c3d78a3b0c02004c30b8501003217e42ff8021027a55641b7803f02421d6414f81e709c61594028801d0c6900863d78601002611ec9ed802101e21a9c39a84de80431ebc267804300421f1ca4d4021803218042ff85f90a0211ec9ed804303ce133c02880130f5e28ec01e84850dd6) (ReplayFast.packedGroup 6 0x3bc23d955906da04f41b78aa7023e183400f801b0c59007e86c85ef1355006e9ea91830f95006600680250022000400d8017012e1c3400c8ed48037000c26787af2c56202c0f3800d004a00043048a3b0022134c1098745015e006c00f828d052e3c5c03f806f11221a3c021401f801a1dac3e587290861006e0be95a28023003c2698001001a009473880090e1e006c157843d0021006e2698001001a009473880090006003c00d802302fa145c00f88268047000400680251ce21a9400187af099e00ac304962b009a224200fc00d004a02d4057817d0a2e26c400f87f505221f043d888e2803f116c006802502fa02d405786a50f5e133c06583dd280a25b4aac836f005a0b941c687cb265a04c200dc4d300121ebc267800d004a0004007887114be1f3c0158827040e1d2c40b817d0fb250144b686288007007c00084d30006019c22d80308023005c24a802909b5000e00f83a10036005c0068001004a004430b800f03b2000c37486cf085e02ac1d84003804600cc00780030ac6207c03880388067008c00d8001001e0764269842f021d008e000800d004a007c0be801b0022185c007800303b2008c210870b015e00cc3608609232e0f3c0fd4033801e1e84269824d085e134c0b24031801a09ba011c017001e000c24a802909ad007e00d800d0002009400884d3000a1634360801f0a120dac405881100d60fec07480f301f626d4a9f401f803e134c3a380230ade018200fc017001e000cb43809e803700040068025002257ec0bb8e711a66006c057970501ca007c0fb402389a61d1c35e81450bcd007e007820080371634269874726c6019c23090bf2db600cca5280368023134c00483992bf605dc07185310bb100060088495001a134c0128087001e006c26787af003e068400086a7004600c439a803500824bac4d0891508d62a041be850f287e1a7a020c00f019d00d6007864509fe198a018c495001e1c3c26d890b121a489c4cb804080471a9c94a879f05c5000600f801b0022134c043800d001e005c00080510e1e06740e8925b212a1dfc7968466803f125400684d3004a021c007801f002e0004484870f2975007e00d800d020e009200dc011092a00342698025010e003c00184db121a006c484801701ee2a5400f8035004600c40c980450d264bcc2604045801a009454284cb109221143d587b70f760fec922839b03920b9c1484031801a134c0128011010e125426d890d1212005c07b8a9500462a142658031109221143db9245098100c624a800f0d5a4e2427b877f1d4e18e2011c087001e06740e88463214d007e00680250b66130200dc4d3010e1254007800309b624344cb81a10036158c32292730c7213ec00b80012a7a067453b401b801e000c26d890b244e085427f8f270cde042c1e14011892a00342698025010e003c36080230c12136c485890d244e265c00f801104161a9c022801b017a4bacb6394110efe1f940278067006200d42268049030625b2027c0f5095a223419f401b8d82082c00680250c121a9c34e859301ee2a542c8803505c6006c3cc805b03d2216a022c6c1001a00942bc81e721c2202c159804101ee29f2020c03125d6003c0d0803d0c8a4af4371401189a6003c0068087092a008c26d890d1142005c75f80cd025a04c403a801f24b618ac3bf80011216489c012803100821e743d785870e7e009c06383e7067e068405e84a9284654f42ce85b50d8e00441a34041834e003409886c1001e1f343e58b4100821c7c39f82cf109100c60228588803f134c0438495001e008c26d890b11ea489c360800d004a185c00f804f0dfe06842df839d0d723b4479386e702061ebc32683890ba60cdc54a8016803f134c87e8087092a003c01184db121a265c48588d9001a009430486c10012132c4608579102a082c353879d0f4e1eac3db869d00aa3cf42c6805707f600c42cb871d08d2007c82f8f4d20820aa447f83552321015e30787e52aad00c60068025001e0fec018829b026a4bac030404f89a643f40438495001e008c26d890d132e013c41b87bb00ae005c7cb943280af003c269804f0f5e161c87e87bb0f56021c24a802309b624344cb800d004a1824360820b0d4e1a7402a8f3d08c646fc81991c1287616848dd80570a2215ac2a88fed0a7e46f202bc00f0d7a19140ae85e680ab03dc062404f801a003c011804f09a6021c24a84db121a228400b90eb28823afc233877f019a1f2c1798130809f134c04390eb001a19840124035892a003c2c6809f06f216242d180350df5012e0069705022a3b4c03780af13f602b40fb404781ea3bbc0984045801e1bec2d192bd0b5100fe00780950d6500f62d492eb0d7900e62c487890dc500de28a856f08f90066027801880532424486400f80ee00fc43684d10a02431402280292fc60034490800f0d86011c2338037014e086401e80392572028a023c4d100ee00fc436800f0d8601140148a4f05a25f8c043850103aa011c87582b900cd003e9c78921008a00a4527803f05a25f8c04384d100ee1404862800d041a074c0428395001e075486b90eb220644042cd807302aa02cc88480670f5612a41398b431ed9003e01f82d100525f8c03b8467001e02cc2cd400f80ee5f8c233938f237202144908045149e21b475684d10d8a003409882911e6a))) (q (ReplayFast.packedGroup 5 0x1c4f440118022000c000800f0c461acc3a385c709760e24ac5925f029a265491388f52476195c360801b03260fc440290e101260ea200dc1f9000e07da008c0012ade17b400186b3001a00940be8213040600444c1802f0752006c32b86c1232e1824380810507fa0c4427a843d000e02c414185e5233d006e0078623005e042c35c81a310123dcc45888af116a219447c803b0842116c1ff84f480230004ab785ed00061acc00786230af64bac4ca92270022195c7b981030df21902008d56f000215ec00186b3001e188c25d85ed001a00940be86c1232e182438095a309ea07ac26787af03ce28ec7ca93af005a061414640098c1a1a849f689010fb5000e0018001001a009400880090036007c0708177044e4f1c02c847901ca14c422a8052803700440018001125615ec004800f0c46003401280870c3e006c1d484bd0602008c2e387ef003a1e7401785610216042445688b1070e265c46d8eb306c217b414080f7150a1abc335865725e2072c0e187b707cd0076004800f0c46132c00680251182195cb8088ad132e3acc2f680f7150a007442440238012082c00680251e7a012446588c10819006e004800d004a006c75685c6803715e432b87af0af6002400680250fde006c75985ed01ee2a14870801d86ba4c1a00dc3a1001e188c0cd86b7125626544cd922711e608cc766846f02060ed4b0981c680230f84adb8017109a5be43349221097e086c00680250006006c25e80111a325e7445685e911423b0448485e68037003cadb884d2df2488445e4003aa52000a008c5cd130e19ba001c00d004a5c240044001801a134c0008003008e00240008003002202bc00684d3004a011c00780ad2c0e5c1402580e7123a04740028019810228aa008c00103b2000c006804709a6009430b843d0022003c3878017092a516c92d84db019a1dfc485890d2c5a069c46c80190c765a1c31c89830e723d0c374800705fe0dec14193e30255006600184d3087a00040068047002e003c387925b0efe516c06681a72c5a125426d890d004a006420d81df22fa19bc1a386c113061ce47a1809d000e04aa00cc00309a610f4000800d008e005c007870f24b61dfca2d80cd034e009430b849503b23b4405583a1068600ac18387af1315004600b800f081e143c8be80aa80070064157800309a6000400f800d004a185c008800f003a134c0008003003e00340128019055e0044699801b08c2025c07e4019800600042698019003f003401280090732089c0bb80e308f6556200cc0030022000400c801b0e8a00ac006800f01a9006e00187af099e00340128011000257ec11381770d4e) (q (ReplayFast.packedGroup 4 0x33400686ef0e3e0fec0044011ab8e0002004c017132e3c944508ebf001e00f401c8021002654f40a880f88003001c00b8005001a00940018001001e188c359861f097600fc0048635005e1ae420b823280130004002861f000e005c001800f0c4659642e3898311920da2003c00d004a3ab4adb80010b8e000400195b70d660e2424d80050c3e00fc007862309760814043800d004a1a9c939958b132a053447a88ff05c648ec1f8857b0cae201418086c121c20ea2002c00d004a000c000800f000a005cadb8e712bf63ab4b8486230d6624ac2f6822701ca03bc3a385c70af6081425d878925d611e43f783890be626544d08907038e23d4180970524760ea408c82b70cad00160088213001a00940018001001e0fd400c86230d6600141a6804d000e171c004925f0cda195a003c00d004a0044002821307ea013400a80010032145c32b810d0c81001600883f5000200642bd80030d6600340128213001e0ea41808005000e171c03d803109e9001e2508203014100161fa800d004a003c003812f0262009c0e2807d0102006c51580048037003401280030002003c03d845b09e900661fa800d004a000c007884d098a098cab7950f09de51b42108007025e04c40318027038a18440dd80188023084c006800f00222134131952909de) (ReplayFast.packedGroup 2 0x4d4c001800d001e0014000884d0016004400395cd0f9e046c0ce81d10b3642c43b68464800f000400887af04361eac3ce8005000621340038017001a009400788bd03164bb445689971e4a1dfc3e8800911c20242004c017132e3c943bf88a11d7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40788 : (runProg 6 (evenMask 217) (s40788,get4 s40788 0) p40788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h16 h44 h46 h60 h62 h64 h72 h80 h88 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2997 u126 126),Z6839,(R u1 Z3 1)⟩,⟨Z618,Z4148,(R Z7767 u64 64),Z618⟩,⟨Z1393,Z5059,Z1393,Z1393⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5626 u103 103),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩⟩,⟨⟨(R u65 Z127 65),Z3380,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z936,Z4336,Z936,Z936⟩,⟨(R u93 Z1490 93),(R Z5166 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2264 44),Z5994,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨Z298,Z3591,(R (R Z7435 u16 16) u80 80),Z298⟩,⟨(R u29 Z1044 29),Z4533,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5292,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z503,Z3823,Z7529,Z503⟩,⟨(R (R Z1225 u8 8) u56 56),Z4939,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1863,Z5466,Z1863,Z1863⟩,⟨(R u62 Z2742 62),Z6570,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u60 Z3061 60),(R (R Z6932 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z717,Z4194,Z717,Z717⟩,⟨Z1413,Z5088,Z1413,Z1413⟩,⟨(R u44 Z2152 44),(R Z5681 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩⟩,⟨⟨Z175,Z3452,(R Z7308 u88 88),Z175⟩,⟨Z981,Z4382,Z981,Z981⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5211,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2357 109),Z6062,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z383 72),Z3639,(R (R Z7453 u16 16) u80 80),(R u72 Z383 72)⟩,⟨Z1107,Z4596,Z1107,Z1107⟩,⟨Z1761,Z5343,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6350,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z529,Z3879,Z7582,Z529⟩,⟨Z1307,Z4960,Z1307,Z1307⟩,⟨Z1937,Z5514,Z1937,Z1937⟩,⟨(R Z2810 u56 56),Z6682,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R Z3258 u125 125) 127),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z4226,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1429 60),Z5108,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2199 44),(R Z5727 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R (R Z7400 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z998,Z4430,Z998,Z998⟩,⟨(R u93 Z1581 93),Z5235,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6138,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3690,(R (R Z7480 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1146,Z4652,Z1146,Z1146⟩,⟨Z1815,(R Z5391 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6418,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z551,Z4077,(R Z7637 u88 88),Z551⟩,⟨Z1337,Z4984,Z1337,Z1337⟩,⟨Z1972,(R Z5551 u103 103),Z1972,Z1972⟩,⟨(R u120 Z2877 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,(R (R Z7117 u64 64) u88 88),(R u1 Z89 1)⟩,⟨Z907,(R Z4284 u103 103),Z907,Z907⟩,⟨(R Z1461 u124 124),Z5138,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u44 Z2246 44),Z5796,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R Z270 u8 8),Z3546,(R (R Z7418 u16 16) u80 80),(R Z270 u8 8)⟩,⟨Z1017,Z4488,Z1017,Z1017⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5260 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6210,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z478,Z3764,(R Z7501 u88 88),Z478⟩,⟨Z1174,Z4914,Z1174,Z1174⟩,⟨(R u44 Z1832 44),Z5436,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u60 Z2648 60),(R (R Z6490 u64 64) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u44 Z574 44),Z4102,(R (R Z7684 u64 64) u88 88),(R u44 Z574 44)⟩,⟨Z1362,(R Z5013 u103 103),Z1362,Z1362⟩,⟨Z2001,Z5598,Z2001,Z2001⟩,⟨(R u113 Z2939 113),Z6808,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u60 Z3009 60),(R Z6847 u64 64),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4158 u103 103),(R Z7786 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1400,Z5063,Z1400,Z1400⟩,⟨(R u109 Z2110 109),Z5638,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z139,Z3408,Z7245,Z139⟩,⟨Z954,Z4343,Z954,Z954⟩,⟨(R u93 Z1496 93),Z5178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6014,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z317,Z3613,(R (R Z7440 u16 16) u80 80),Z317⟩,⟨(R u93 Z1076 93),Z4556,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1734,Z5318,Z1734,Z1734⟩,⟨Z2522,(R (R Z6310 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z507,Z3854,Z7554,Z507⟩,⟨(R u29 Z1255 29),Z4943,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1868 u108 108),Z5474,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 Z2754 62),Z6590,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u60 (R u44 Z3068 44) 60),(R (R Z6941 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),Z4202,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1417 60),Z5092,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2182,Z5693,Z2182,Z2182⟩⟩,⟨⟨(R u72 Z180 72),Z3458,(R (R Z7342 u64 64) u88 88),(R u72 Z180 72)⟩,⟨Z985,Z4388,Z985,Z985⟩,⟨(R u93 Z1531 93),Z5215,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6082,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3645,(R (R Z7458 u16 16) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1116,Z4602,Z1116,Z1116⟩,⟨Z1770,Z5353,Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z6365,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z536,Z4050,(R Z7587 u64 64),Z536⟩,⟨Z1317,Z4968,Z1317,Z1317⟩,⟨(R Z1946 u46 46),Z5522,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2817 120),(R Z6706 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7079 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4233,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1433 60),Z5117,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2215,(R Z5753 u103 103),Z2215,Z2215⟩⟩,⟨⟨(R u65 Z233 65),Z3505,(R (R Z7405 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1002,Z4443,Z1002,Z1002⟩,⟨(R u93 Z1591 93),(R Z5239 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u44 Z2440 44),Z6158,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u65 Z452 65),Z3729,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z452 65)⟩,⟨Z1151,Z4674,Z1151,Z1151⟩,⟨(R u44 Z1820 44),Z5418,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z557,Z4083,(R Z7641 u88 88),Z557⟩,⟨Z1347,Z4992,Z1347,Z1347⟩,⟨Z1976,(R Z5559 u103 103),Z1976,Z1976⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6785 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,(R Z7169 u64 64),(R u1 Z99 1)⟩,⟨Z922,Z4296,Z922,Z922⟩,⟨(R Z1465 u124 124),Z5142,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5818 u103 103),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨(R u72 Z277 72),Z3555,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u72 Z277 72)⟩,⟨Z1024,Z4514,Z1024,Z1024⟩,⟨(R Z1654 u88 88),Z5268,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),Z6238,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z488,Z3793,(R Z7508 u88 88),Z488⟩,⟨Z1192,Z4922,Z1192,Z1192⟩,⟨(R u44 Z1836 44),Z5445,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2666 120),Z6514,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u44 Z585 44),Z4126,Z7703,(R u44 Z585 44)⟩,⟨Z1374,(R Z5021 u103 103),Z1374,Z1374⟩,⟨Z2035,Z5602,Z2035,Z2035⟩,⟨(R u62 Z2953 62),Z6815,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3042 127),(R Z6855 u64 64),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4164,Z7843,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,Z5067,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3417,(R (R Z7293 u16 16) u80 80),(R Z163 u8 8)⟩,⟨Z962,Z4350,Z962,Z962⟩,⟨(R u29 Z1502 29),Z5199,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6030,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z325 u8 8),Z3617,(R (R Z7444 u16 16) u80 80),(R Z325 u8 8)⟩,⟨(R u93 Z1088 93),Z4564,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1749,Z5329,Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z511,Z3866,(R Z7567 u88 88),Z511⟩,⟨Z1278,Z4947,Z1278,Z1278⟩,⟨(R u109 Z1905 109),(R Z5483 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6610,Z2770,Z2770⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6956,(R u65 Z34 65)⟩,⟨(R Z746 u16 16),Z4211,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1421,Z5096,Z1421,Z1421⟩,⟨(R Z2186 u108 108),Z5711,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u72 Z185 72),Z3464,(R Z7352 u64 64),(R u72 Z185 72)⟩,⟨Z990,Z4395,Z990,Z990⟩,⟨Z1553,Z5223,Z1553,Z1553⟩,⟨(R u45 Z2384 45),(R Z6098 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3672,(R (R Z7463 u16 16) u80 80),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1127,(R Z4623 u103 103),Z1127,Z1127⟩,⟨Z1787,Z5368,Z1787,Z1787⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z542,Z4058,(R Z7622 u64 64),Z542⟩,⟨Z1327,Z4972,Z1327,Z1327⟩,⟨Z1957,Z5527,Z1957,Z1957⟩,⟨(R u127 Z2828 127),(R Z6736 u88 88),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,Z7084,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4254,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1444,Z5121,Z1444,Z1444⟩,⟨(R Z2237 u108 108),(R Z5762 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z256,Z3519,(R (R Z7409 u16 16) u80 80),Z256⟩,⟨Z1006,Z4451,Z1006,Z1006⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5248,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2482 u108 108),(R (R Z6174 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z465,Z3738,(R Z7489 u88 88),Z465⟩,⟨Z1155,Z4905,Z1155,Z1155⟩,⟨Z1824,Z5422,Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z6454 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z561,Z4088,(R (R Z7651 u64 64) u88 88),Z561⟩,⟨Z1353,Z4997,Z1353,Z1353⟩,⟨Z1984,Z5567,Z1984,Z1984⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3355,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨Z926,Z4319,Z926,Z926⟩,⟨(R u29 Z1474 29),Z5150,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2255 44),Z5962,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u72 Z285 72),Z3564,(R (R (R Z7426 u16 16) u80 80) u88 88),(R u72 Z285 72)⟩,⟨Z1031,Z4519,Z1031,Z1031⟩,⟨(R (R Z1658 u80 80) u88 88),Z5272,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z495,Z3800,Z7512,Z495⟩,⟨(R Z1197 u88 88),Z4926,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1847,Z5454,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z599,Z4136,(R Z7732 u64 64),Z599⟩,⟨Z1383,(R Z5029 u103 103),Z1383,Z1383⟩,⟨(R (R Z2056 u8 8) u56 56),Z5610,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u60 Z2962 60),(R Z6820 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3054 60),Z6875,(R u65 Z21 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4170,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1409,Z5078,Z1409,Z1409⟩,⟨(R u44 Z2138 44),(R Z5672 u103 103),(R u44 Z2138 44),(R u44 Z2138 44)⟩⟩,⟨⟨(R Z167 u8 8),Z3424,(R (R Z7299 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z970,Z4370,Z970,Z970⟩,⟨(R u29 Z1506 29),Z5203,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3632,(R (R Z7449 u16 16) u80 80),(R u72 Z332 72)⟩,⟨Z1099,Z4572,Z1099,Z1099⟩,⟨Z1756,Z5334,Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z518,Z3875,(R Z7572 u88 88),Z518⟩,⟨(R u93 Z1292 93),Z4955,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1924,Z5509,Z1924,Z1924⟩,⟨Z2779,Z6658,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3243 127),(R Z7030 u64 64),(R u1 Z38 1)⟩,⟨Z767,Z4219,Z767,Z767⟩,⟨Z1425,Z5104,Z1425,Z1425⟩,⟨(R u44 Z2191 44),Z5719,(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩,⟨⟨Z194,Z3489,Z7392,Z194⟩,⟨Z994,Z4403,Z994,Z994⟩,⟨(R u29 Z1564 29),(R Z5227 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2397 45),Z6118,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3682,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z415 1)⟩,⟨(R Z1142 u88 88),(R Z4631 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1800,Z5377,Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R Z6402 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z546,Z4070,(R Z7631 u64 64),Z546⟩,⟨Z1332,Z4980,Z1332,Z1332⟩,⟨Z1967,Z5536,Z1967,Z1967⟩,⟨(R u120 Z2869 120),Z6769,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,(R Z7095 u88 88),(R u65 Z70 65)⟩,⟨Z883,Z4270,Z883,Z883⟩,⟨Z1451,Z5129,Z1451,Z1451⟩,⟨Z2241,Z5774,Z2241,Z2241⟩⟩,⟨⟨Z266,Z3536,(R (R Z7413 u16 16) u80 80),Z266⟩,⟨Z1011,Z4479,Z1011,Z1011⟩,⟨(R Z1628 u64 64),Z5252,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6190,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z472,Z3758,Z7496,Z472⟩,⟨Z1167,Z4909,Z1167,Z1167⟩,⟨Z1828,Z5432,Z1828,Z1828⟩,⟨(R u113 Z2616 113),(R Z6474 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,Z4095,(R (R Z7666 u64 64) u88 88),Z565⟩,⟨Z1357,Z5005,Z1357,Z1357⟩,⟨Z1995,Z5589,Z1995,Z1995⟩,⟨(R u113 Z2921 113),Z6803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3372,(R (R Z7197 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z931,Z4330,Z931,Z931⟩,⟨(R u93 Z1485 93),Z5158,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5978,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨(R u72 Z289 72),Z3575,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u72 Z289 72)⟩,⟨(R Z1038 u88 88),Z4528,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6282,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z499,Z3816,Z7520,Z499⟩,⟨Z1203,Z4930,Z1203,Z1203⟩,⟨Z1854,Z5458,Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z6554,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4143,(R Z7740 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨Z1389,Z5037,Z1389,Z1389⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5618,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6828 u64 64) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z2998 u124 124) u126 126),Z6840,(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4151,Z7770,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1394,Z5060,Z1394,Z1394⟩,⟨(R u45 Z2084 45),(R Z5627 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R u65 Z128 65),Z3382,(R Z7203 u88 88),(R u65 Z128 65)⟩,⟨Z941,(R Z4338 u103 103),Z941,Z941⟩,⟨(R u93 Z1491 93),(R Z5167 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5998,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z300,Z3593,(R (R Z7436 u16 16) u80 80),Z300⟩,⟨(R u29 Z1056 29),Z4534,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z504,Z3824,Z7533,Z504⟩,⟨(R (R Z1226 u8 8) u56 56),Z4940,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z1865 u108 108),Z5467,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2743 62),Z6578,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u60 (R u44 Z3062 44) 60),(R (R Z6933 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),Z4195,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1414,Z5089,Z1414,Z1414⟩,⟨Z2156,(R Z5682 u103 103),Z2156,Z2156⟩⟩,⟨⟨Z176,Z3454,Z7309,Z176⟩,⟨Z982,Z4384,Z982,Z982⟩,⟨(R u93 Z1527 93),Z5212,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6066,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u72 Z386 72),Z3641,(R (R Z7455 u16 16) u80 80),(R u72 Z386 72)⟩,⟨Z1108,Z4599,Z1108,Z1108⟩,⟨Z1762,(R Z5344 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R Z6354 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z531,Z3881,Z7583,Z531⟩,⟨Z1310,Z4961,Z1310,Z1310⟩,⟨Z1940,Z5515,Z1940,Z1940⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z6686 u64 64),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7071 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z4227,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1430,Z5109,Z1430,Z1430⟩,⟨Z2204,Z5732,Z2204,Z2204⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R (R Z7401 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z999,Z4435,Z999,Z999⟩,⟨(R u93 Z1582 93),Z5236,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z6146,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3691,(R (R Z7481 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R Z1147 u88 88),Z4654,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1817 u103 103),(R Z5392 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z554,Z4078,(R Z7638 u88 88),Z554⟩,⟨Z1342,Z4985,Z1342,Z1342⟩,⟨Z1973,Z5552,Z1973,Z1973⟩,⟨(R u120 Z2878 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3333,Z7120,(R u1 Z90 1)⟩,⟨Z908,Z4293,Z908,Z908⟩,⟨(R Z1462 u124 124),Z5139,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u44 Z2247 44),Z5797,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R Z273 u8 8),Z3547,(R (R Z7419 u16 16) u80 80),(R Z273 u8 8)⟩,⟨Z1018,Z4493,Z1018,Z1018⟩,⟨Z1639,Z5261,Z1639,Z1639⟩,⟨(R u49 Z2494 49),Z6214,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z481,Z3765,(R Z7502 u88 88),Z481⟩,⟨Z1186,Z4915,Z1186,Z1186⟩,⟨(R u44 Z1833 44),Z5437,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2651 u56 56),Z6494,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z579,Z4103,(R Z7685 u88 88),Z579⟩,⟨Z1363,Z5014,Z1363,Z1363⟩,⟨Z2030,Z5599,Z2030,Z2030⟩,⟨(R Z2942 u125 125),Z6810,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3037 127),Z6848,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4159 u103 103),Z7794,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1401,Z5064,Z1401,Z1401⟩,⟨(R u109 Z2115 109),Z5653,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨Z141,Z3410,Z7249,Z141⟩,⟨Z957,Z4344,Z957,Z957⟩,⟨(R (R u93 Z1499 93) u125 125),Z5193,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2314 109),Z6018,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z320,Z3614,(R (R Z7441 u16 16) u80 80),Z320⟩,⟨(R u93 Z1077 93),(R Z4558 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1735,(R Z5319 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z508,Z3859,(R Z7556 u64 64),Z508⟩,⟨(R u29 Z1261 29),(R Z4944 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z1869 u108 108),Z5475,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2757 u56 56),Z6594,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u60 (R u44 Z3072 44) 60),(R (R Z6944 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z722,Z4204,Z722,Z722⟩,⟨Z1418,Z5093,Z1418,Z1418⟩,⟨(R Z2183 u108 108),Z5708,(R Z2183 u108 108),(R Z2183 u108 108)⟩⟩,⟨⟨Z181,Z3460,Z7343,Z181⟩,⟨Z986,(R Z4390 u103 103),Z986,Z986⟩,⟨(R u93 Z1532 93),Z5216,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2381 u126 126),Z6086,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3647,(R (R Z7459 u16 16) u80 80),(R (R u72 Z402 72) u88 88)⟩,⟨Z1117,Z4603,Z1117,Z1117⟩,⟨Z1772,(R Z5355 u103 103),Z1772,Z1772⟩,⟨(R u113 Z2555 113),Z6366,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z537,Z4051,Z7594,Z537⟩,⟨Z1321,Z4969,Z1321,Z1321⟩,⟨(R Z1948 u46 46),Z5523,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z6710 u64 64),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R u120 Z3298 120) 127),(R (R Z7080 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4234,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1440,Z5118,Z1440,Z1440⟩,⟨Z2231,Z5754,Z2231,Z2231⟩⟩,⟨⟨Z244,Z3506,(R (R Z7406 u16 16) u80 80),Z244⟩,⟨Z1003,Z4444,Z1003,Z1003⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5240,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6162,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z455,Z3733,(R (R Z7486 u16 16) u80 80),Z455⟩,⟨Z1152,Z4675,Z1152,Z1152⟩,⟨Z1821,Z5419,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6442,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z558,Z4085,(R (R Z7642 u64 64) u88 88),Z558⟩,⟨Z1348,Z4993,Z1348,Z1348⟩,⟨Z1978,(R Z5560 u103 103),Z1978,Z1978⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6787 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z7180,(R u1 Z100 1)⟩,⟨Z923,Z4314,Z923,Z923⟩,⟨(R u29 Z1468 29),Z5143,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z5823 u103 103),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z281,Z3559,(R (R (R Z7423 u16 16) u80 80) u88 88),Z281⟩,⟨Z1025,Z4515,Z1025,Z1025⟩,⟨(R Z1655 u80 80),(R Z5269 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z6242,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z489,Z3794,(R Z7509 u88 88),Z489⟩,⟨Z1193,Z4923,Z1193,Z1193⟩,⟨Z1837,(R Z5446 u103 103),Z1837,Z1837⟩,⟨(R u120 Z2667 120),Z6518,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4130,Z7724,(R Z586 u16 16)⟩,⟨Z1380,Z5022,Z1380,Z1380⟩,⟨Z2041,Z5603,Z2041,Z2041⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z6817 u64 64),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3043 127),Z6857,(R u1 Z18 1)⟩,⟨Z671,Z4166,Z7849,Z671⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨(R u109 Z2128 109),Z5658,(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3418,(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z164 u8 8)⟩,⟨Z967,Z4351,Z967,Z967⟩,⟨(R u29 Z1503 29),(R Z5200 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u72 Z328 72),Z3618,(R (R Z7445 u16 16) u80 80),(R u72 Z328 72)⟩,⟨Z1091,Z4567,Z1091,Z1091⟩,⟨Z1752,Z5330,Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z512,Z3868,(R Z7568 u88 88),Z512⟩,⟨(R u93 Z1281 93),Z4952,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z1906 109),Z5488,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2772 120),Z6614,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨Z35,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z6971 u88 88),Z35⟩,⟨(R Z747 u16 16),Z4215,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u60 Z1422 60),Z5097,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2187,Z5712,Z2187,Z2187⟩⟩,⟨⟨(R u72 Z186 72),Z3465,Z7364,(R u72 Z186 72)⟩,⟨Z991,Z4396,Z991,Z991⟩,⟨(R u29 Z1554 29),Z5224,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z6106,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z406,Z3675,(R (R Z7464 u16 16) u80 80),Z406⟩,⟨Z1139,(R Z4624 u103 103),Z1139,Z1139⟩,⟨Z1788,Z5373,Z1788,Z1788⟩,⟨Z2574,Z6390,Z2574,Z2574⟩⟩,⟨⟨Z543,Z4062,Z7624,Z543⟩,⟨Z1328,Z4973,Z1328,Z1328⟩,⟨Z1962,Z5532,Z1962,Z1962⟩,⟨(R u127 Z2831 127),(R (R Z6749 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,Z7085,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4256,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1445,Z5122,Z1445,Z1445⟩,⟨(R Z2238 u108 108),(R Z5763 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z257,Z3527,(R (R (R Z7410 u16 16) u64 64) u80 80),Z257⟩,⟨Z1007,Z4452,Z1007,Z1007⟩,⟨Z1606,Z5249,Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),Z6178,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z466,Z3739,Z7490,Z466⟩,⟨Z1158,Z4906,Z1158,Z1158⟩,⟨Z1825,(R Z5423 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z6458 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z562,(R Z4091 u103 103),(R Z7654 u88 88),Z562⟩,⟨Z1354,Z5002,Z1354,Z1354⟩,⟨Z1986,Z5572,Z1986,Z1986⟩,⟨Z2893,(R Z6794 u88 88),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,(R (R Z7191 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z927,Z4322,Z927,Z927⟩,⟨(R u29 Z1477 29),Z5151,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5966,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨(R u72 Z286 72),Z3566,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u72 Z286 72)⟩,⟨Z1035,(R Z4522 u103 103),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6262,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z496,Z3810,Z7513,Z496⟩,⟨(R Z1198 u88 88),Z4927,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1848,Z5455,Z1848,Z1848⟩,⟨(R u49 Z2688 49),Z6538,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z605,Z4138,Z7733,Z605⟩,⟨Z1384,(R Z5030 u103 103),Z1384,Z1384⟩,⟨(R u120 Z2068 120),Z5611,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 Z2965 62),(R Z6821 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u60 (R u44 Z3055 44) 60),(R Z6882 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4171,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1410,(R Z5080 u103 103),Z1410,Z1410⟩,⟨Z2145,Z5674,Z2145,Z2145⟩⟩,⟨⟨(R u72 Z172 72),Z3427,(R (R Z7304 u16 16) u80 80),(R u72 Z172 72)⟩,⟨Z971,Z4374,Z971,Z971⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5208,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3633,(R (R Z7450 u16 16) u80 80),(R u72 Z334 72)⟩,⟨Z1101,(R Z4589 u103 103),Z1101,Z1101⟩,⟨Z1758,Z5335,Z1758,Z1758⟩,⟨(R u49 Z2531 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z519,Z3876,(R Z7575 u88 88),Z519⟩,⟨(R u93 Z1293 93),Z4957,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1931,Z5510,Z1931,Z1931⟩,⟨(R Z2785 u126 126),Z6666,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3244 127),Z7057,(R u1 Z39 1)⟩,⟨Z768,Z4220,Z768,Z768⟩,⟨(R u60 Z1426 60),Z5105,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2194 44),Z5720,(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,(R Z7397 u64 64),(R u1 Z195 1)⟩,⟨Z995,Z4404,Z995,Z995⟩,⟨(R u29 Z1565 29),Z5228,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R Z6122 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z420 1),Z3684,(R (R Z7476 u16 16) u80 80),(R u1 Z420 1)⟩,⟨(R Z1143 u88 88),(R Z4632 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1812 u103 103),Z5383,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6406,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z547,Z4071,(R Z7633 u88 88),Z547⟩,⟨Z1333,Z4981,Z1333,Z1333⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨(R u120 Z2871 120),Z6771,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3325,Z7096,(R u65 Z71 65)⟩,⟨Z894,Z4278,Z894,Z894⟩,⟨Z1453,(R Z5130 u103 103),Z1453,Z1453⟩,⟨(R u44 Z2243 44),(R Z5789 u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z267,Z3540,(R (R Z7414 u16 16) u80 80),Z267⟩,⟨Z1013,(R Z4484 u103 103),Z1013,Z1013⟩,⟨(R (R Z1629 u16 16) u64 64),Z5253,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6194,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z475,Z3759,Z7497,Z475⟩,⟨Z1169,Z4910,Z1169,Z1169⟩,⟨(R u44 Z1829 44),Z5433,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2617 113),(R Z6478 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z567,Z4096,(R Z7675 u88 88),Z567⟩,⟨Z1358,Z5006,Z1358,Z1358⟩,⟨Z1996,(R Z5590 u103 103),Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R Z6805 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3373,(R (R Z7198 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z932,Z4332,Z932,Z932⟩,⟨(R u93 Z1486 93),Z5159,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2260 44),(R Z5982 u88 88),(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨Z290,Z3577,(R (R (R Z7432 u16 16) u80 80) u88 88),Z290⟩,⟨(R Z1040 u88 88),Z4529,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5285 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6290 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z500,Z3817,Z7522,Z500⟩,⟨Z1206,Z4931,Z1206,Z1206⟩,⟨Z1856,Z5459,Z1856,Z1856⟩,⟨(R u113 Z2720 113),Z6558,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z615 u108 108),Z4144,Z7742,(R Z615 u108 108)⟩,⟨Z1390,Z5042,Z1390,Z1390⟩,⟨(R u120 Z2073 120),Z5619,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6833,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2999,Z6842,(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4152,Z7773,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1395,Z5061,Z1395,Z1395⟩,⟨(R u45 Z2090 45),Z5632,(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3384,Z7206,(R u65 Z129 65)⟩,⟨Z943,(R Z4339 u103 103),Z943,Z943⟩,⟨(R u93 Z1493 93),Z5172,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z6006,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z315,Z3595,(R (R Z7438 u16 16) u80 80),Z315⟩,⟨Z1065,Z4535,Z1065,Z1065⟩,⟨Z1723,Z5298,Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z505,Z3825,Z7534,Z505⟩,⟨(R (R Z1227 u8 8) u56 56),Z4941,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z1866 u108 108),Z5468,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 Z2751 62),Z6582,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 (R u44 Z3066 44) 60),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),Z4196,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1415,Z5090,Z1415,Z1415⟩,⟨Z2171,Z5687,Z2171,Z2171⟩⟩,⟨⟨(R u72 Z178 72),Z3455,Z7310,(R u72 Z178 72)⟩,⟨Z983,Z4385,Z983,Z983⟩,⟨(R u93 Z1528 93),Z5213,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6070,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z392 72),Z3642,(R (R Z7456 u16 16) u80 80),(R u72 Z392 72)⟩,⟨Z1111,Z4600,Z1111,Z1111⟩,⟨Z1763,Z5347,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6358,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z532,Z3923,Z7585,Z532⟩,⟨Z1315,Z4966,Z1315,Z1315⟩,⟨Z1943,Z5516,Z1943,Z1943⟩,⟨(R (R Z2812 u56 56) u63 63),Z6690,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3260 u125 125) 127),(R (R Z7077 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z776,Z4228,Z776,Z776⟩,⟨(R u60 Z1431 60),Z5110,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2205,Z5733,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R (R Z7402 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1000,(R Z4440 u103 103),Z1000,Z1000⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5237,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6150,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3706,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1148,Z4655,Z1148,Z1148⟩,⟨Z1818,Z5398,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6430,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z555,Z4079,(R Z7639 u88 88),Z555⟩,⟨Z1344,Z4986,Z1344,Z1344⟩,⟨Z1974,Z5553,Z1974,Z1974⟩,⟨(R u120 Z2880 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3335,(R Z7127 u64 64),(R u1 Z91 1)⟩,⟨Z920,Z4294,Z920,Z920⟩,⟨(R Z1463 u124 124),(R Z5140 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5802,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨(R u72 Z275 72),Z3550,(R (R Z7420 u16 16) u80 80),(R u72 Z275 72)⟩,⟨Z1019,Z4495,Z1019,Z1019⟩,⟨Z1645,Z5262,Z1645,Z1645⟩,⟨(R u49 Z2495 49),Z6218,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z483,Z3771,(R Z7503 u88 88),Z483⟩,⟨Z1187,Z4916,Z1187,Z1187⟩,⟨Z1834,Z5438,Z1834,Z1834⟩,⟨(R u120 Z2660 120),Z6498,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4104,(R (R Z7686 u64 64) u88 88),(R u44 Z580 44)⟩,⟨Z1365,Z5015,Z1365,Z1365⟩,⟨Z2031,(R Z5600 u103 103),Z2031,Z2031⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3038 127),Z6850,(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4162,(R Z7795 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1402,(R Z5065 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2116 109),Z5654,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z161,Z3412,Z7266,Z161⟩,⟨Z959,Z4347,Z959,Z959⟩,⟨Z1500,Z5194,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6022,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3615,(R (R Z7442 u16 16) u80 80),(R Z321 u8 8)⟩,⟨(R u93 Z1082 93),(R Z4560 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1736,Z5322,Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z509,Z3860,Z7558,Z509⟩,⟨(R u29 Z1266 29),Z4945,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z1870 u108 108),Z5476,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2763 120),(R Z6598 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u60 Z3074 60) u64 64),Z6948,(R u65 Z31 65)⟩,⟨Z724,Z4207,Z724,Z724⟩,⟨Z1419,(R Z5094 u103 103),Z1419,Z1419⟩,⟨(R Z2184 u108 108),(R Z5709 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨Z182,Z3462,Z7344,Z182⟩,⟨Z988,(R Z4392 u103 103),Z988,Z988⟩,⟨(R u93 Z1534 93),Z5217,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6090,Z2382,Z2382⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3649,(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1119,Z4604,Z1119,Z1119⟩,⟨Z1782,Z5357,Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z539,Z4052,(R Z7611 u64 64),Z539⟩,⟨Z1322,Z4970,Z1322,Z1322⟩,⟨(R Z1949 u46 46),(R Z5524 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2820 120),Z6734,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u120 Z3299 120) 127),Z7082,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4235,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1441,(R Z5119 u103 103),Z1441,Z1441⟩,⟨Z2235,Z5756,Z2235,Z2235⟩⟩,⟨⟨Z247,Z3508,(R (R Z7407 u16 16) u80 80),Z247⟩,⟨Z1004,Z4446,Z1004,Z1004⟩,⟨(R u93 Z1593 93),Z5241,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2469,(R Z6166 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z459,Z3735,(R (R (R Z7487 u16 16) u64 64) u80 80),Z459⟩,⟨Z1153,Z4676,Z1153,Z1153⟩,⟨Z1822,Z5420,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6449 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z559,Z4086,(R Z7643 u88 88),Z559⟩,⟨Z1349,(R Z4994 u103 103),Z1349,Z1349⟩,⟨Z1981,(R Z5561 u103 103),Z1981,Z1981⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6790 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,(R (R Z7188 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z924,Z4316,Z924,Z924⟩,⟨(R u29 Z1471 29),Z5148,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2253 44),Z5838,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨Z282,Z3560,(R (R (R Z7424 u16 16) u80 80) u88 88),Z282⟩,⟨Z1029,Z4516,Z1029,Z1029⟩,⟨(R (R Z1656 u80 80) u88 88),Z5270,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z6246 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z491,Z3795,(R Z7510 u88 88),Z491⟩,⟨(R Z1195 u88 88),Z4924,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z1838 44),Z5448,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2673 120),Z6522,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z593,Z4132,Z7730,Z593⟩,⟨Z1381,Z5023,Z1381,Z1381⟩,⟨(R (R Z2053 u8 8) u56 56),Z5608,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6818 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3044 127),Z6860,(R u65 Z19 65)⟩,⟨Z688,Z4167,Z688,Z688⟩,⟨Z1407,Z5076,Z1407,Z1407⟩,⟨Z2133,(R Z5664 u103 103),Z2133,Z2133⟩⟩,⟨⟨Z165,Z3420,(R (R Z7296 u16 16) u80 80),Z165⟩,⟨Z968,Z4352,Z968,Z968⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5201,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2321 109),Z6038,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3619,(R (R Z7447 u16 16) u80 80),(R u72 Z329 72)⟩,⟨Z1095,Z4570,Z1095,Z1095⟩,⟨Z1753,Z5331,Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z513,Z3873,(R Z7569 u88 88),Z513⟩,⟨(R u93 Z1286 93),Z4953,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1917 109),Z5489,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2773 120),(R Z6626 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6979 u88 88),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z4216,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u60 Z1423 60),Z5102,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2188 u108 108),(R Z5717 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z187,Z3467,Z7374,Z187⟩,⟨Z992,Z4398,Z992,Z992⟩,⟨(R u29 Z1555 29),Z5225,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2393 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3677,(R (R Z7465 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1140,(R Z4627 u103 103),Z1140,Z1140⟩,⟨Z1789,(R Z5374 u103 103),Z1789,Z1789⟩,⟨Z2575,Z6394,Z2575,Z2575⟩⟩,⟨⟨Z544,Z4063,(R Z7629 u64 64),Z544⟩,⟨Z1329,Z4974,Z1329,Z1329⟩,⟨Z1963,Z5533,Z1963,Z1963⟩,⟨(R u120 Z2867 120),Z6754,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3319,Z7086,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4258,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨(R Z2239 u108 108),Z5768,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z264,Z3528,(R (R (R Z7411 u16 16) u80 80) u88 88),Z264⟩,⟨Z1008,Z4469,Z1008,Z1008⟩,⟨Z1611,(R Z5250 u103 103),Z1611,Z1611⟩,⟨(R (R Z2484 u80 80) u108 108),Z6182,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z470,Z3741,Z7492,Z470⟩,⟨Z1160,Z4907,Z1160,Z1160⟩,⟨(R u44 Z1826 44),Z5425,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2614 113),(R Z6462 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z563,(R Z4092 u103 103),(R (R Z7659 u64 64) u88 88),Z563⟩,⟨Z1355,Z5003,Z1355,Z1355⟩,⟨Z1987,Z5587,Z1987,Z1987⟩,⟨(R u49 Z2901 49),Z6795,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,(R (R Z7192 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z929,Z4326,Z929,Z929⟩,⟨(R (R u29 Z1483 29) u61 61),Z5152,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u44 Z2257 44),(R (R Z5970 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R u72 Z287 72),Z3572,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u72 Z287 72)⟩,⟨(R Z1036 u88 88),Z4526,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6270,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z497,Z3811,Z7516,Z497⟩,⟨(R Z1199 u88 88),Z4928,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1850,(R Z5456 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2708 113),Z6546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4140,Z7735,(R Z612 u80 80)⟩,⟨Z1385,(R Z5031 u103 103),Z1385,Z1385⟩,⟨(R u72 Z2069 72),Z5612,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2982,(R Z6823 u88 88),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3056 60),Z6887,(R u65 Z23 65)⟩,⟨Z714,Z4172,Z714,Z714⟩,⟨Z1411,Z5081,Z1411,Z1411⟩,⟨(R u44 Z2150 44),Z5675,(R u44 Z2150 44),(R u44 Z2150 44)⟩⟩,⟨⟨(R u72 Z173 72),Z3433,(R (R Z7305 u16 16) u80 80),(R u72 Z173 72)⟩,⟨Z979,Z4378,Z979,Z979⟩,⟨(R u29 Z1508 29),Z5209,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6054 u88 88),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z352 u103 103),Z3635,(R (R Z7451 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1102,(R Z4590 u103 103),Z1102,Z1102⟩,⟨Z1759,Z5340,Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z522,Z3877,(R (R Z7577 u64 64) u88 88),Z522⟩,⟨(R u93 Z1299 93),(R Z4958 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1934,Z5511,Z1934,Z1934⟩,⟨Z2787,Z6674,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3246 127),(R (R Z7068 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R Z4223 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1427,Z5106,Z1427,Z1427⟩,⟨(R u44 Z2197 44),(R Z5725 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨(R u1 Z201 1),Z3493,(R (R Z7398 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z996,Z4422,Z996,Z996⟩,⟨(R u29 Z1567 29),Z5229,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6130,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3688,(R (R Z7477 u16 16) u80 80),(R u1 Z421 1)⟩,⟨(R Z1144 u88 88),Z4650,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1813 u103 103),Z5384,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6410,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z548,Z4074,(R Z7634 u88 88),Z548⟩,⟨Z1335,Z4982,Z1335,Z1335⟩,⟨Z1969,Z5545,Z1969,Z1969⟩,⟨(R u120 Z2872 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z87,Z3326,(R Z7106 u64 64),Z87⟩,⟨Z896,Z4280,Z896,Z896⟩,⟨Z1456,Z5132,Z1456,Z1456⟩,⟨(R u44 Z2244 44),(R Z5790 u103 103),(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨(R Z268 u8 8),Z3542,(R (R Z7415 u16 16) u80 80),(R Z268 u8 8)⟩,⟨Z1014,Z4486,Z1014,Z1014⟩,⟨(R (R Z1630 u16 16) u64 64),Z5258,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6198,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z476,Z3762,Z7498,Z476⟩,⟨Z1170,Z4912,Z1170,Z1170⟩,⟨Z1830,Z5434,Z1830,Z1830⟩,⟨Z2626,(R Z6482 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u44 Z569 44),Z4099,(R (R Z7677 u64 64) u88 88),(R u44 Z569 44)⟩,⟨Z1359,Z5007,Z1359,Z1359⟩,⟨Z1998,Z5591,Z1998,Z1998⟩,⟨(R u113 Z2933 113),(R Z6806 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3375,(R (R Z7199 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z933,Z4333,Z933,Z933⟩,⟨(R u93 Z1487 93),Z5160,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z5986,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z291,Z3579,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z291⟩,⟨(R Z1041 u88 88),Z4530,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z501,Z3818,Z7525,Z501⟩,⟨Z1212,Z4932,Z1212,Z1212⟩,⟨Z1857,Z5464,Z1857,Z1857⟩,⟨(R Z2731 u125 125),Z6562,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4146,Z7745,(R (R Z616 u80 80) u108 108)⟩,⟨Z1391,Z5057,Z1391,Z1391⟩,⟨(R u72 Z2074 72),Z5620,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6834,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u60 Z3008 60),Z6845,(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4155,Z7785,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1396,Z5062,Z1396,Z1396⟩,⟨Z2107,Z5633,Z2107,Z2107⟩⟩,⟨⟨(R u65 Z130 65),Z3385,(R (R Z7237 u64 64) u88 88),(R u65 Z130 65)⟩,⟨Z953,(R Z4340 u103 103),Z953,Z953⟩,⟨(R u93 Z1494 93),Z5173,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6010,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z316,Z3596,(R (R Z7439 u16 16) u80 80),Z316⟩,⟨(R u93 Z1070 93),Z4536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1729,Z5313,Z1729,Z1729⟩,⟨(R u113 Z2521 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z506,Z3830,Z7537,Z506⟩,⟨Z1254,Z4942,Z1254,Z1254⟩,⟨Z1867,(R Z5473 u103 103),Z1867,Z1867⟩,⟨(R u62 Z2752 62),Z6586,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u60 Z3067 60),(R (R Z6935 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),Z4198,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1416,Z5091,Z1416,Z1416⟩,⟨Z2180,Z5688,Z2180,Z2180⟩⟩,⟨⟨(R u72 Z179 72),Z3456,(R Z7332 u88 88),(R u72 Z179 72)⟩,⟨Z984,Z4386,Z984,Z984⟩,⟨(R u93 Z1529 93),(R Z5214 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6078,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3644,(R (R Z7457 u16 16) u80 80),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1114,Z4601,Z1114,Z1114⟩,⟨Z1765,Z5352,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6362,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z535,Z3931,Z7586,Z535⟩,⟨Z1316,Z4967,Z1316,Z1316⟩,⟨(R Z1945 u46 46),Z5521,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6694,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3261 u125 125) 127),(R (R Z7078 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z830,Z4231,Z830,Z830⟩,⟨(R u60 Z1432 60),Z5116,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2209,Z5738,Z2209,Z2209⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R (R Z7403 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1001,Z4442,Z1001,Z1001⟩,⟨(R u93 Z1590 93),Z5238,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6154,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z447 65),Z3719,(R (R Z7484 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1149,Z4656,Z1149,Z1149⟩,⟨Z1819,Z5403,Z1819,Z1819⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z556,Z4082,(R Z7640 u88 88),Z556⟩,⟨Z1345,Z4991,Z1345,Z1345⟩,⟨Z1975,Z5554,Z1975,Z1975⟩,⟨(R u120 Z2883 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3337,(R Z7151 u64 64),(R u1 Z92 1)⟩,⟨Z921,Z4295,Z921,Z921⟩,⟨(R Z1464 u124 124),Z5141,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u44 Z2249 44),(R Z5817 u103 103),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u72 Z276 72),Z3551,(R (R Z7421 u16 16) u80 80),(R u72 Z276 72)⟩,⟨Z1023,Z4496,Z1023,Z1023⟩,⟨(R (R Z1653 u80 80) u88 88),Z5263,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2498 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z486,Z3773,(R Z7506 u88 88),Z486⟩,⟨Z1190,Z4921,Z1190,Z1190⟩,⟨(R u44 Z1835 44),Z5443,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u120 Z2661 120),Z6510,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4122,(R (R Z7687 u64 64) u88 88),(R u44 Z581 44)⟩,⟨Z1368,Z5016,Z1368,Z1368⟩,⟨Z2032,Z5601,Z2032,Z2032⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6813,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3041,Z6853,(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4163,Z7840,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1403,Z5066,Z1403,Z1403⟩,⟨(R u109 Z2121 109),Z5656,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3413,(R Z7291 u64 64),(R Z162 u8 8)⟩,⟨Z960,Z4349,Z960,Z960⟩,⟨(R u29 Z1501 29),Z5198,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z6026 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z323 u8 8),Z3616,(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z323 u8 8)⟩,⟨(R u93 Z1083 93),Z4562,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1737,Z5327,Z1737,Z1737⟩,⟨(R u49 Z2525 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z510,Z3861,(R Z7565 u64 64),Z510⟩,⟨(R u29 Z1267 29),Z4946,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z1873 45),(R Z5482 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2764 120),Z6606,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6950,(R u65 Z32 65)⟩,⟨(R Z745 u16 16),Z4210,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u60 Z1420 60),Z5095,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2185 u108 108),Z5710,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u72 Z184 72),Z3463,Z7351,(R u72 Z184 72)⟩,⟨Z989,Z4393,Z989,Z989⟩,⟨(R Z1552 u126 126),Z5222,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),Z6094,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3651,(R (R Z7462 u16 16) u80 80),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1120,(R Z4621 u103 103),Z1120,Z1120⟩,⟨Z1783,Z5358,Z1783,Z1783⟩,⟨(R u113 Z2557 113),Z6382,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z541,Z4055,Z7620,Z541⟩,⟨Z1323,(R Z4971 u103 103),Z1323,Z1323⟩,⟨Z1956,Z5525,Z1956,Z1956⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6735,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z3310 120),(R Z7083 u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4236,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1442,Z5120,Z1442,Z1442⟩,⟨(R Z2236 u108 108),(R Z5761 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z255,Z3512,(R (R Z7408 u16 16) u80 80),Z255⟩,⟨Z1005,Z4450,Z1005,Z1005⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5242,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2475,Z6170,Z2475,Z2475⟩⟩,⟨⟨Z460,Z3737,(R (R (R Z7488 u16 16) u64 64) u80 80),Z460⟩,⟨Z1154,Z4904,Z1154,Z1154⟩,⟨(R u44 Z1823 44),Z5421,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2605 113),(R Z6450 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z560,Z4087,(R Z7649 u88 88),Z560⟩,⟨Z1352,Z4995,Z1352,Z1352⟩,⟨Z1983,Z5566,Z1983,Z1983⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6791 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3353,(R (R Z7189 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z925,Z4318,Z925,Z925⟩,⟨(R u29 Z1473 29),(R Z5149 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5954,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨(R u72 Z284 72),Z3563,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u72 Z284 72)⟩,⟨Z1030,Z4518,Z1030,Z1030⟩,⟨(R (R Z1657 u80 80) u88 88),Z5271,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),Z6254,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z492,Z3799,(R (R Z7511 u64 64) u88 88),Z492⟩,⟨(R Z1196 u88 88),Z4925,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1845,Z5449,Z1845,Z1845⟩,⟨(R Z2678 u124 124),(R Z6530 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z594,Z4134,(R Z7731 u64 64),Z594⟩,⟨Z1382,Z5024,Z1382,Z1382⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5609 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z6819 u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3049 u124 124),(R Z6873 u64 64),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),Z4168,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1408,Z5077,Z1408,Z1408⟩,⟨Z2136,Z5667,Z2136,Z2136⟩⟩,⟨⟨(R Z166 u8 8),Z3422,(R (R Z7298 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z969,Z4369,Z969,Z969⟩,⟨(R u29 Z1505 29),Z5202,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3620,(R (R Z7448 u16 16) u80 80),(R u72 Z331 72)⟩,⟨Z1096,Z4571,Z1096,Z1096⟩,⟨Z1755,(R Z5332 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z517,Z3874,(R Z7570 u88 88),Z517⟩,⟨(R u93 Z1287 93),Z4954,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1920 u103 103),Z5494,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2776 120),Z6654,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3242 127),Z6987,(R u1 Z37 1)⟩,⟨Z750,Z4217,Z750,Z750⟩,⟨Z1424,Z5103,Z1424,Z1424⟩,⟨Z2189,Z5718,Z2189,Z2189⟩⟩,⟨⟨Z191,Z3488,Z7386,Z191⟩,⟨Z993,Z4402,Z993,Z993⟩,⟨(R u29 Z1556 29),Z5226,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,(R (R Z7466 u16 16) u80 80),(R u1 Z414 1)⟩,⟨Z1141,(R Z4628 u103 103),Z1141,Z1141⟩,⟨Z1799,Z5376,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R Z6398 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z545,Z4066,Z7630,Z545⟩,⟨Z1330,Z4979,Z1330,Z1330⟩,⟨Z1966,Z5535,Z1966,Z1966⟩,⟨(R u120 Z2868 120),Z6756,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3320,Z7089,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4262,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1450,Z5128,Z1450,Z1450⟩,⟨(R Z2240 u108 108),Z5769,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z265,Z3531,(R (R Z7412 u16 16) u80 80),Z265⟩,⟨Z1009,Z4470,Z1009,Z1009⟩,⟨(R Z1627 u16 16),Z5251,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2485 u80 80),(R Z6186 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z471,Z3756,Z7495,Z471⟩,⟨Z1165,Z4908,Z1165,Z1165⟩,⟨(R u44 Z1827 44),Z5426,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2615 113),(R Z6470 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z564,Z4094,(R Z7664 u88 88),Z564⟩,⟨Z1356,(R Z5004 u103 103),Z1356,Z1356⟩,⟨Z1990,Z5588,Z1990,Z1990⟩,⟨(R u49 Z2902 49),Z6801,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3366,(R (R Z7194 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z930,Z4328,Z930,Z930⟩,⟨(R u93 Z1484 93),(R Z5157 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5974,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨(R u72 Z288 72),Z3574,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u72 Z288 72)⟩,⟨(R Z1037 u88 88),Z4527,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5279,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6278,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z498,Z3813,Z7517,Z498⟩,⟨Z1202,(R Z4929 u103 103),Z1202,Z1202⟩,⟨Z1851,Z5457,Z1851,Z1851⟩,⟨(R u113 Z2713 113),Z6550,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4142,Z7738,(R (R Z613 u80 80) u108 108)⟩,⟨Z1388,Z5036,Z1388,Z1388⟩,⟨(R u120 Z2070 120),(R Z5617 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2992,(R Z6826 u88 88),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 (R u44 Z3060 44) 60),(R Z6920 u88 88),(R u65 Z24 65)⟩,⟨Z715,Z4190,Z715,Z715⟩,⟨Z1412,Z5083,Z1412,Z1412⟩,⟨(R u44 Z2151 44),(R Z5680 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩⟩,⟨⟨(R u72 Z174 72),Z3451,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u72 Z174 72)⟩,⟨Z980,Z4381,Z980,Z980⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5210,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2356 109),Z6058,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z380 72),Z3637,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u72 Z380 72)⟩,⟨Z1105,Z4595,Z1105,Z1105⟩,⟨Z1760,Z5341,Z1760,Z1760⟩,⟨(R u113 Z2549 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z524,Z3878,Z7580,Z524⟩,⟨Z1304,Z4959,Z1304,Z1304⟩,⟨Z1936,Z5512,Z1936,Z1936⟩,⟨(R (R Z2809 u56 56) u63 63),Z6678,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3255 127),(R (R Z7069 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R Z4224 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u60 Z1428 60),(R Z5107 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u44 Z2198 44),(R Z5726 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z218,Z3495,(R (R (R Z7399 u16 16) u80 80) u88 88),Z218⟩,⟨Z997,Z4426,Z997,Z997⟩,⟨(R u93 Z1580 93),Z5230,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6134,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z429,Z3689,(R (R (R Z7478 u16 16) u64 64) u80 80),Z429⟩,⟨(R Z1145 u88 88),Z4651,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1814 u103 103),Z5385,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z550,Z4075,(R Z7635 u88 88),Z550⟩,⟨Z1336,(R Z4983 u103 103),Z1336,Z1336⟩,⟨Z1971,Z5546,Z1971,Z1971⟩,⟨(R u120 Z2874 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R Z7107 u88 88),Z88⟩,⟨Z906,(R Z4282 u103 103),Z906,Z906⟩,⟨Z1460,Z5133,Z1460,Z1460⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5791 u103 103),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨(R Z269 u8 8),Z3545,(R (R Z7417 u16 16) u80 80),(R Z269 u8 8)⟩,⟨Z1015,Z4487,Z1015,Z1015⟩,⟨(R (R Z1631 u16 16) u64 64),Z5259,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6202,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z477,Z3763,(R Z7500 u64 64),Z477⟩,⟨Z1172,(R Z4913 u103 103),Z1172,Z1172⟩,⟨Z1831,(R Z5435 u103 103),Z1831,Z1831⟩,⟨Z2628,(R Z6486 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z573,Z4100,(R Z7679 u88 88),Z573⟩,⟨Z1360,Z5012,Z1360,Z1360⟩,⟨Z1999,Z5593,Z1999,Z1999⟩,⟨(R u113 Z2934 113),Z6807,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,(R (R Z7200 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z934,Z4334,Z934,Z934⟩,⟨(R u93 Z1489 93),(R Z5165 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z5990,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z293,Z3589,(R (R Z7434 u16 16) u80 80),Z293⟩,⟨Z1042,Z4531,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z502,Z3821,Z7528,Z502⟩,⟨(R (R Z1224 u8 8) u56 56),Z4938,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1860,(R Z5465 u103 103),Z1860,Z1860⟩,⟨Z2734,(R Z6566 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4147,(R Z7758 u64 64),(R (R Z617 u80 80) u108 108)⟩,⟨Z1392,Z5058,Z1392,Z1392⟩,⟨(R u120 (R u72 Z2075 72) 120),(R Z5625 u103 103),(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R Z2996 u124 124),(R Z6838 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40788 ok40788)
