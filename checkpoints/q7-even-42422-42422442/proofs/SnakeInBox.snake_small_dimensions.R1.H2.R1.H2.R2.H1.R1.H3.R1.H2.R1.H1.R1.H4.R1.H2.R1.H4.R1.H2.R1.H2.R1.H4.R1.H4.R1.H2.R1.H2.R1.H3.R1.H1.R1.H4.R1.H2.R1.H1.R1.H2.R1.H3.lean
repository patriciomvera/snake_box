import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s36568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963856087936163868) (lf 1044925280483147812) (lf 57349)) (node (lf 8486322021408760414342) (lf 100066832859176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906183) (lf 8855401042256591503444) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574799) (lf 1108015261108060268) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13490266249) (lf 1080973869248479299) (lf 1044953867785797680) (lf 13490266249)) (node (lf 26941189349391) (lf 8855337969871575646252) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254295) (lf 891797947766325260) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 1044909887320621064) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 8855220867485170778140) (lf 9076897092324469669996) (lf 12013723795)) (node (lf 65424633159703) (lf 100067638165556) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114603743) (lf 85222217875478) (lf 17114603743) (lf 17114603743)) (node (lf 1157563658807279808) (lf 738668407435853838) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 157234323775510) (lf 7084324430306089467934) (lf 157234323775510) (lf 157234323775510)) (node (lf 8523341879) (lf 954868679756595264) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 127553751547952) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 140747421122580) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 1080956277062172707) (lf 1071946878650286116) (lf 872488965)) (node (lf 2751766537) (lf 9298077839840896450600) (lf 2751766537) (lf 2751766537)) (node (lf 13758980237) (lf 9372026976508780085344) (lf 13758980237) (lf 13758980237)) (node (lf 140203773452463) (lf 6051171642093026263048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9887652997285959254020) (lf 14227767363) (lf 1062958370958999622) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 131952938975276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804653068487) (lf 698140415144149006) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 1153052355618258952) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136348821) (lf 864776895597117468) (lf 117110136348821) (lf 117110136348821)) (node (lf 450613) (lf 8855392017465150701620) (lf 450613) (lf 450613)) (node (lf 827427) (lf 140754333909014) (lf 827427) (lf 827427)) (node (lf 3244301) (lf 972855590743572494) (lf 3244301) (lf 3244301))) (node (node (lf 123158188507292) (lf 105563719991326) (lf 123158188507292) (lf 123158188507292)) (node (lf 1441187619047702576) (lf 9298167925027583557696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 128108608430249) (lf 1044943975603830854) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473761) (lf 747680004737122326) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1105927) (lf 900815593925050414) (lf 1044926379994775590) (lf 1105927)) (node (lf 127554691563656) (lf 9298167911833444024360) (lf 127554691563656) (lf 127554691563656)) (node (lf 62127843434569) (lf 85221278351368) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722499121) (lf 7305586267904576503816) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13758734477) (lf 711654508266242076) (lf 1153056757825585222) (lf 13758734477)) (node (lf 11216124826914795126824) (lf 105564793733166) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5973385289) (lf 1071941932995690510) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609606910140) (lf 9002749775282748817420) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 100615985488007) (lf 963856087936253980) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 7852597349) (lf 1130534359360454692) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 8781623034677966864398) (lf 3211559) (lf 3211559))) (node (node (lf 95119098552453) (lf 117658348077086) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358017413252) (lf 131954818023496) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040943819) (lf 129752774836304) (lf 16040943819) (lf 16040943819)) (node (lf 3309935) (lf 972859988790345750) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 9076843010646034153510) (lf 11208351879)) (node (lf 59926403915789) (lf 7822230229749414133804) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771796639890) (lf 1107970729612066824) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662515) (lf 8560036922513145774088) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671480967) (lf 9297915703657241051164) (lf 8707908156658962727000) (lf 10671480967)) (node (lf 134702322573477) (lf 8265096203806836424750) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 137998642053140) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 1153040261258608652) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 172041) (lf 8855446047466539712540) (lf 172041) (lf 172041)) (node (lf 12953559213) (lf 8855401025763917086774) (lf 12953559213) (lf 12953559213)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 8707601874500905631764) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 94569274638376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789254) (lf 1008922871206674510) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 139104127639725) (lf 1130537661385048152) (lf 139104127639725) (lf 139104127639725)) (node (lf 3416479) (lf 1153051257046138902) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 1134996726765027356) (lf 140748494602276) (lf 1106053)) (node (lf 2751782949) (lf 9298023796645367906344) (lf 2751782949) (lf 2751782949)) (node (lf 14564270217) (lf 123159530176596) (lf 14564270217) (lf 14564270217)) (node (lf 61030076637231) (lf 1108016360619688046) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9597722763) (lf 954875276826345539) (lf 140751984590896) (lf 9597722763)) (node (lf 61026184060943) (lf 8855355984270085161004) (lf 61026184060943) (lf 61026184060943)) (node (lf 12618104419557713690646) (lf 972862741059141644) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9298262528114529304756) (lf 140746615816200) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220629) (lf 7084360458003596869660) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 900818886755680308) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587295) (lf 85222218137622) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 783713201815928862) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 1135012667535769664) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 130852286480432) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178833) (lf 9003056024455457079316) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 783720904101576748) (lf 8560262117887677497380) (lf 2483134469)) (node (lf 7046832169) (lf 1080956277062484008) (lf 7046832169) (lf 7046832169)) (node (lf 61028331806791) (lf 139654083887216) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374702) (lf 8707502788712033533960) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9887797121271134789636) (lf 1135024762163740739) (lf 140750776565830) (lf 9887797121271134789636)) (node (lf 1071961176664227982) (lf 98967723868206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 747682759824424974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 1152999579327774732) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 954862087519248530) (lf 9298023790048298139676) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 532533) (lf 117659824472116) (lf 532533) (lf 532533)) (node (lf 1925349) (lf 137999715532836) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 140747018207246) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 112160789856286) (lf 417827) (lf 417827)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 132506789159081) (lf 1071965573368102982) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162467) (lf 1153012774138593302) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 7969885243834116915238) (lf 4764803079)) (node (lf 11611234443) (lf 138549740404776) (lf 11611234443) (lf 11611234443)) (node (lf 101553901350691461298487368) (lf 85221278613512) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419363565) (lf 1153003977105915912) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552966797) (lf 8855148809891132719132) (lf 1098997064119550032) (lf 112711552966797)) (node (lf 12282405043) (lf 7896107279136445759534) (lf 12282405043) (lf 12282405043)) (node (lf 119311441764553) (lf 140747891392526) (lf 119311441764553) (lf 119311441764553)) (node (lf 210015244632126) (lf 972854491231944716) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 819742003734659206) (lf 1134992876326469660) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056371) (lf 9371846809433940754486) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 1130538757407031332) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 9076861011850404134926) (lf 3326247) (lf 3326247))) (node (node (lf 99517413499013) (lf 9298239963929923944478) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 1080976068271784012) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792478797) (lf 134150821412944) (lf 68726792478797) (lf 68726792478797)) (node (lf 3482023) (lf 1098960780235767830) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 105558351306816) (lf 108857020432432) (lf 13356032135)) (node (lf 130303739125925) (lf 9371756731943835041836) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771155) (lf 698136016963354636) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 891787497708060680) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 7379472334386467536924) (lf 8781713147352444665944) (lf 96217938911367)) (node (lf 134702322458773) (lf 9371909855430677545006) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131)) (node (lf 141304358904033) (lf 6051198666989325418510) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1261056275651919880) (lf 9298239962830412316700) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12685058205) (lf 123157516910646) (lf 12685058205) (lf 12685058205)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 1098959680723877908) (lf 3375425) (lf 3375425))) (node (node (lf 96218610196615) (lf 7379481348182792060968) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 1144030862041055310) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507057823917) (lf 1130533264412213352) (lf 132507057823917) (lf 132507057823917)) (node (lf 3441023) (lf 747687701318516772) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138823) (lf 954849988058832926) (lf 8707755005684329529380) (lf 1138823)) (node (lf 26940786663433) (lf 8265042157312772997160) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 138552693194836) (lf 15772262603) (lf 15772262603)) (node (lf 110621361578709332567834670) (lf 1130538762775740532) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13624270987) (lf 116553870327875) (lf 1071986461069115440) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 11543363628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653084887) (lf 1062934733606715404) (lf 135804653084887) (lf 135804653084887)) (node (lf 69826975031351) (lf 1153040260990173192) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5704491029) (lf 7084369465202851627036) (lf 5704491029) (lf 5704491029)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321433) (lf 1130531059885998102) (lf 15101321433) (lf 15101321433)) (node (lf 3482023) (lf 9076536752677232869390) (lf 3482023) (lf 3482023))) (node (node (lf 15100797085) (lf 98966650126366) (lf 15100797085) (lf 15100797085)) (node (lf 12819292335) (lf 116561118134336) (lf 12819292335) (lf 12819292335)) (node (lf 13282160193960349040712) (lf 135250333057072) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359063) (lf 1153051256911921172) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 900814494413422636) (lf 8781695104366632828964) (lf 11074084997)) (node (lf 128104447402149) (lf 8855392010868080934952) (lf 128104447402149) (lf 128104447402149)) (node (lf 1504262754050629702) (lf 1130481580922486792) (lf 1504262754050629702) (lf 1504262754050629702)) (node (lf 62129856946281) (lf 666607514862911496) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049483) (lf 16107044931) (lf 1153040265150922822) (lf 95118293049483)) (node (lf 62125695688749) (lf 8855256906177794457646) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061472918) (lf 891797947900542990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 7969669056758351577100) (lf 2072827) (lf 2072827))) (node (node (lf 2080563219) (lf 918820091125661724) (lf 2080563219) (lf 2080563219)) (node (lf 1414164371881738282) (lf 9298239976024551850036) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1990887) (lf 137999715794980) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 9076689875064563744782) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 1080950779504345118) (lf 1466531) (lf 1466531)) (node (lf 15369674953) (lf 963880277192065096) (lf 15369674953) (lf 15369674953)) (node (lf 1049465172316979368) (lf 1107994370387132486) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3228009) (lf 1044917583901753366) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617434119) (lf 918833285130903604) (lf 1044926379995037734) (lf 2617434119)) (node (lf 15771984011) (lf 7527055302971760164908) (lf 15771984011) (lf 15771984011)) (node (lf 12396716473473078771784) (lf 1044920334828765192) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507124990184) (lf 7969732104954111623176) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 43433863667727) (lf 6420223628153316507676) (lf 1071984262045827152) (lf 43433863667727)) (node (lf 16308953267) (lf 8265060175009817395246) (lf 16308953267) (lf 16308953267)) (node (lf 123159866687700) (lf 1130493676355878932) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304358887647) (lf 7969885229540465754124) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 963870386419851398) (lf 116558702215196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 9298077847537477845046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638241445) (lf 137999849750566) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 7969669061156398088212) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113757855906) (lf 9372080983420424912926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 116561923440716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 17181139024) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342709) (lf 8781623039076013375510) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4899020805) (lf 1080969471201927232) (lf 1071965570347876400) (lf 4899020805)) (node (lf 130303739076749) (lf 7527136367765052981292) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449557) (lf 698140415009931276) (lf 16443449557) (lf 16443449557)) (node (lf 13724904574675183108148) (lf 1071931485487235080) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1171593) (lf 7895981168451274506268) (lf 1153055659521900632) (lf 1171593)) (node (lf 1098977826827436180) (lf 131953073193006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1024097) (lf 1130534358286712852) (lf 1024097) (lf 1024097)) (node (lf 141304224686273) (lf 6051207674188580175886) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1269899) (lf 9372080982320913285148) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 9298239977124063477814) (lf 16980091037) (lf 16980091037)) (node (lf 7986798631) (lf 140748629696550) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 9002902902068126203924) (lf 3522881) (lf 3522881))) (node (node (lf 127004935774343) (lf 95668786282536) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259986953) (lf 1080987063388209230) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127590605) (lf 1130537662458789992) (lf 139104127590605) (lf 139104127590605)) (node (lf 98966985793588) (lf 8560036937906308562980) (lf 98966985793588) (lf 98966985793588))))) (node (node (node (node (lf 1335435) (lf 783718705078321192) (lf 1153030367264423972) (lf 1335435)) (node (lf 57727112241161) (lf 9371846801737359360040) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 630578719991365640) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 24740957888523) (lf 639043) (lf 140753863868464) (lf 24740957888523)) (node (lf 105015105872015) (lf 9298113870836938735660) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 1130537656284774412) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421687) (lf 8781713103371979554824) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670547) (lf 100066027552796) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986125593821334) (lf 12080234548) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 843877) (lf 1130537656955863062) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 7969741115451901263886) (lf 3227913) (lf 3227913))) (node (node (lf 1581213) (lf 8855256897381701435422) (lf 1581213) (lf 1581213)) (node (lf 17114325167) (lf 117660629778496) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960348811304) (lf 108862053679174) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3539287) (lf 738672807629848598) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1155205) (lf 1080958479508570156) (lf 9076861023945032040484) (lf 1155205)) (node (lf 127554691580068) (lf 8855401018067335692328) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535523156041) (lf 738675560167014408) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 8707529810309797806088) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11610988677) (lf 17046683715) (lf 9076861042636729712710) (lf 11610988677)) (node (lf 35737416605737) (lf 7822284274044454305838) (lf 35737416605737) (lf 35737416605737)) (node (lf 5973401685) (lf 972862741193359374) (lf 5973401685) (lf 5973401685)) (node (lf 141304224719085) (lf 7305649320498383061004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 47832447049751) (lf 112160655638556) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 864791189248278582) (lf 1548443) (lf 1548443)) (node (lf 1990819) (lf 1130531060825522212) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 1071934784022380558) (lf 3195173) (lf 3195173))) (node (node (lf 88255274414894044227608610) (lf 116558836432926) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14295867525) (lf 117661166649416) (lf 14295867525) (lf 14295867525)) (node (lf 7449976939) (lf 118757658394704) (lf 7449976939) (lf 7449976939)) (node (lf 3195245) (lf 891795194960723990) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10134560903) (lf 1080962874132160564) (lf 8707836071577133973542) (lf 10134560903)) (node (lf 26941055082509) (lf 8855220876281263800364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 1153011673687425032) (lf 1990771) (lf 1990771))) (node (node (lf 9961593105864873598986) (lf 756690504540028956) (lf 140753326932048) (lf 9961593105864873598986)) (node (lf 7852171301) (lf 963865983540903982) (lf 7852171301) (lf 7852171301)) (node (lf 1827027) (lf 137998641790996) (lf 1827027) (lf 1827027)) (node (lf 9445881521099734106334) (lf 1062926485121794060) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5972877333) (lf 8855401011470265925660) (lf 5972877333) (lf 5972877333)) (node (lf 8389140541) (lf 12214452278) (lf 8389140541) (lf 8389140541)) (node (lf 2007269) (lf 137999850012710) (lf 2007269) (lf 2007269)) (node (lf 3211569) (lf 738671705970737172) (lf 3211569) (lf 3211569))) (node (node (lf 1368103) (lf 7527046293573482151976) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 131955086458956) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091627) (lf 1062968269717995608) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342711) (lf 9076843001849941131286) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13490004103) (lf 1135012667535679552) (lf 127550328799280) (lf 13490004103)) (node (lf 1062952877763674252) (lf 105564659515436) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1098997070630109332) (lf 747682759690207244) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104664461525) (lf 8560181037701221892104) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1543675923) (lf 9297933718055750565916) (lf 1153051262549065832) (lf 1543675923)) (node (lf 7986470967) (lf 7379517383576880857140) (lf 7986470967) (lf 7986470967)) (node (lf 1024077) (lf 738675561106538518) (lf 1024077) (lf 1024077)) (node (lf 1157564759124345024) (lf 7969669057857863204878) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 12684861589) (lf 7527028273677414498334) (lf 12684861589) (lf 12684861589)) (node (lf 4362592287) (lf 8265042170506912530496) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 10402529328) (lf 15638257863) (lf 15638257863)) (node (lf 3227975) (lf 1062930883168305172) (lf 3227975) (lf 3227975))) (node (node (lf 127005875298439) (lf 98967321215016) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745161) (lf 1135039055815114830) (lf 57730333745161) (lf 57730333745161)) (node (lf 9298240007368016167116) (lf 1071986464089030764) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 864780749122306076) (lf 1153012775078117412) (lf 864780749122306076) (lf 864780749122306076)))))) (node (node (node (node (node (lf 90117) (lf 1008892084880957468) (lf 1071946878650023972) (lf 90117)) (node (lf 8486322024707295297670) (lf 864783492666884136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 117661971955796) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574767) (lf 1130538762238869612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 900812293645844612) (lf 13423108168) (lf 1062968266563715120) (lf 900812293645844612)) (node (lf 26941189316623) (lf 109962706092076) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 1062924286098538504) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161207443) (lf 95667980976156) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9297978767246163886132) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101321375) (lf 137998776008726) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 7305649321597894688782) (lf 3162371) (lf 3162371))) (node (node (lf 157234323775502) (lf 7527046288075924013086) (lf 157234323775502) (lf 157234323775502)) (node (lf 4228243487) (lf 963875879145553984) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 138004279394352) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 8781623037976501747732) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409359877) (lf 1080956280485314600) (lf 1098968476817162276) (lf 1409359877)) (node (lf 7046766629) (lf 9371864816135868874792) (lf 7046766629) (lf 7046766629)) (node (lf 130305886871693) (lf 138553498501216) (lf 130305886871693) (lf 130305886871693)) (node (lf 1144046262788374758) (lf 6124958618387998687240) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9887797112474035109892) (lf 1135023662652096579) (lf 1071965570347958342) (lf 9887797112474035109892)) (node (lf 1071961176664260774) (lf 9298239971626505338924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122609976533143) (lf 1130485979371716622) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805189939383) (lf 1153055654153191432) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136283269) (lf 8265006121918684200988) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362526761) (lf 116560312827956) (lf 4362526761) (lf 4362526761)) (node (lf 942115) (lf 747687708499165220) (lf 942115) (lf 942115)) (node (lf 3293453) (lf 1044913185855242254) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 900806792127774750) (lf 1335331) (lf 1335331)) (node (lf 17248559295) (lf 131954281152576) (lf 17248559295) (lf 17248559295)) (node (lf 132506789388489) (lf 1130531063107223622) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490145) (lf 7305658333195195957270) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1006706695) (lf 95668451000366) (lf 1071947978161651750) (lf 1006706695)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 137997836484616) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 675614716265152520) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95118293049477) (lf 7822131141761518780444) (lf 1044953867785797712) (lf 95118293049477)) (node (lf 11216124835161333678120) (lf 9298023799943902789678) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6510288969) (lf 1130534357884059662) (lf 6510288969) (lf 6510288969)) (node (lf 1139548161054703804) (lf 1153011673955860492) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 118208171532423) (lf 1008892084881047580) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 900819986267308086) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 1098968479434702884) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 9076770939857856561166) (lf 3227943) (lf 3227943))) (node (node (lf 99517145063557) (lf 123155906297886) (lf 99517145063557) (lf 99517145063557)) (node (lf 125358554284164) (lf 138551887888456) (lf 125358554284164) (lf 125358554284164)) (node (lf 16040943787) (lf 138004547862608) (lf 16040943787) (lf 16040943787)) (node (lf 3342703) (lf 1044917583902015510) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 1153049059096592422) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 8855247897879028072492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 8707610875103090622472) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 9371702679952213475356) (lf 8781695132953935151192) (lf 11745222791)) (node (lf 134702322573461) (lf 116559910174766) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056403) (lf 972862741596012564) (lf 2056403) (lf 2056403)) (node (lf 141304359002353) (lf 8707908114877520871436) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 5972860937) (lf 123155772080156) (lf 5972860937) (lf 5972860937)) (node (lf 12953559197) (lf 117659958689846) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 1062940781927301158) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 747678907372978196) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 6641611585233067819048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200121478) (lf 1080980466318344270) (lf 126458200121478) (lf 126458200121478)) (node (lf 130307900154029) (lf 1130538760896692312) (lf 130307900154029) (lf 130307900154029)) (node (lf 3359103) (lf 1153052356557783062) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 1134992876326379548) (lf 891802891542118436) (lf 1138821)) (node (lf 22542605918217) (lf 9371810772940340330536) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 9371954912317672259668) (lf 15638012041) (lf 15638012041)) (node (lf 69826438291535) (lf 1130538762373087342) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476770955) (lf 963882476215304259) (lf 1062977062656868400) (lf 11476770955)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 1130522263121756172) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041811574325428) (lf 8560262102494514708488) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1946329107) (lf 7896017197248293535772) (lf 1946329107) (lf 1946329107)) (node (lf 105015642742935) (lf 7896107282434980642868) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621446814) (lf 137998776270870) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3293443) (lf 8707601871202370748430) (lf 3293443) (lf 3293443))) (node (node (lf 12819095695) (lf 7895990176750040891422) (lf 12819095695) (lf 12819095695)) (node (lf 12953575599) (lf 1144019866924728384) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 138004682096688) (lf 1908841) (lf 1908841)) (node (lf 3211601) (lf 1153049057888632852) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 8707836070477622345764) (lf 2483200005)) (node (lf 57727649128457) (lf 11274928168) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523106831) (lf 139654889193596) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788341934) (lf 1152999579059339272) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10537246859) (lf 15033720928) (lf 8560262136579375169606) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 7379517380278345973806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1130494775464869902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 666609716033650700) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954862087049461892) (lf 900805692616146972) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 434217) (lf 123157382692916) (lf 434217) (lf 434217)) (node (lf 1990885) (lf 891802896575283236) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 891790796914212878) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 954849988058923038) (lf 1351843) (lf 1351843)) (node (lf 14295867593) (lf 139650862661696) (lf 14295867593) (lf 14295867593)) (node (lf 1080992019110461640) (lf 1130534361642156102) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195235) (lf 891795194289455126) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543626759) (lf 11677491246) (lf 8560181054193896308774) (lf 1543626759)) (node (lf 15772000427) (lf 139649252048936) (lf 15772000427) (lf 15772000427)) (node (lf 12396644407632502292552) (lf 137997836746760) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 141303419363561) (lf 6125057697579801018376) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7527046286980775231620) (lf 86871887822876) (lf 1108004263508508752) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 8855337970971087274030) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 140754333843470) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884563640382) (lf 1098955282677366796) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963857191810515078) (lf 1144000075715428380) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1400987) (lf 918834384776822838) (lf 1400987) (lf 1400987)) (node (lf 15906709733) (lf 140748495478820) (lf 15906709733) (lf 15906709733)) (node (lf 3375405) (lf 1153052356020912142) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 9372026940224896368670) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 13690847308) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129722662989) (lf 138005084799056) (lf 62129722662989) (lf 62129722662989)) (node (lf 3178869) (lf 1107967979624726550) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7305658333200028598407) (lf 954868679756505152) (lf 972886377069330480) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 7527091331768779194412) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443416787) (lf 1130481581190922252) (lf 16443416787) (lf 16443416787)) (node (lf 68727329415253) (lf 74772159791112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 783713206178758790) (lf 7527046286976412385308) (lf 9076861052532334362712) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 8855446057362144362542) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1126021966727823514) (lf 1062934734143586324) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 141304358904001) (lf 666610815545278478) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1286299) (lf 9372026939125384740892) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 9298167919530025418806) (lf 16980091061) (lf 16980091061)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 140747420860436) (lf 3408193) (lf 3408193))) (node (node (lf 127005338443943) (lf 783718699374067752) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 1080981565829988430) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091597) (lf 1071984265065775208) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473791) (lf 7305658340891777351716) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 8781541981979301953572) (lf 1204359)) (node (lf 57727649128487) (lf 8855337967672552390696) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 139652204838996) (lf 13758980235) (lf 13758980235)) (node (lf 110620845065368920025317422) (lf 140753864188020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13624500363) (lf 117653516173347) (lf 1108015258624950320) (lf 13624500363)) (node (lf 96218744414351) (lf 7896161321232462676012) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110881943) (lf 1130533258238197772) (lf 122610110881943) (lf 122610110881943)) (node (lf 13798732086116386390102) (lf 8707908112678497615880) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5704687637) (lf 7527091322972686172188) (lf 5704687637) (lf 5704687637)) (node (lf 855784546461073558) (lf 954862082686828596) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248821471) (lf 1062934734277804054) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 1153011674090078222) (lf 3547567) (lf 3547567))) (node (node (lf 1581215) (lf 9297969747952281223198) (lf 1581215) (lf 1581215)) (node (lf 12819292319) (lf 9298113881832055013440) (lf 12819292319) (lf 12819292319)) (node (lf 13282160193960349040680) (lf 138005219033136) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424599) (lf 6125057705276382412822) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122437) (lf 918828892922937388) (lf 9003056033251550101540) (lf 1122437)) (node (lf 128104447402121) (lf 116559507521576) (lf 128104447402121) (lf 128104447402121)) (node (lf 1504246261309030414) (lf 698139315229851656) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 62129856946257) (lf 7305577260705321746440) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112710479093899) (lf 16912769148) (lf 8781695123058330501190) (lf 112710479093899)) (node (lf 35737416622121) (lf 100067235512366) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 1130512367651176462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 1153003977374351372) (lf 2089211) (lf 2089211))) (node (node (lf 3691241495) (lf 7896125283639350624284) (lf 3691241495) (lf 3691241495)) (node (lf 1564861) (lf 9372026952319524274228) (lf 1564861) (lf 1564861)) (node (lf 1892515) (lf 972867689868099620) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 1153030365788028942) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 10603839518) (lf 1351717) (lf 1351717)) (node (lf 14295834757) (lf 1008916274136858696) (lf 14295834757) (lf 14295834757)) (node (lf 1080992019110232232) (lf 1130538759688732742) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260777) (lf 1071939182068629526) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4764917767) (lf 98961281540148) (lf 1071947978161913894) (lf 4764917767)) (node (lf 8633859947400709554314) (lf 783720898397323308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078755400) (lf 1130531058946473992) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140753663541484) (lf 8560027915313891016712) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9961448981879698046982) (lf 6641584557038233780252) (lf 140753058463824) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 112161863598126) (lf 16308920467) (lf 16308920467)) (node (lf 119311374647496) (lf 747682760227078164) (lf 119311374647496) (lf 119311374647496)) (node (lf 141304358887615) (lf 8707754992490189996044) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7896026205551422750854) (lf 9298113862040845713436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 954863182198456374) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 891803996086911014) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 8707538824106122330132) (lf 3506479) (lf 3506479))) (node (node (lf 8412490009117514285188) (lf 6420241649148895789096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 117661435084876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792233005) (lf 17181925456) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162487) (lf 1153040261929697302) (lf 3162487) (lf 3162487)))) (node (node (node (lf 4899282953) (lf 12886237248) (lf 1107994367903711280) (lf 4899282953)) (node (lf 846771849111306380) (lf 7896071249239915102252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564368533) (lf 1130485979237498892) (lf 14564368533) (lf 14564368533)) (node (lf 139104664576213) (lf 140746615554056) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1155209) (lf 8264916049926136627228) (lf 1153056759033544792) (lf 1155209)) (node (lf 9002857884217955877012) (lf 9298239972726016966702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794653) (lf 1130537656821645332) (lf 794653) (lf 794653)) (node (lf 141304224555201) (lf 675618012652552206) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1286173) (lf 6420223629252828135454) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 138550679928886) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6912794663) (lf 140754334040102) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 1153030366190682132) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 9371729708147047514152) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333810761) (lf 15033172046) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104127590573) (lf 1108013062084804712) (lf 139104127590573) (lf 139104127590573)) (node (lf 711654507528044572) (lf 8707610890496253411364) (lf 711654507528044572) (lf 711654507528044572))))) (node (node (node (node (lf 1335443) (lf 810740302842593320) (lf 972867685371740196) (lf 1335443)) (node (lf 3288670245) (lf 8265060171711282511912) (lf 3288670245) (lf 3288670245)) (node (lf 59928820162573) (lf 138552827412566) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 7969624018563054534664) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143932939) (lf 963886874261880899) (lf 140753998102576) (lf 42333143932939)) (node (lf 131404458746023) (lf 117659287601196) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116164807) (lf 1107970729880502284) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805995245751) (lf 9003074032256896827400) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117110136283283) (lf 9297978754052024352796) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 1135006070466002996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 876645) (lf 1107970730551590934) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 8560036925811680657422) (lf 3293449) (lf 3293449))) (node (node (lf 1843357) (lf 100066161770526) (lf 1843357) (lf 1843357)) (node (lf 17114325151) (lf 9298122889031309770816) (lf 17114325151) (lf 17114325151)) (node (lf 13282160193960214593576) (lf 138001997496390) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277145) (lf 7969732112650693017622) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074183301) (lf 11544059948) (lf 891803990382477350) (lf 11074183301)) (node (lf 1044928033423917192) (lf 117659019165736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412365) (lf 1130493675550572552) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 8781316786604770230280) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13758472325) (lf 6198817663272125448220) (lf 1153051260267364422) (lf 13758472325)) (node (lf 62125695672361) (lf 7896071250339426730030) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288983) (lf 1044920335231418382) (lf 6510288983) (lf 6510288983)) (node (lf 1153060609606975724) (lf 738667310071709708) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 100615985488019) (lf 9298077833243826683932) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 7896071254737473241142) (lf 2056381) (lf 2056381)) (node (lf 1089999768121016482) (lf 1062939682415673380) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3227941) (lf 140747018469390) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 9298113863140357341214) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369609349) (lf 9298122893429356281928) (lf 15369609349) (lf 15369609349)) (node (lf 16040960235) (lf 138003205521488) (lf 16040960235) (lf 16040960235)) (node (lf 3244397) (lf 7969885235038023893014) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 8781623047872106397734) (lf 11208302727)) (node (lf 59926672416805) (lf 95669054717996) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 747672308155727880) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961593105864873598982) (lf 7822176177757792567324) (lf 140753461166160) (lf 9961593105864873598982)) (node (lf 7852171285) (lf 1008901980485697582) (lf 7852171285) (lf 7852171285)) (node (lf 1827019) (lf 891797948303196180) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106302) (lf 140746884251660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 188425) (lf 117658213859356) (lf 188425) (lf 188425)) (node (lf 4094074925) (lf 116560447045686) (lf 4094074925) (lf 4094074925)) (node (lf 16443547813) (lf 972868789379727398) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 7305649324896429572116) (lf 3244337) (lf 3244337))) (node (node (lf 30239724199943) (lf 774711500119310376) (lf 30239724199943) (lf 30239724199943)) (node (lf 126458200129735) (lf 138552156323916) (lf 126458200129735) (lf 126458200129735)) (node (lf 132507057873101) (lf 1130533263338471512) (lf 132507057873101) (lf 132507057873101)) (node (lf 3449251) (lf 1153049058022850582) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261111943) (lf 109962102161480) (lf 129749620490288) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 8707754990291166740488) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 7084333436405832597532) (lf 1153052362060709992) (lf 10134659219)) (node (lf 3691307031) (lf 7896026217641687826484) (lf 3691307031) (lf 3691307031)) (node (lf 630813) (lf 1130493676490096662) (lf 630813) (lf 630813)) (node (lf 1157564759124213952) (lf 9076473702282449567758) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12684861581) (lf 7895963155152276619294) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 8855337980866691924032) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 16844980272) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 1071938082557263892) (lf 3260743) (lf 3260743))) (node (node (lf 6715398561535624495238) (lf 9297969753449839362088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270279) (lf 1144046255204073550) (lf 14564270279) (lf 14564270279)) (node (lf 9298240007368016167084) (lf 1130534364192292972) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 864776894858919964) (lf 891802890870849572) (lf 864776894858919964) (lf 864776894858919964)))))) (node (node (node (node (node (lf 90119) (lf 10940022812) (lf 1098968476816900132) (lf 90119)) (node (lf 1384489) (lf 7896071247040891846696) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 9298122900026426048596) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856700463) (lf 140753327317100) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1138699) (lf 13422362691) (lf 1071975465952673840) (lf 1138699)) (node (lf 61026184060967) (lf 9298059827641410191404) (lf 61026184060967) (lf 61026184060967)) (node (lf 1540279456911376406) (lf 85221547048972) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 1135041812513849524) (lf 1071931485487497224) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14161436819) (lf 9297942725255005323292) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 8265006135112823734324) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587351) (lf 891797948437413910) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 738668409583337486) (lf 3187075) (lf 3187075))) (node (node (lf 10671546511) (lf 8855211861385427648542) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 1080969471202017344) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 129752774836272) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 1153040261795479572) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483101701) (lf 11275624488) (lf 1107975676206120996) (lf 2483101701)) (node (lf 57727112224777) (lf 963862685006020648) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480269) (lf 139653010145376) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762366017710) (lf 639585919246123016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9887797121270128132100) (lf 1144030862041055299) (lf 1098987168514834502) (lf 9887797121270128132100)) (node (lf 1071952929991475342) (lf 138550008840236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804653068439) (lf 738675560569667598) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050111280365782) (lf 1153056753664835592) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 810733704834072708) (lf 8855301932278463594524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532535) (lf 9298113875234985246772) (lf 532535) (lf 532535)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 1071934784022118414) (lf 3162383) (lf 3162383))) (node (node (lf 303139) (lf 109961766567966) (lf 303139) (lf 303139)) (node (lf 17248559293) (lf 9298239982621621616704) (lf 17248559293) (lf 17248559293)) (node (lf 132506789388457) (lf 1062958374113345606) (lf 132506789388457) (lf 132506789388457)) (node (lf 3514795) (lf 747680006884605974) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 954858784151855150) (lf 140748628820006) (lf 1543577607)) (node (lf 3154485291) (lf 9298239969427482083368) (lf 3154485291) (lf 3154485291)) (node (lf 62127843418185) (lf 891797947497889800) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 7969669054559328321544) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112710479093893) (lf 7895918118056491204636) (lf 1062968266563715152) (lf 112710479093893)) (node (lf 11216124835161333661736) (lf 9371810776238875213870) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12691792317210438565960) (lf 1107970730014720014) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089087) (lf 891789696731316236) (lf 2089087) (lf 2089087))) (node (node (lf 118209782210711) (lf 1080949679992717340) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 8855337975369133785142) (lf 1466539) (lf 1466539)) (node (lf 7852630117) (lf 1130537657895387172) (lf 7852630117) (lf 7852630117)) (node (lf 3260711) (lf 1153040261392826382) (lf 3260711) (lf 3260711))) (node (node (lf 125906229469349) (lf 9371954882630858309662) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358554316932) (lf 139651399532616) (lf 125358554316932) (lf 125358554316932)) (node (lf 9224444023324234301610) (lf 130852286480464) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375473) (lf 1062931982679932950) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208417415) (lf 918839888039215168) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 98967589650476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 64327403610133) (lf 140747891343368) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 8781397851398063046664) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745353871) (lf 6641602571436743295004) (lf 9076843038133824847960) (lf 11745353871)) (node (lf 103915996881045) (lf 8855401021365870575662) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728667) (lf 1130522263658627092) (lf 1728667) (lf 1728667)) (node (lf 141304359002337) (lf 1153049057351761932) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 729109) (lf 9371954881531346681884) (lf 729109) (lf 729109)) (node (lf 16980123837) (lf 9298122883533751631926) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567)) (node (lf 3473723) (lf 81369229557780) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952352403462) (lf 6715398561528040243240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 14227767374) (lf 1646665) (lf 1646665)) (node (lf 139104396091621) (lf 140754334449752) (lf 139104396091621) (lf 139104396091621)) (node (lf 3383707) (lf 1153055655092715542) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 810734798842003486) (lf 7969885242734605287460) (lf 1204357)) (node (lf 57727112241189) (lf 900812289685913640) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 131955623329876) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438291503) (lf 140753461534830) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13624254603) (lf 13690830915) (lf 1071984262045827120) (lf 13624254603)) (node (lf 34637770711055) (lf 963864884029276204) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748119) (lf 1044920335097200652) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 8707836055084459556872) (lf 2023543) (lf 2023543))) (node (node (lf 1946329093) (lf 98966515908636) (lf 1946329093) (lf 1946329093)) (node (lf 135802505322663) (lf 109963242962996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1130522263792844822) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8781388847497343172622) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140077751713934) (lf 8855220868584682405918) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 7896161332227578953792) (lf 12953575583) (lf 12953575583)) (node (lf 62129454227529) (lf 134150821412912) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244369) (lf 9003074038853966594068) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 810742495423397932) (lf 1153040262869221412) (lf 9463472261)) (node (lf 7046766601) (lf 1134999473396236328) (lf 7046766601) (lf 7046766601)) (node (lf 61028331806735) (lf 698134917183275016) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983726) (lf 5534689829625983565832) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11610988683) (lf 15033172035) (lf 8707836089169320017990) (lf 11610988683)) (node (lf 26941189365801) (lf 819750794927980590) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571222) (lf 85221681004558) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050110474928310) (lf 6051207673089068548108) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 954862087519248516) (lf 109961632350236) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 532521) (lf 9371954894725486215220) (lf 532521) (lf 532521)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 7969885230639977381902) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 963857187447881758) (lf 1368227) (lf 1368227)) (node (lf 15369609417) (lf 9372081002112122585152) (lf 15369609417) (lf 15369609417)) (node (lf 1080992019110461608) (lf 1098987171132375110) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178857) (lf 82468741185558) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617368583) (lf 819754099167117364) (lf 1153030367398641702) (lf 2617368583)) (node (lf 11745452171) (lf 9372080988917983051816) (lf 11745452171) (lf 11745452171)) (node (lf 12396716465226540220488) (lf 972862740790706184) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419347177) (lf 738665108900970504) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1171471) (lf 9297870667660967264284) (lf 140751984590928) (lf 1171471)) (node (lf 16308936883) (lf 109962840309806) (lf 16308936883) (lf 16308936883)) (node (lf 123709622493385) (lf 1130485979774369812) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304358953199) (lf 140746883989516) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870386419851410) (lf 7896161312436369653788) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056363) (lf 8265060179407863906358) (lf 2056363) (lf 2056363)) (node (lf 16443580645) (lf 140754334023716) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 675621311187435540) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565637) (lf 138549069316126) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 1144026463994495052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930637) (lf 135250333057104) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195253) (lf 140747555340310) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1122313) (lf 963875879145463872) (lf 1044943972181000240) (lf 1122313)) (node (lf 103915460010125) (lf 8855256905078282829868) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916693) (lf 698139315498287116) (lf 14295916693) (lf 14295916693)) (node (lf 68727329415221) (lf 972852292208689160) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597722761) (lf 774704903049543708) (lf 1153051261475323992) (lf 9597722761)) (node (lf 1098981675319574692) (lf 123156980039726) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794709) (lf 1130533258775068692) (lf 794709) (lf 794709)) (node (lf 141304358772929) (lf 9002677718788222386190) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1302683) (lf 138548935098396) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 9371954895824997842998) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 1107976778201088038) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 891794095449096212) (lf 3473729) (lf 3473729))) (node (node (lf 100616656707719) (lf 7895990182247599030312) (lf 100616656707719) (lf 100616656707719)) (node (lf 57730333745223) (lf 14362001486) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091565) (lf 1130534363923857512) (lf 139104396091565) (lf 139104396091565)) (node (lf 3506559) (lf 747687703466000420) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 10603749406) (lf 9002902910864219226148) (lf 1335431)) (node (lf 2751782921) (lf 109962437656616) (lf 2751782921) (lf 2751782921)) (node (lf 15772246155) (lf 123159664394326) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735787) (lf 140754334679156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7453250302387237781643) (lf 131948912164931) (lf 140753326932016) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 8855392013067104190508) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415303) (lf 1071941932861472780) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798700558169410289718) (lf 8781695088973470040072) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 46732801187861) (lf 819740899323330588) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 1008905279020580916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821465) (lf 1071941933532561430) (lf 17248821465) (lf 17248821465)) (node (lf 3178761) (lf 747675606690611214) (lf 3178761) (lf 3178761))) (node (node (lf 1843359) (lf 819741998834958366) (lf 1843359) (lf 1843359)) (node (lf 17114325175) (lf 9371900858127027437632) (lf 17114325175) (lf 17114325175)) (node (lf 108807456308923179341512744) (lf 17181138992) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473751) (lf 738672805482364950) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10000375941) (lf 94568939372588) (lf 9076843009546522525732) (lf 10000375941)) (node (lf 128104447385737) (lf 9298113868637915480104) (lf 128104447385737) (lf 128104447385737)) (node (lf 1504262754050629646) (lf 698140414741495816) (lf 1504262754050629646) (lf 1504262754050629646)) (node (lf 62129856946225) (lf 666607517010395144) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552835723) (lf 16912449603) (lf 9076843028238220197958) (lf 112711552835723)) (node (lf 62125695688745) (lf 7379562416274619760686) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 85221681266702) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 6125057699778824273932) (lf 2056435) (lf 2056435))) (node (node (lf 5838725143) (lf 8265060165114212745244) (lf 5838725143) (lf 5838725143)) (node (lf 1548467) (lf 138550545711156) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 1130522264732368932) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 972855590743834638) (lf 3522847) (lf 3522847))) (node (node (lf 29140078370853) (lf 1144001175227056158) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576581) (lf 13422411848) (lf 15369576581) (lf 15369576581)) (node (lf 1080992018976014504) (lf 140750777180230) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3309929) (lf 1107967979624464406) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4765048839) (lf 954862082686738484) (lf 140748629082150) (lf 4765048839)) (node (lf 1417261) (lf 7895990184446622285868) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1062934733338279944) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541480) (lf 8707601867903835865096) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9961593097067773902854) (lf 7084306414808068325404) (lf 1071986461069115472) (lf 9961593097067773902854)) (node (lf 1482805) (lf 9371864819434403758126) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 1130494775867523092) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310388959) (lf 1153030365653811212) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1543675913) (lf 9371900838335818137628) (lf 1543675913) (lf 1543675913)) (node (lf 4362575917) (lf 963870381587415094) (lf 4362575917) (lf 4362575917)) (node (lf 1941733) (lf 1130512369261789222) (lf 1941733) (lf 1941733)) (node (lf 3522863) (lf 1153003977911222292) (lf 3522863) (lf 3522863))) (node (node (lf 8412526037914533249156) (lf 6641602578033813061672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 123158993305676) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016382146554406048989228) (lf 1044953871208480856) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3252619) (lf 8707908120375079010326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205152082650513412) (lf 12885450816) (lf 140750776483888) (lf 9740205152082650513412)) (node (lf 1062952877763674276) (lf 8265006130714777223212) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 738675560435449868) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 891787498379329544) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9530605704) (lf 8855211860285916020764) (lf 8781713156148537688168) (lf 9530605704)) (node (lf 1098981675319459988) (lf 138550143057966) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1024085) (lf 1130538756333289492) (lf 1024085) (lf 1024085)) (node (lf 141303419248833) (lf 7305586271203111387150) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 33537050976269) (lf 7084306415907579953182) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 108862053597232) (lf 16040927463) (lf 16040927463)) (node (lf 3162439) (lf 972858889278717972) (lf 3162439) (lf 3162439))) (node (node (lf 127005875364007) (lf 7379508369780556333096) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 1144037459110920270) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307497500845) (lf 1130538761970434152) (lf 130307497500845) (lf 130307497500845)) (node (lf 774708756574732316) (lf 8781397866791225835556) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 729663413244969092) (lf 900812295390167080) (lf 1044925280483409956) (lf 729663413244969092)) (node (lf 26940786647049) (lf 8855355982071061905448) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495254455284244492) (lf 139652339056726) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 140203907735727) (lf 8707493781512778776584) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42333143932933) (lf 1080980466318344259) (lf 972886377069412422) (lf 42333143932933)) (node (lf 131403384938639) (lf 123156845821996) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 1130538755796418572) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323415) (lf 9076861008551869251592) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626117) (lf 9371765730346996776988) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1144013269854961716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 1130538756467507222) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 1153012773601722382) (lf 3326217) (lf 3326217))) (node (node (lf 15101075613) (lf 7896071241543333707806) (lf 15101075613) (lf 15101075613)) (node (lf 9371810785588483047582) (lf 9371909865326282195008) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 132506789404873) (lf 972886381565771846) (lf 132506789404873) (lf 132506789404873)) (node (lf 3318163) (lf 8560027923010472411158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 11543273516) (lf 91264834207782) (lf 1220741)) (node (lf 1044928033423917192) (lf 8855446054063609479208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434573) (lf 747682759421771784) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695761) (lf 1153002877594271752) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11611119757) (lf 6346391615862070296604) (lf 1153052359779008582) (lf 11611119757)) (node (lf 62126769446957) (lf 8265006131814288850990) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401673) (lf 1130531059349127182) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345131196) (lf 7969732107153134878732) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532435) (lf 9371864809538799108124) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 8265006136212335362102) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 1130533259848810532) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 8560262105793049591822) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 8265105202209998159902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125358554317000) (lf 8855446071655795523656) (lf 125358554317000) (lf 125358554317000)) (node (lf 15906726091) (lf 127553751547984) (lf 15906726091) (lf 15906726091)) (node (lf 3162479) (lf 8560181045397803286550) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 1153040263003439142) (lf 13355786375)) (node (lf 59926672416781) (lf 7527082324569524437036) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 747672310303211528) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 7895963154052764991516) (lf 140753863868496) (lf 10671480971)) (node (lf 64324987297813) (lf 1080959575597367342) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056415) (lf 1130512368053829652) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 8560262104693537964044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5972877321) (lf 9298122869240100470812) (lf 5972877321) (lf 5972877321)) (node (lf 4094009373) (lf 9298113876334496874550) (lf 4094009373) (lf 4094009373)) (node (lf 1876133) (lf 1130522264866586662) (lf 1876133) (lf 1876133)) (node (lf 3309873) (lf 738671708118220820) (lf 3309873) (lf 3309873))) (node (node (lf 88858040197222780681601030) (lf 7895981175048344272936) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117661167575174) (lf 139651667968076) (lf 117661167575174) (lf 117661167575174)) (node (lf 132507057873069) (lf 1071975468972752984) (lf 132507057873069) (lf 132507057873069)) (node (lf 3187075) (lf 8781713111068560949270) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342520453) (lf 109956397858883) (lf 130849266335792) (lf 11342520453)) (node (lf 1062952877763625100) (lf 7822320301741961707564) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254343) (lf 85221546786828) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664330421) (lf 1153030365385375752) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013707411) (lf 783712102304301084) (lf 9076870070726705397868) (lf 12013707411)) (node (lf 7986405415) (lf 8264961099116549947444) (lf 7986405415) (lf 7986405415)) (node (lf 1024029) (lf 747682760361295894) (lf 1024029) (lf 1024029)) (node (lf 9482770506746634698944) (lf 1153003977508569102) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 846763051944411276) (lf 92369580261406) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 109964048269376) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 118757658394672) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 1098959680724140052) (lf 3293511) (lf 3293511))) (node (node (lf 8486322024707362447522) (lf 7379517376979811090472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638012103) (lf 16912449614) (lf 15638012103) (lf 15638012103)) (node (lf 8855504637150434525356) (lf 1099008061853302892) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 900805692213190684) (lf 90165322580004) (lf 900805692213190684) (lf 900805692213190684)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10469531676) (lf 1107975676205858852) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 105564391079976) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638143177) (lf 9371909876321398472788) (lf 15638143177) (lf 15638143177)) (node (lf 69826438324303) (lf 1099009161364930670) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1006739467) (lf 112155421147203) (lf 1108004263508508720) (lf 1006739467)) (node (lf 34637904994319) (lf 7822338316140471222316) (lf 34637904994319) (lf 34637904994319)) (node (lf 1540295949653041174) (lf 137998105182220) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 1103514964915290292) (lf 1107960283043332104) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 9371729701549977747484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 105565196386356) (lf 135801968418983) (lf 135801968418983)) (node (lf 14967038111) (lf 1130512368188047382) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 7969732108252646506510) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 94568603549726) (lf 12819095703) (lf 12819095703)) (node (lf 8523341855) (lf 12885540928) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 138004547862576) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 8707908119275567382548) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1409392645) (lf 11274838056) (lf 140748494864420) (lf 1409392645)) (node (lf 3288670217) (lf 1008898681950814248) (lf 3288670217) (lf 3288670217)) (node (lf 129756131049612) (lf 138554572243056) (lf 129756131049612) (lf 129756131049612)) (node (lf 1080995317913796782) (lf 8559928836122088685576) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887797121271134789642) (lf 14362001475) (lf 1107994367903793222) (lf 9887797121271134789642)) (node (lf 1071961176664260750) (lf 139649520484396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116066455) (lf 1130493675953225742) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365750) (lf 6051171644292049518604) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 954848892909928580) (lf 105563585773596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 450601) (lf 9371900851529957670964) (lf 450601) (lf 450601)) (node (lf 1892581) (lf 90170355744804) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 1107963581577953294) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 8265060166213724373022) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 9372026958916594040896) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108474212521) (lf 1130533262130511942) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539297) (lf 7969741119849947774998) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 1080959579020197934) (lf 891803991053746214) (lf 2617319431)) (node (lf 11745468587) (lf 9372026945722454507560) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 1130512367248523272) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 8707538817509052563464) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112711552835717) (lf 8264852999531353325596) (lf 1071975465952673872) (lf 112711552835717)) (node (lf 3691421747) (lf 900815588220796974) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 1130538755930636302) (lf 123709622509781) (lf 123709622509781)) (node (lf 210015244697662) (lf 76971183046668) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118209782145159) (lf 10469621788) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 109963377180726) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 1107975678689460260) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 1153049057485979662) (lf 3309863) (lf 3309863))) (node (node (lf 125905424130181) (lf 131951999451166) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 1008918473160114252) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 138004682096720) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 1071939182068891670) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355901063) (lf 918839882200670272) (lf 1153052357631524902) (lf 13355901063)) (node (lf 95119232770189) (lf 9297969755648862617644) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564368595) (lf 140754333794312) (lf 14564368595) (lf 14564368595)) (node (lf 9224480056519836713138) (lf 1153012773199069192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938911371) (lf 7084324429206577840156) (lf 1153049062452035672) (lf 96217938911371)) (node (lf 134702859460773) (lf 117659421818926) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056395) (lf 1044920335634071572) (lf 2056395) (lf 2056395)) (node (lf 141304359002305) (lf 9076861010750892507148) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 729097) (lf 131951865233436) (lf 729097) (lf 729097)) (node (lf 12685058221) (lf 9371909859828724056118) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 972858889278455828) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 7084333443002902364200) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 1135023662652096590) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057823949) (lf 1062977065811017832) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408255) (lf 1153056754604359702) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 864777994370547742) (lf 8560181053094384680996) (lf 1335429)) (node (lf 3288670247) (lf 7896107275837910876200) (lf 3288670247) (lf 3288670247)) (node (lf 1044953874296258696) (lf 9298239993616737894484) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826438094895) (lf 140754334629998) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476787339) (lf 1135019267223158860) (lf 140753058463792) (lf 11476787339)) (node (lf 61026049777679) (lf 1080958476085739564) (lf 61026049777679) (lf 61026049777679)) (node (lf 122610110881991) (lf 1130531059214909452) (lf 122610110881991) (lf 122610110881991)) (node (lf 65428660084791) (lf 8781623031379431981064) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3557007381) (lf 9297969746852769595420) (lf 3557007381) (lf 3557007381)) (node (lf 135802505322647) (lf 9371846808334429126708) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556769360) (lf 1044920335768289302) (lf 193520556769360) (lf 193520556769360)) (node (lf 3449251) (lf 9002749776382260445198) (lf 3449251) (lf 3449251))) (node (node (lf 1302685) (lf 9371729702649489375262) (lf 1302685) (lf 1302685)) (node (lf 17114341567) (lf 8265096213702441074752) (lf 17114341567) (lf 17114341567)) (node (lf 57731139051561) (lf 138005084799024) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293521) (lf 9076861015148939018260) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000343173) (lf 864785697394393132) (lf 8707908128071660404772) (lf 10000343173)) (node (lf 92919941079177) (lf 8265096200508301541416) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 698136016694919176) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 6051198663690790535176) (lf 1974385) (lf 1974385))) (node (node (lf 13758472331) (lf 16107044899) (lf 8781623065464292442182) (lf 13758472331)) (node (lf 35737416622125) (lf 7896026214343152943150) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076770979996205891734) (lf 137998239137806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 675616915288408076) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237015) (lf 9371846795140289593372) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 131953475846196) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 90170356006948) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 8560181040999756775438) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 1008893184392675358) (lf 1400995) (lf 1400995)) (node (lf 13758963845) (lf 112163608428616) (lf 13758963845) (lf 13758963845)) (node (lf 8855486620552901755048) (lf 1130537660177088582) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3211625) (lf 972859988790083606) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764852231) (lf 864790095440904244) (lf 972868784883367974) (lf 4764852231)) (node (lf 15772016811) (lf 6641611587432091074604) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078771788) (lf 1130522262853320712) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1153054011731837160) (lf 738665111048454152) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 25840603750411) (lf 9371657643955939688476) (lf 1062977062656868432) (lf 25840603750411)) (node (lf 12282388627) (lf 918829986730311726) (lf 12282388627) (lf 12282388627)) (node (lf 1008925627905638600) (lf 738675560972320788) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304358953183) (lf 891789697402585100) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 963870385950048390) (lf 8855392004271011168284) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056347) (lf 112162400469046) (lf 2056347) (lf 2056347)) (node (lf 1908965) (lf 91269867372582) (lf 1908965) (lf 1908965)) (node (lf 3457325) (lf 675621313334919188) (lf 3457325) (lf 3457325))) (node (node (lf 125906229436549) (lf 139648580960286) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 8265096220299510841420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930605) (lf 138005219033168) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277173) (lf 8560262110191096102934) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4899020807) (lf 1008911876090257472) (lf 1062958370958917680) (lf 4899020807)) (node (lf 130304812884133) (lf 100067101294636) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704470319253) (lf 1130484879725854732) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329169461) (lf 1044909887320358920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1171597) (lf 7822194192156302082076) (lf 1153052360986968152) (lf 1171597)) (node (lf 1098981675319574676) (lf 9371954891426951331886) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794701) (lf 1071941933398343700) (lf 794701) (lf 794701)) (node (lf 141304224686305) (lf 1153002877996924942) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1269907) (lf 139648446742556) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 131953610063926) (lf 16980091053) (lf 16980091053)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 7969885233938512265236) (lf 3506497) (lf 3506497))) (node (node (lf 127005875314855) (lf 8855220874082240544808) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964745) (lf 1144031961552699470) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057627309) (lf 1099005862830047336) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539327) (lf 7969741127546529169444) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 774711505823563816) (lf 9076689887159191650340) (lf 1204363)) (node (lf 7046766631) (lf 9298059825442386935848) (lf 7046766631) (lf 7046766631)) (node (lf 128656552321162) (lf 131955757547606) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507192090799) (lf 140754334695542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 1335374) (lf 140753461166128) (lf 1155085)) (node (lf 131403384971407) (lf 116559775957036) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441649815) (lf 1130534357749841932) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310421719) (lf 1153049057083326472) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626131) (lf 8264961085922410414108) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161174) (lf 1080962874132250676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140752589668568) (lf 1130534358420930582) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211529) (lf 747675608838094862) (lf 3211529) (lf 3211529))) (node (node (lf 15101075615) (lf 8264961087021922041886) (lf 15101075615) (lf 15101075615)) (node (lf 12819226783) (lf 8855401031261475225664) (lf 12819226783) (lf 12819226783)) (node (lf 13282128667113555558440) (lf 17181925424) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490135) (lf 7305649325995941199894) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 954857689941966892) (lf 1153049058962374692) (lf 11074117765)) (node (lf 92919873962120) (lf 9371900844932887904296) (lf 92919873962120) (lf 92919873962120)) (node (lf 1504262753983447054) (lf 1130485978969063432) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 62129856913489) (lf 7969660047360073564168) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537246853) (lf 17046986878) (lf 1153049061244076102) (lf 10537246853)) (node (lf 62126769446959) (lf 864786791201767470) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287348821) (lf 137998239399950) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 738667307924226060) (lf 2056427) (lf 2056427))) (node (node (lf 5838921751) (lf 8855355975473992138780) (lf 5838921751) (lf 5838921751)) (node (lf 1548459) (lf 9372080995515052818484) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 1044925283906158628) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 1044913185855504398) (lf 3178789) (lf 3178789))) (node (node (lf 88253503491431971867082756) (lf 8855392005370522796062) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369674957) (lf 116561655005256) (lf 15369674957) (lf 15369674957)) (node (lf 1925227) (lf 140754334302278) (lf 1925227) (lf 1925227)) (node (lf 3342697) (lf 140747555078166) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9597689991) (lf 963869282075697204) (lf 8560262118987189125158) (lf 9597689991)) (node (lf 24741897609229) (lf 8264925065921484406828) (lf 24741897609229) (lf 24741897609229)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 140753663525096) (lf 8781388844198808289288) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9961593105863866925062) (lf 7527028272577902870556) (lf 1108015258624950352) (lf 9961593105863866925062)) (node (lf 3557072917) (lf 954858784151945262) (lf 3557072917) (lf 3557072917)) (node (lf 123159866671304) (lf 85222083657748) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310388927) (lf 972854491232206860) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 188437) (lf 8265105201110486532124) (lf 188437) (lf 188437)) (node (lf 4362575901) (lf 1008906378532208694) (lf 4362575901) (lf 4362575901)) (node (lf 15906676901) (lf 91269867634726) (lf 15906676901) (lf 15906676901)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801))) (node (node (lf 8412526040113556504708) (lf 7379472340983537303592) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 9371954907919625748556) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623227781164) (lf 1130531064315183192) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3277175) (lf 8781695096670051434518) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11342520455) (lf 1135012670153392192) (lf 118753162035248) (lf 11342520455)) (node (lf 1062944631225090188) (lf 8855301941074556616748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443416725) (lf 1130493675819008012) (lf 16443416725) (lf 16443416725)) (node (lf 134706483601589) (lf 7969885227341442498568) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1204243) (lf 94568469331996) (lf 9076861061328427384936) (lf 1204243)) (node (lf 1499191) (lf 139649654702126) (lf 1499191) (lf 1499191)) (node (lf 696349) (lf 140754333892628) (lf 696349) (lf 696349)) (node (lf 1157564759124345056) (lf 675618014800035854) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 10537312397) (lf 7379454321087469649950) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 900825483825446976) (lf 4362592303) (lf 4362592303)) (node (lf 16577798375) (lf 138001997414448) (lf 16577798375) (lf 16577798375)) (node (lf 3211591) (lf 1044916484390387732) (lf 3211591) (lf 3211591))) (node (node (lf 127005338427527) (lf 7822230227550390878248) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874249) (lf 16107044942) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127393965) (lf 140754334580840) (lf 139104127393965) (lf 139104127393965)) (node (lf 810737553593761820) (lf 9002758795676143108132) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1089541) (lf 92369916117032) (lf 1062939679261327396) (lf 1089541)) (node (lf 57727649128485) (lf 112161460944936) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480331) (lf 131956428636256) (lf 15906480331) (lf 15906480331)) (node (lf 140203773485231) (lf 1152998479547695112) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 14228414548) (lf 1044943972181082182) (lf 42334217805837)) (node (lf 131404458745999) (lf 9371954890327439704108) (lf 131404458745999) (lf 131404458745999)) (node (lf 135804116164759) (lf 140754333827084) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323383) (lf 1153051256106614792) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117108525670533) (lf 7527136358968959959068) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362526773) (lf 7896161325630509187124) (lf 4362526773) (lf 4362526773)) (node (lf 827459) (lf 140747891458070) (lf 827459) (lf 827459)) (node (lf 3195149) (lf 78070694674446) (lf 3195149) (lf 3195149))) (node (node (lf 1843393) (lf 8855301933377975222302) (lf 1843393) (lf 1843393)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 1130522267014070342) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375457) (lf 1153011674626949142) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1351813) (lf 819750800632234030) (lf 972868784883105830) (lf 1351813)) (node (lf 127554691580040) (lf 123156577386536) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412361) (lf 1130494775062216712) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695729) (lf 675614714117668872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758603405) (lf 7526983236581629083676) (lf 1153055658313941062) (lf 13758603405)) (node (lf 62126769446953) (lf 8855301942174068244526) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288981) (lf 1062934733740933134) (lf 6510288981) (lf 6510288981)) (node (lf 1153060609606975676) (lf 8560027917512914272268) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118209782145171) (lf 954848888547295260) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 8855301946572114755638) (lf 1564843) (lf 1564843)) (node (lf 7315726437) (lf 1071946881670430756) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 8707836058382994440206) (lf 3162407) (lf 3162407))) (node (node (lf 99517413531813) (lf 8855401012569777553438) (lf 99517413531813) (lf 99517413531813)) (node (lf 116561924391044) (lf 123158724870216) (lf 116561924391044) (lf 116561924391044)) (node (lf 15906726059) (lf 138004279394384) (lf 15906726059) (lf 15906726059)) (node (lf 3285391) (lf 1153030366324899862) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 864791194952532022) (lf 8707908129171172032550) (lf 10134610055)) (node (lf 33538124849165) (lf 810742496161595436) (lf 33538124849165) (lf 33538124849165)) (node (lf 16309182611) (lf 1130537656016338952) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 7969741112153366380552) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 92369446043676) (lf 140753998102608) (lf 11745222795)) (node (lf 99517816152213) (lf 11677581358) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826971) (lf 85222083919892) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 8707836057283482812428) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 729111) (lf 9371909845535072895004) (lf 729111) (lf 729111)) (node (lf 12953559221) (lf 8265105215404137693238) (lf 12953559221) (lf 12953559221)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8560027921910960783380) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120685952419553314) (lf 8855211866882985787432) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 126457260597382) (lf 963886874261880910) (lf 126457260597382) (lf 126457260597382)) (node (lf 139104127639757) (lf 1130534362850115672) (lf 139104127639757) (lf 139104127639757)) (node (lf 3219847) (lf 9076861016248450646038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490004101) (lf 1080973872671359048) (lf 17180524592) (lf 13490004101)) (node (lf 1433647) (lf 8265042159511796252716) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 137998104920076) (lf 48934106488855) (lf 48934106488855)) (node (lf 134705544077493) (lf 972852292208951304) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161191059) (lf 8264925057125391384604) (lf 1153052362329145452) (lf 14161191059)) (node (lf 7986405399) (lf 8855256909476329340980) (lf 7986405399) (lf 7986405399)) (node (lf 15101321431) (lf 1130494776001740822) (lf 15101321431) (lf 15101321431)) (node (lf 1157564758318907584) (lf 6125057700878335901710) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1302559) (lf 6641602572536254922782) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 112163071557696) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 138003205521456) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 1107966880113098772) (lf 3342663) (lf 3342663))) (node (node (lf 8486285992611741450374) (lf 7896026211044618059816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 17046683726) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 1130537662727225452) (lf 1957999) (lf 1957999)) (node (lf 954848888547205148) (lf 972867685371478052) (lf 954848888547205148) (lf 954848888547205148)))))))
set_option maxRecDepth 524288 in
private def p36568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7438d87df0ece1e743d5877f0e8e0f440f181e108f61a3c13f814d0a4a16dc2dc90210aea189c316864b0736142436e52738ae6069c02492831f324a1c38d92730f3a0bdc3a381e2a50f01d40aa801f250b3d74239854f2503101c1e152738aee15cc0d3871b24e61e749408ffca50715cc0d3804925060bdc0f1873f0fba1c5403a8161003e49047ae817708e646ba941c49902c2053c07d8f5ca5031d1c0f082852042192c813527f8506078293ec1e70c5149ee1d481a70ae6078c1e882f708f61aaa93cc27f01d549ce2b981a707521c5c38e871b0fbe1d9c3ce87ab0efe1d1c1e881e108f609fc93986aaa4ef402c2b981a720360124812926f0efa1dd43ce87dd0e8e1c540f1807505ee0c040b1801f24823e647ae817701f645548d7814f031211b425452758efa49840f052738a6a196431385250b724082938c177006a46ba937c3a90ade11f41e8526d8a2a13523dbc7b70e9149ae004855908e20f0a934c473024d499e92f84d0a4cb019c931c15b1f3149863ce8746a4bf1454813525d8a6a189292dc53f0b2d49662be86af092714d4316448d8926123427552578b2e49568df87aca4a70a140f052518d7217ec29a8680a49f059c80d524d8d4e187c29d44b187fe472a257c4af09b212c2925c06922b9492622a84aca48f19742ac853aa48b156423891cca4870c0491247b78ece1edc2c95241804a008475d523f8ade120c1e8523d8f3a1c6a91dc05901050c6e2c1805d07c10c6618c833d063548e62a685b0a36706948d95225834e489291bc27f0c5148d60d382fd042e078c8ee8598a467069c14181e12463034c917c743245b1f54393522b892e0f82914c00d00120522913c009029548962b3805103c50bd603183de85e30bd419a82f08f2f01a43cb4151892a0f6a0a6c151002605323e4c32d160d1a2e07d81248d0b1a2c29586848e9f1f243a752238aca165a910c55d03ad487e1888238a43b11b4275521b8cba1564341521987260e5c101521787220c4a90ac0fb0295484e22f84eaa4231d9c3db520f8aaa44f2906c5650ace411a0ddc1a5005209840dd520b8cba4802904c0fb0255481e09082ee8d5b1acc35886fa8d531aa429886aca40b41ec83e863120f1480e0d687e98b0a080a3edc38b229d1d7e3f487db0ebd48062be86cd0d4d47fe35386a5062212aa8fec4570ccd47ee3e68776a3f31ebc3e6c7df0f9947de0d782490039475e02491d6a3eb0bf40f151f3802a14ea8f8c573079f0ea41e751ef875201541e851ed85920d428f5c03d024d47a60d685810a75479e3158714a3cb01d439cc7390fbe1c5a8f1c7b10eb71f543ad51e18b2a477e0f091dd8c561eb23c7c79d0f1d476e3ee8756a3b346fc3c451d787520f3c8eac0750eea1f7438a51d387ee0fa462351d1848e0a828e7c2d719e5473620491cb80660f0a8e4c53b0d6a198c27551c7880e16aa8e2c5750b59470e1d483caa3831cdc8dfc7dd0ee946f617e89fca37706940dd51b98542189a8dbc5750b55197e35a865ea36b1c8439d465f8cbe13aa8d9c2d70a8600ac0de51b18cfa1afa8d7c0fb024d46b6284839b0dbd46ae35985050d421b728d4c37f026606028d3c38301a2060a1acc37706b11bb633c86730a751b06359838f0a021bb436e857d06ca1b048d2c5bb0259468e28086b30dda46861c786dea33f121c8cec70f0e5d04b635886bf0d8219742a9853a825304a4006812ca33700f41df4709800e1c24383519780ce465a8ccd10d0f3d1ca63ed8728a32f129c2c183e2a32b0e6437051938a9e0ef28c8c551046216ba8c7c6390ac216628c6c5430375462e1ca86daa31311ac27551878a9a16b28c2c2d106a1460e1648314a30300f4095435986b20e828bfc017029545f61b5836f03ad458e0b59162a2f703ec0a746e18d661b828bcc1ab007e00728bbc45509d545d61fe9168a2e7091c13947bd8fba1ef2660ccc3198213aa8b8d16d0f5d45be2ae803f078145b63ef8738a2d7197435551698af20f7a8b3c0fd06a1459607d803b05d204aa04ac17101291e6e3df879aa2c713ac19d817ca2a7005c0a9472ba2a61caa8b0c5ff054d448638887308f0b44843c2515f8b76188a8aec58707bd456e2c28200a2b306b41015157820205228aac0fb02911e0e3c191538fca1e7a8a8c11f023200728a7c247054d45362c383e2a29706b42c38202a29317fc8a3c5c70c891c863ea8720a28b1f943c147bb8faa1eea8a1c65d0d0145061b5913f8d621b023cbc58704011e463f287908e231c443c2474d8fc21d323c9c7a50f2d1c3e38787928db71acc36d513d8b7617ea3e2c7c50c8944ee2be8622a273091c15145b58aee16aa2d9c5b30a4e16d289bc5310a6a188a89ac5270a52188a899c57d0d4d1f163f187e50f891f1e38887c6a2630c741a282aaa25f06bc0d88350a25b091c13c51098c024422895c41309d544a6358836f0bee1b0a893c1bf06ce09ca892c2c92247091c1b383508f5315641e147718e6e18ae3ee873e8c5318a4297862a8e271c4c3b847558e261d52382c7050f521492890c7c90fd51d463e48750a23f03ec00e511d88aa11e288dc76922331f9439551178c0244561c391138d9244460c1910f8fda1cce3d28732a21b1f943f1510b86ce09d2884c37b0d92441e1d087e30fca1da2882c3790301440e2e2834b09d5) (ReplayFast.packedGroup 6 0x1842929c1a724a51846308901b1c9e498c30892f71c9e080c115815b02c23e647ae806701f648540a78393030a3c1402183e31e0a080c2af85830b0e15fc18a8fed20420aa416482830c72278c19492baa55b159c93f5263892e498a943c06307c51846308901aa48315049114611a4823fb4727900b0092080c1f88565075208ac0ad8f990c22126423d9025255a0f42308c6111c9d49068058e4f0092080c1f88565075208ac97e847b07a21dd43ee815b02c21c547cc8f5d250e1324938924100e94bf6727815b1f3201940b08f5d08e600f48d792150322134297dc5bb0d9a188a97cc5bd09d54bde101858b04814bd61d584d0a5e71ed438dc79d0e3601d2978c06922994a1e2399286a5df1ae42fc52118e3a48442ca5265a4221c7224dc4a1093548ae38d82c10f3a1d7280ec06724551c9e03384a707c1080e393901d0af2080c1f2926525db01741ef52eb87ca0f7a932ce4f0e4e4994393820307ca45a480e52e982be3e62961d2c31d754b9e3ef87b8a5cb00cc971c23301054b5601980828e4b1f7439252bda3b60b02952c0eb04fe0b02947c01701d51c9e8058727203a080c80d854f07ca0fbc727803307864a947f6857300aa3ff410792bd08ee408c94785ab0aee409423e82fd25a94a3e7fe820f034e03c4782828303c2476c94752bb834e4aea393c72720154b860178082a4cf153c9334727a03a153c39347d18e9219c43b387d0a56f06140a54727a54a4adc7278fed1ffa083c2b98055034e080c1f2901d25c63c1414181e10e7e1d0c3ee87d50eae1c9c94785ab0aea408421780d7010e4b8228fc0550a3d4a3e317901d251e0b0480f825d25c14b8e95b80f11c9d4ade10183e5250e11cc0b08f5ca54b4adc952901aa56f080c80e83ef256e393a952d01d0a9e40742bd820307ca16c41198e4f02c23d74933c47324cd4a1e813851509ad1d863f287610661493e2398f5c84074074101924f00c63c1402e8e4f00ce3e640348fed00824a947fe84010af20844943871b0f3a1d1c93f857102a24092304c5790c11493e101924f20394b860798ebaa59b11cc8e6527f834e084493f52c180ea15cc1d4871d0e361d9c3ce877f0e8e0f4409b87c2a5071974352524fa49e01647cc92d100b6016420680771fda3e6417d92c0a4e711fc966524f9c9e402c92780410012498c0328fed02c23d742b98215034e4a0c03a92730e3640943ce84990e8e11cc3e191af09a20bdc0c8814ca5bf152c2dd86470bf94b762b5842f079d4b6e29a8626a59b0ea410a8573259a4b6617d87c2a57b4b4c80d42038406393c80e92bd25af15e420283de8f2f06b43cb52d5a3ea196c3d5c6950f561d22957c055255d4b4e0b28f5ca5a3057c80d52cf86c209ca95ec2031c9e4af480e52c384ba407a95ed00b257a102c041802f005a3d7475d81571f3203c47fe8f05256e3fb410792c2a57b08cc7f692bd1ff94b3693083d0a57b08149668f9901e64af475d451f8f8647d417b851f20494b362b9805507520bec3e1874901e603c43b38ebb1e0a1dfc0439233026a0f42965c0d7245a1de2964c5290c4d4b1e2bb85aca58b138426d84a8a57b4af4961c57300aa069c1d48283010e078491987410e9205fc3ef87670e0e1dfc1e8847b242a052c7ae80f7004e001a960cfed01e23ff4782820f050627f44f4921707224afe1a282a0a57b03c478252bb83c20b0c8edd1db0e7d4ae619b82a0a56f15ec11992b588164a9a959c2fb03c54ac621283c4a4f700e493d52afa4de4ab693091f5834e47d2915c579080248aa950c53300394a661d48301247e1f0c930d2610ef94a362a5803907fa49ee21283c0a4ef108427546098a9e182224dc49b09d5147e24c814e8407407410192a10a3d49ce02382fd03c61cfc3ee8715253201d2290c04924dd147e939851e860f0c1c18683508a3f148428c900b0092147c2bd85750aee3fb48109277250601d438d879d0e8e4a340f047d9830a485228fd24f0a3e14f493d451fa2ea402c80f85452046147c28c924f00924a0c203847100ea1c743b3877f07a211ec2694203a542080a3d5c7670fb114963ef87ab0a4908060d68200a5571f743e952a98af20ff4953c54f0b611f063be86130f3a1f02952c15d20354a8e00b80caa543089c7fe4203a03a49cc1015293834e011c8fac57123e918261fe85aa8407080c80e92930c123fb294fc5bb0c4d4a76323929b8aea189a304d00b0c124a66941924ea52f11ec17b814e8c1315cc0d38049075201d48eb87170e3a1c6c3ef87670f3a1eac3bf87470f86078417e827f0c114a56323915ea527493c80e857b0406152c93dd28f238d1826812857724f614d432c85250c124084948c6470c4d4a3e3269026840740749398202a51b0a147fe528b894613aa944c6cd0c514a161278350a4e749cc9275281834e15c418081e2a4e715e420083de8407407c80e900b0406493a933c03d25011f0e0d3857303c5080e024928300ea1c743b3877f0752080c812856f07a211ec308c1611eba16de23992668407012494180750e3a1d9c3e185b71fda498c2bd81ad0622126410186a904fe1b147fe90270d9a40842dc86350ad618422dbc049250601d438d879d0e8e1c743b3877f0752069c2b99273204a48fc0f18f9905ee16da941c01f00464a122dbd0250ae6069c1d48d310e2e)) (q (ReplayFast.packedGroup 6 0x6a40c0872d0e060d4c0ba817d0ff94ab67538643253349b48044ea78aca16643d687b1237e1d8c1e7844d009e1064753841b1e1649fe2aa83c0a4f7009c3845273a4e649d481481651ebd49d62b286430b321eb48df83cf2386013c783847d1e2149ce7ff925f82ca3d6292ec391062947e68fc8670a4b708e48d891b2a4af3fec114900ea4a308a47ff524f81560072926c7571eb23ba47ab9241a04e15cc1419218a47f44dc3525235a26e4aea919c42b08523c32910c0d7245e07828d9d1b3201a0fa481452198efe1d240f051ffa3fa40041078ff0a3fb085c1148fe8a3e316040ff51e19ff6190c80751df85ee05328e3cf5f07d23d6a8d9c3f307ce403a8d8c58707c146b62bc83e0a35715f492651a38b0a47fa8d0c04d246546462b392348fc7159c3f1518d8ace477a8bec5672605456e2be925ca29715ac93a5125880e4b52881c05524e51f8635b91028fbf019495947dd87da49023ebc04325591f56023927e8f7f015494c47a5875248fa3d1c05525b11e760d2918c8f1b1ac48d846c18d82468a3b9c54f238d06e60d281b8836f06940db41bd834a06f20f2c1a703c907760d381dc87a30ea41e841e1834e07820efc1a703bd0f361d483cc87a70ea41e947358ee61cd23b3c7a50f451c363b3870c8e3b1d9c38e470b8f3a1c2a3bec79d0ef91c8e3ce87228e071f8438147818fc21e023b2c7bf0fad1d8e3ea878c8e3f1f7c38f40078fba001a198c76506611c0e3b18330800f1c0c003470b8e16001a386c70d000d409e2b9805508560f3a812c57f07b5408e02792dc8f8701543e1452187de1482810c1ad2431407e0d59220a0371ad48fe41bb8a8e06ea805c05523e13ff611191b29fdb1acc8d04f99835645f27aec57b2321041e0b781068ccf1ad43334253835e094a36cc6b30db11b7635986dc8dbf1acc36f41ff835a07fa0fec1ad03f905f60b5817c83af06ac0eb41d5835607520e8c1ab03a1074e0d581d283f706b40fd45c58d6e171235fc6b10d7d1af635886bc8d771ac435d418d82da0632361c6b10d853c16032915a8e4f160c3934d31872a46aa697c6b323591f96034914a8eaf013c02a8efe84070d1419f8314814f080c80580a7009e1d5a39fc29d0c510f2e2b283a924ae0f2a2ebc4550951080e308820307fe1f9213ec5870e7d080e10183ff0c21080e7f6861104fa016410183dd07be127425185270afe408498885d70eaf4c24782473f80b20f7a383c0dd0039175e30882030ace069c6978d31009a0a3c0f0873f0fba1d5c01983c109d63ff4210841f0c724b0c160427d8c223e64383805b04fa03c4782804b22ba029a13ecf9902be406c30883e50806175c029900a84ef09dc19b827c8fa70ffc1ef47079f323fb4028901f07ca18447f68051014e0174101858b02ae3d7411c92e08a471ebc3d687df0fba1c1c3e980070a461a5280fc5d725d2406a75dc03307fe020a3f2c58725da18423e7c08701ad175e30880a704064c6417c90250ac61f3c81085d71fda3ff43f1c21323c11f3e20187b980ba1a4e2bf83de8baf100c02e915c85f3100c24a831a83c70c3c0c38148814f0be480d92d30c22029c1018ffd0426175c7cc80592016159417c901b07da477c810802f01f6078c3ee87ad0b2e166492d9241204e14f4317901f20461ae42dd84770bf604ac95892cc8baf0be496845b78aaa49ea28fc39122490be67fe9319014e0764101900b0aca18442c5823905f20f94019930d260e407c7cc855502ae493c1e142f9814e402c308851f1eba055c9838f98814f16dc1f286111fda016c101900b0aca0fb480d8ffd014e3d740788f0502ae3e64922902305b60bc498c83a9204e145426a84d7165611ec24c84630a1e40943cf865b0fca19c43f187cf0f961efc3ee877b0fa60f4c34a8693085e0be436440a78c2200cc04182052632080c23983c3077e155420c901f0c7e164c3d787df01e603c43dc871f1d763c14043825d014e13f42eb45b79fda497c3088f5d00b6402c2db901b02be3e6407d93150efa1e743da8ffd01f6184401782030aca08a492092230b32496c811853d0c5e407c23b902724a249c48c092cd86ce1dd68fb82728b6f3ff47ae92cd0406402c2b283a90452488c3d687dd0eea0f4423d85b6a56703ec989525f9ffa059480d9319040608a492f92b2a63318441018541248a408a959c203201615941d4861124461eb43ee877507a211ec20484d48e931d9c3a45297842e4aca0f1c1a707521cfc3ba81e3252e0f4298bc18f22a94c56308805b04060fb42b283a907a249bc23d902526270c440a7531184263ff2987c5150cad4c361018fed042e18442c5863f0472164c98387ad1f321f7439f92b2a617104c213451fa59a18441018565042e165c3d687dd0e7e4acc7cc805901f6147a966c6110a7a4b328efc213034e463c14291dea61303c430852bb8afa4aea8f0c1a7050a18e48f053078066102491d53058a3a1a4a981c21723ea47742cb515b835a0c448ad5301a4aa16520bdc17b019505462c181509c9f0ea472752ff8cbe13ac0818460a4bb497435246118c223ff297ec1a703c54ace0d3856725654bde17b8694a56300e49585275834e4b741479274a5771b3435247e980ca06b418887e8a563080c2b2922324b614f4958901ea4c700f400e4e4f88fe0f42308ce4f02ce) (q (ReplayFast.packedGroup 6 0xffc20583e524e54c860bf931d8a1a068298dd1352389477e0bf91df03c94c662ba854b0c8e16b2939d27326312ef61098bbca6333fec5de900ea62310241ff900ca5cb0e541a84b55935a04cc5aa52b3a26e1aba956c53f0c7a164292dc059242949062bf83e2a44b014494b4ee989762892756c08102e93a9e0269240977b47e4321862b25d10c6e2dd924682eb029c0ba831b1d5a016c7538ef11dd2020c0178bbc9dd3016c8d88f0300a608141198f091e021594321859b0f5a1ec48df876307a211fc783803302ae3ba423984cf077e143420c84529d4f3ab402d92e51d5a016c75392d49eb747642264ea7814e05d418d8ead1eb6012c02d91b1040a496c215922500fa03cc75384d5032a2ee409a89a49d4f057c81486431d4d48960af9224a533046c0835225a0023ffc2b283cf237e1eb49229005202b15042cb4f978cba4aea7adc05b25aa016c8d88f97009e10ac10293189d5b0c6c0ba8f5b1d5a3c0480a8eff1de2083c386815f244940569698f031dfe15cc7788051040a1e8c3a3877d07a211fc9564ead82ea3ab47c9815f25663fba756c0a702ea0c6c7ad929908564b4c75680f324ea409c3bf87490ae6013c09981e50506057c80a8ffe9d5b409c3bc922d009e10ac7ca828301ae021c0798eaca53305d494c8f5aa56749b47fc5299a5a63e5c92dd01924da4c727adc31b02ea3d6c7788eff1e123c0410992d91e0608e4507870d08fe48960ca84d51e0d471e97e926107a1468623983c29eb70c6c0ba80a725b208e414080f31eb610ac8078feb1ff63ae49398567010e283c7afc13523413d6e8ff8a0c9eaf11342ca841926353c3e0438f9a85033e5c21582808e1b283c09a897686a70a0c0f0431b814e0d4c18d8eff00b646c49728f5a863705d41a98ef1014e1c3418d9267177b055c774431b9eb63c2402e831b1ebe159c01992451e223c340418f0f060218dc10285410f6e48921a9cbbd00b64b945de805b23621c340ba80a725660d4c1f48f57099e145481b4f5788e6471a5dec70d177a05d49368f9f24b6499c0ab8f56a4b71c3496c8353202b029c215926d2012083c80a51b3806640ce2a783c0a02b49b40ba8f9f009640642b987a30e8e1df41e99009026a0a1a5ded2d90e1a05d40539033248a40548ff92b305f6496c02592fd0c561eb407991b3177a021c7cd84410856403c2a08592a4b7159c2b9900ea0673fac1f48ff0a02b40cc1f49014a38f055c8e351b39d7e0fa475c4f9b85064882386c0a723663e6c3868f0725a60f9c78151b38066016c8d88083046646ca7cdc0a702ea496c98892991f36012c98e83e708563fbc2b987a3050e1d1c98fc77d026a0f4a98ec15f2019496e019805d235a496c041531b8a7a0f0298ccf9d1f2a4c562b28643079e495692a859a85033e4c0268f971f3a3e541098280a627192c2d553119ffe0f9c7fd530d95b204e455653098aee4a0a981c2bd22114ba63d6859b8b3614642cc40f981f2009c0438708a02710b42159012a5bb11dc3d452d980ba0f72969c05d23594a6694c83e71ffe083c7f752d18a1206327cdcf9b07ce3e5a966c41301294b0e6958d2d09d54ace7ce83e91f2d44c61c89130a5631c2c3a34175806605d2956cf0724da3c4a94ccfeb041e3fea93ac04f204e1de491680d501b6021c1418eb6a4e7403c7f582131ff5493688c8180a45f1064226521f8aca0f3a8fcc04d0506159c0f050178f1e1ed27afc57f07c13d6e78483e91e052ef67fd83e920012ece2b28643079e2c168ec84508e1b3c1c1f98f08850f013414181e1245e036a0bac0a702ea1c3414347fda0161f3e93087c28e1b49b402c83dd06a61c342158f128e1b48ec94c805907ba08cc1a9875724da3c4c93680f30466081426a8195029a0bdc7fc82830f861d0c91687cf1d851c0e28a900886a7135428a9018850f029c0ba805907ba020c079820504661c0c1a98757050e10ac9198f011e0e3bfc2ba85730e1a059492680fb242a053c0ca82f70f861d1c3be83d109763c4c3258bbc8e1b18bc3208f0b0a9616aa143cbb1050e12ec0b28bb3249a065490a435387ba0d4a381c0a706a60f9c3ab8f071ffe3af47f7842b0506021c2b9922086a73c0c7f58ffb1d7201341418087160a03ec90a814f02fe0bdc069922f03b905d602c808300b23d7c3fe8f5f0e1a01641ee87031ebe0d4c079820502ea10ac774924505e23c3c16d8b0c86a708147ad91e106a61c3690f870d02990d4e922901505b60d4a7afc703040a01641ee82391ebe405c90a87df032a47e42158f071e22486623e8bb8a3f340345df84bb1771405e582842b1e0e05947744f5f87ba2ec47af8311202e48540ca8bb3097640a47ff92752019405e9398b049ebf05345a18193064a2dda582d00d02ca3d6a381c20500b20f7411c8f5f0e06110421f8b0507d210ac7844b05a3663d6c92282f1202a0b6c1a98311029a06540c98afd960a0c9457e4353a01e40542a090170ac6196c1a984d29ebf46cc3fed2150e1b065426a470380b20f748d9870d07d23d7c92282f10e0640ca386c05907ba46cc7ad924505e24054381c2db16310d4e2c9846323f10a1e3ab8f071ffe3fbc140c573050606a690c900a82eb4ab41d4812f20023c2481a8ebf1ebe013c2b78087004e0f3c3bc877f245a035c06a8281050e05fc0a580f70e1a) (ReplayFast.packedGroup 6 0x4194107827d203a42e402a80f11e920d4c3a0916d26214c4e2068031046a48ea988d03521ee424c0009065041e09f49229267260e44047c7823505b640e4956c02b037948e602882fb25f940d6849800120ca083c13e8567247242e402e840326264ab42c987ad0c5640d40288fdf092e4b62956c27d0a82457281ac56703c20a1481a5239a66e09f492291010a82000483285672126083c9568596800309f4204827d247208bc81c800105b2457692291008003457487b9239045e40e42a1805b262200047c75311a47208bc81c909322ba43dc114854300b63ff48b687af2666435c32185930aca4c42999c55f0b02164c31c90fca663156c0ea523980b64b528aed15d00b609f48498e031c02103411993250af64b8481c92391f1e086c88082dd13f1457613e924505aa016c880933320720bc42a49331000300048ae90b88003016c81c909304364cd411990f700024cde1f490d68003159491187af0f5a45b48df81bd000200a41e78ee701da3d2421590d69eaf3d5c3d75335a6624b82999c05b006208bc0419331881209f2917c2c907220c5a13ed22f07fe09f28f1c2c123c6166a991c52707bd09f6917805d264609f481c932f8062020a995c36722594c8e13e903921d608d487b932307e6435a991d093245e0174040827d207208d487b9313045e4194102859b255b1eb431591f9255948be13e903921d642e499190f707da03cc9178205045e41949569257a1263a9c86b522fa45e09f481c8031265607541b39256a65709f42ae9038a4af48bc89690eb21724c8c87b83ed24ae09f481c803121264cb4832932b25594cb602d8082a657084c14189e8a64742e4875932307ce435a991d2ad21ae09f481c82350aa2495c85c80f326454c9611a803100b649ea991c42b21263b9c0438ff721fa15d42d8522fa4ae42e413e9039006243ac84980f11e92435c02783e7085648bc87b8235262b15440e9522f8aca190c1e787790ec648bc8b75257a4ae42e2956c0f11e91495e1f29093081643dc86b86430aca03c47a4804f08560f3c3be87b524ad0f2e8b687af0b2909f607890d721264c8c7ef821b1e9243ac956827d21720f9c2158ea720ca4c5420583caa62b424c10d80590066020c11983cb897643dc2a183ca84fb43ac02c909307fe130c13e9065177a4c5213ec3ff04f94ab602c92ad009a013c83290b90b0e1f4a956c059264a4ab4215842d206a42e2956d32500b243ac849932b21ee45a485c83e71d4e4ab4506532ba1d6424c1f9864308a21e3c994c7b50b354c9e0798426a64b424c1f283ff081642e487b8bb388562eca991c15f21d54c568b490f6a62718e481a531187be42e2977c47f07ce0f42965c57526254ab61199064a52f190c86b527b8af6154493ac20103fe075428f81d2a4e715740ea525f867e09e292ac55d03a548d602e92d6a06b1a4c87e5031a17201748b44f57a2da06f24ffc31905f627fa789c56704320782788c6cd246906a62b98055050a10a40d44f078bde1942781c56507d20f3c3bc91bf0ec61eb47ab4ef1853a16048ac470781f61c1c90a4ee9853a47c275bc393062d3ab622f8665020d393e16a81288503014c72741759d6e0a04778817502be3c1a0bac40902e90a060ba840b1d6e0a047568f051e223c4c781817508123c1c23e8f011e1208a451d4eb79d6e102c0ba426b84d616fc7854eb782ea102475b4ebf87120e9a75bcee9009e029c215828100b605d41f28eb72052400404080f31d7e021c7fb90310b0207fc100827f01ae48b43bc83cd24de11fc81a83111f393fde027902305124b2a75bcee902ea013c053842b0502016c1f28565079e1de48df922d0f5a3fdc92a8581010203cc0ff827f01ae021c75b864324af08a42cd5255814e10ac027817507ca15941e787790ec600cc928844d0832013c2b283cf237e1eb42cd85910a7a15041e28229200a11dc114925e9fef013c053842b07ca3fda928c6430c6e400a8f0c2c905d5404e2c281fe85870c941614ee982ea3ba425a93109dd30a0402d817507ca029c77490130b020f8c8078ffb23c2495c2cd87b10eb6020407981ff1d7209fc160825d202240643248a42a29b0b4480d4ee982ea0f940538f13201e40348f092570b361ec43b1845101023ba206dc24f0a75036606d800501b1404e8a690129eb73d6c1e7523f8512184a8efc47707893fde9288fff262a40a27fac52f0bf13c4e140805b22993c362e18f0b8116094a3abc20f0f450a0614081750eae1024783475785023bfc05381751d5a0ffc78187571e023c2c2058f089e170f9478582131e1a48cc10985730b321eb478985730c5646fc97e81e124de0bdc13f8f110d9a4962786d25520153c2e32186410c763c2478593191e193fae10792ae9d6b15f491f428182ea102c0ba83e51fd6029c1408fe91fe23fd404380f31d693fd6027842b0aca190c1e78779237e48b43b187ad01ae11349568591051210647f9853d0a823fd47fc85bb1fee1924977428182ea102c0ba83e51fd6029c813877f0e921de49168573009e10ac1e392730506036c0f291df02660a02939c17507ca3fac05390270efe1d24800804f078e49cc94b8280a4e7409c3bb81a7009e10ac1d4805901e649d475b817f010e48540a58f5901ee49ea8efd1df01b53fae0ba927307fe3faa939c0a702ea)))) (q (q (ReplayFast.packedGroup 6 0x44461c391110d8d471e2c183da8f0b1e14218515d8c1e1b2288fc34504e9440619f8274a1ef2f042608c0ca1d7174c4b450d787160a9a85cc6910d8d1d563aa87868f271e4c3f650938b064bb2832c41709d540e601e927ea06b11d43424f8f825e1a3418b4f4983ce0a820e8c55103a12f265478bc9013e2512781c06707b93a7610d9310880b101496942658a9a3d22000c0011d3a4d04132800126a23a72773c05f223d393e2b981e086fb4794988428d88f63d6a132c0011d3a0994024828c84cb0994146c37d217109960008e9d1e06007c01180211f1e3b9c14690f70aca000474e83f11e06007c0118f8f00423b9c72783d10f5a18ac132428d80023a7487b83f10aca0a32727c0011d3a43dc1f885650efa1ed4146c28d2072157487b9035202a393a781c0011d3a43dc1f885651e061c5431591bf04ca0f427efc0611de13d6e0c2805f251e054a3ecc05f256d099623d826500023a747ad93131fbe05843ec8f8e9eb740d4132806100be41947ef8e03826e1f0a1adc543004a1c5c38a916d0c561e740de8f1306b60914198451b804a47949b5428d800206cc120828c86fb09940318e030a350cc62b380471e264bf4163837d05221d441984f498aea192c2d64ee98a021b723b0c0630d250a3628d80011d3a0a343b083e50d264ab485c4761851a146c3b090b91c0715fc1f1929726c51d860008e9d2682146c1468265051641948ae80fb0ae6000474e8047206a09940c292b722aa11ec17b91c68e971c6c3a3428d84ca017c8ae428b80c23ba2132d3751eb641940008e9d1e92010c701909326be43ac93390f721ae40e40128265247e01d2132c543004a159c02187170e2a45b4315879d037a1f5c78992fd058e0d6c145828d0ec21d2c13250d79eb641949ba803d21264d7c87584731e9215748d083c321720f9492b50939eb6419400082151d39393e9a991009c074dd401e8f5b20ca3d240008e9d1c0643dc10c856721ae4b7488085411c9e43ac1fc859924ca165a727ce0321ee4dd401e90d725ba44042a08f5b20ca159c0008e9d04323d24043847307860efc2ae84192072393c3a090929c9f000474e80210e3e45b405181bd02e6393a86bc3e521ad4b6e29892daa1af3d6c83280011d3a3d2470190f70ace08642cc87150c56424e3ea90929c073d240008e9d00424dd401e8f5b20ca499c8759377217215cc1f790d70856475c1058e0320714dde9ba83fd24ce43ac0008e9d22d2019c0ae8fdea6eb00049a08e9ca6e700dc0e9535b8aa247129a5c55d26b53d6e7ad934b21ed4dc62ae803f24e94dbe0ff851f04014bae01d855b05d2075294bc49722b93d6e7ad90b900023a747a490930086146c2c0806925d6000474e822b26de01d491e87b5252e166a9b7c0011d3a007c012802320723e3c2ae936323430fec8d04f5b80023a74849822b1e924d7c875929700023a74021935d207215941f8936f0832435c2158f5aa6df000474e936908e6435c7c7842b0046475a9b6c4a307c54dae2a19310a6d3157401f83c4a6cf01d4994d23d26514d963ad82c0a6bb15941f880250a8648429a6c5c304a545769898fdea1fb14d429486868797150c2b0863907964c422ccc021008601d228dd34b21ee43f48ae851b247a1ed49a690fd269643dc2b090350b31146e9ae8fdf00023a7428d8041008e012483290b926c24d8e9af90eaa6c3125c1fd91b0a6bf00040b38e9c8a374d340008e9d0a363b9c010903500e94d769a680011d3a146c7738021206a011403a934d21fa4d2c87b8561206a48f43da90d70c6e16629adc03f07854bce01092f2a423484403a534da69643dc000923f1d39123e247848b09d5146e9a590f700023a7428d923f87ee435a8aec63921253c0e81a800100ea3a7228dcf03206a000474e80ef1e92010c03a80ef1e9243f49a590f70ac240d438a923d0f7a1ed484986390b2a146c9a6923e9e0743f486b8f03085a03bc7a44f03a69643dc00f80011d3a009481c80231f1e4d6c88085411e0642e487e8561206a18dc2ca87b10ec6113420c916f07f645729adc55d26a711dc17483c50182075a781d0fd269643dc2b0903500023a741e3804926a60f3c8eb8779003e0094011876320723e3c2ae90d70c6e3c3c2268f030a821064207910108ea0f129acc47323353c3e2b0863708523c3a9abc03f24f54d5601e92dca6a710a486b527b846249ea929c56d24a54d46933915ca68f0b649a3534f8a9a16aa9a6c42d21ad4d2e0008e9d02ce058487592671f1d4d260339168a67f15b4010933ea68f15240de53378ad6008499b5345882217129a1c2c9062d4d060b08f8ea67f0a3c99ec0752677479c0f053398ad64cde21491d6a66b10042d8515d82ce43aa701c20500023a747018e0126263f7c8ae933380ca49ea989c00102b63a72980c58703fd4ab61f590d6a2bb41941089092a06b000474e8227212540c632183e90b293c3e98083ce84fb0134787400184fa0004832903521ee10348ae8573206145768ae92aca62300a412c91baa2bb09f498890390a924572988d03521ee424c0009065041e09f411a93131fbe0c6417d8a00a55b40d487b90930002419410793111fbe0c6417d92390e8245b49569039046a2802956d03521ee424c0009065041e09f4922926722023e3c16d92aca62340d487b90930002) (ReplayFast.packedGroup 6 0x4f5c63a8547043a4fe49eb91bb18e94ff6024817102da03ac14e8c79042248462b9933c9b93012431f853f04560fc42b2921093bf277c12e806d038e372420d8dbd007e18fc11580a726d64fe639d875b058209fc9f380f49b933724274842713be01b406781c7003e0ce41a5827902e205b407a93f91b7a3664115876107ca03ac14e8d57008e159c99e53f984ba4fe49fdc3e507ee1d846d053f9807a00fc0b588eb02e205b453d83b3150e4564075829d27d64f8c4ec51598222336a6e4c4e9084e277c12e81c706720d2c13c816b1b9223ac8ac83eb14f60ecc27b8a86a2b301240b781711b7a18fc115935d22f2029a6e4c049083636f401f863f04564d7405349df84ba033c0e3801f06720d2c13c84e902d60d1c4ef81b3034a151c10e93110e6e456421393f9075201241be83eb1b9200f41798cdf05ba239452e809b0216001a9fcd1590aea01b400f93fb07ca03d43b093f90c9636d29fdc21d0a8e4c4439e923d0e761c8412e837d0b320014052841b196a36641fe8760a7f30ce412e834b04f21dcc6d681b306720d1c2728d9d007a0bcc66d847905ba11945305159843a151c988873b0e42097400f9159014a00141be83e50a9a01b407a8761259637441f58db4a7ef4fdc6cc83f51b394fde1f583ef1b71456610e8547003e106c01e915907ca0ff41be80491b31456620d8419232611c466f81631b71277e0b7817122b2277c8bc806d046d277e8ac825d00da033c19c834b04f24f7c9f68d4b0c96277c32080a6a2b3033c416898382e205b414e80ea905b01b407a40cf819e089c06781c7043629a2067c0cf04fe071c416898322b24fd60198c2ca2b318d412e82c10eb245b40dd8a69807e00cc61c482d819e09fc0e3801f27be4f5c2b0854723761cec3ad82c10c6a19046e2460d82c2336a067d3df27ea033c61c81c70ac3058401e8cce819f4fd49ef80cf040a4fb410e821f03fe15ec62840cf8ac20ce41a58279038e4f7c06785b927ae18d42a381bb0e761eec2ea841b0eb629440b8816d01d632d22b0d3f506720d2c13c81c727be033c9eb84df09d213943f0801f18ea30b42a3821d23761cdc315856118f2011c92945618b7218d463a8547003e08748dd916d0f5e1cdc2b08c8d0af6456463a81a5001e0ce41a3803d0a9e31b4175853b05ae19644168a4f0e0a15a43068c9b0d3229a22b0c5610b2a0fc41fc8c81191200f49b08c6d02aa31c29fac033038d294614482c0819f4f5c69f80cf130700cc62c40cf992a007c10e81bb0e761c8464a84e9084e371420d84e909be13940b8816d14a2260c05280cf01d633029f9c57b03fd476e142856d008e0b048ed81e0a7af4fcc9eb8c90a7e7096412e8d3aa7e34fc414482831acd4fc627484df09ca32a49f4c28519814f9e0b8816d01d54f960758cac838f0ce41a5827909d2071c6c28c7d27be109c69382610b96106c6bc53df82de05c48bc483382de05c441941c7a7ce05bc0b881c704b609749edd17918e94cf60b8816d01d609fc99e4833835600722e5c16f02e220cc00e41c7a7ce0ce41a5827927be13a40b7817122f20074299883527d2109c41993ef102e4f94040881707ca05ac3fa85370a6614e40b78171038e20e42e5843d190a31240538d99013a4f6a9f7d3eb08164fb69f68207043a30f29f6cd23042230e29f5d3eb043e084c69153eb9a6e081c6af53e982e205bc00e852d09d24fa29f3c339069609e49ef84e902de05c46488d63003a06ac2968d3b04b2081c40b883527ce4fa621383c0a7cf0ce41a5827909d24f9c2138832a7cf14dc299853902de05c404081c7107210f46e053e587be4f8e1ff83fd04754f862c5823ea7bf05bc0b881ad00394f760b38c88a7b701241be53d982de05c4414801ca7af096c63a478d86d61e329eac58700d24dc20e3c5a9047606ac00e81c70a754f4e2ed85e70a754f460f58588a79f1adc2e084eaa79b06bc0d682a0a79704f40a1801ca793093415345e58bca176429d53c78cea19ec29d53c58a62149c34347958e221e52395c72b0a1d4f0e9aa817c818b03140be53c189c2136c256438d871a0e6c37f53bf83ce0a929dec5bd082d4eee1b886bea6bf0cdc19981e926bd3fce72a902f04323fca154c55b03ad0a96154833f05494ee637493af8c3a4eba9dbcb0d063e2d1a9dac39103ce4ece10182a2a76315440eb47c5887a1f129d7c3990dbd4eb622e8106a7570d9489f53a98c064e9e1c386c8a74b155c0e9475585221d5421a53a38de644fa9d0c66308c14ace15892b2a2c303348b0475385221ccc3a9539f866e0ccc19a81e705461b3418a539d8ab6155c361539b86e244fa3e2c37b0c021f129ccc1f3242d17762f485dd0a754e5e1bd86c68f271e4c24352ad86de4ab29c6c0b927194e561238399054d4e4e1c39352a72315ec2d5538f8c061b229c6c0ad00394e2e0df8236a7130b24177538789b6109a9c2c24701d54e0e2aa83c2a7031a340978318a6ff07b4189537d89c2109a3afc75f0d8d4dee2ac83c0a6f318741cc82a300c20a9a9bbc57d02594dd61059040a6c707cc9afc0e305414ab637792aca6a7180436453518aae07529a0c1bf25ba4c4e35c8274a5bb06fc17652d388aa12aa95bc06100394ace30187c4a55b17b489f52978bde4a3e06082788f8b1f143645257a24210d291fc57d2565)) (q (ReplayFast.packedGroup 6 0x5c431d828524a61d0c3ad82c114bb09644c1d1791a6d21fe0b18dd4903b31e46b38d531a8e32a23fbd2a10b551fc611b85b28b3346d40524561804a008463a451b80924754290428b8aea188a12fc2310b59011612f804507ca0a2c62483e913063112145c04504be0f941fb83f11306366212fc16f02e245e4022809902d605b412f8c2d18b230e4624863904b2087c9b583f30e7631343ad82c5073e068428a8c6484bf05bc0b883f904560fdc1f88db9190a37140538d990c7209649b5873b0eb60b041428d57035a4d8400e8d09007a055466f40458132207411587f7008a3224642864326ba4f9463a8543004a4f8c91e87b50b2a157c2b18a5d0fe101160b7817122f2026440e822b0fee146c145825f26d60f2c2cc873d280e48f432180451b89097e04c881d0a360a2c12f87f702de05c469980a70c860fec43f85610039260e3b080f48a370084115817102da159402491d70a36029c99b898284bf026440e822b0fee05c40b6862f27ea008412f93df0516159402492d723ae029c2148983885634fc652933d01d60a74691428b8456162c27484df09ca4b0c28d83cb008e010c6d48d5319620904145425f903a02643fb93f502de05c412f859922f234ca2ccc22b0a360f2c02380431bba356c4c18cb884bf02643fb881d27ea18bca0393df04be056c67c40458042166403a8047008a097c67e89831941501e115825926d6146c39d8043008a1d6c160827f04be4f9c65053f58c5e08ac644935d27ca31d401293e3247a1ed4317822b0b354f8e03a804527c54f96115935d02de05c40d5801d007631b40aa93e384be31c29aec16f02e245e463a8c8125af01249ae47e380aa1f8a6a3c087085e3fda540c47b029529a6324857d25f5297624a83e29073087c9b5481d985a0264067834b02de0ce40b8917904e630e412c821f079631642dd881d0c92319240ec55502de05c42fe8c490c862a0441c881b875e00723fbc09902de05c40b38c2d22f230e410f936b22da1ebc0b8816f22f230e410f859b0c8631223f8c22b1936351c28d83cb008e010c7048d6d13063312385c70b0b0215f46b6470b9c1216146b3435b80920f420e3c16f02d600ec09341a38b7647a204cc1a327ca02646c081a3038e095c0d581ad1a4e353c11c85430446159c40e85970f5a501c1ff8d7484af00cc0b781710039071e1f98d78834702646c081a304ae08b46208031038d095e04c8d810346095c0198c4107ee35e212fc16f02da125c0a54257834600cc04c8d810346007c6be8c4104ae097c03a4331839209ca12fc71722da00fc01e8d271ffa335a12bc049008e01146ba8d4f26c234020e3c2231a4d068e6be80991b0231f4067816f02e235e400e81ab035a14b46938d4f0052150c2b3820d0346071c2ca87af0f5a1ed48b6862b247a46ec0de825f04ae0d6c9c191cd07f631046ba93370b320cc21adc47308e2335c16e8d8c838f06ac693852d06720d1c1f283c308e611c466b82f3038e36320d1c0cf013205c40b7801d0a5a14dc19c834b035609cc69383470c5e17ec6ca86b91b1a068c1f283c308e6335c17981c785ba216a0d1cd791b0218dc0d58d27035a353c1068c7d0052068c620804700ea03d4066835a834736040d58d27035a353c10684090472207204cc16f02e229a400e81c71afa0ce41a581ab04e629a4067854b18fa35e40d58d27005206b46a7833902d60d1c933840719ae0f0c2388d8d05e6152416e87f7105602640d182091035068e3f8816b0fee06b46a781ab1a4e068c10293f5037a310439e80f1195a042c026870a838f31f40d58d27005206b453492a1019e297410281c707ca4f8c2058d7518820124a03871500e9071e2a581c694bb2974620940925ae35d2a04d40907ce35e2a04ca5d188206ac69381ad1a9e0824205881ca80f06b46a780550ae606ac693816f02da18ac8df828107a2340423d815305ee08243e14a5d98fa06ac6938029035a353c53492a1019e01b4105804714ba0f9407a83fd242235d2950c16f02e24a82a02c2a301d54f960b38c4094d3033c2a5803f006600f46938c41044229a420393e5038f071c2d554038c8e16aa9fac04727ea35d42b983eb23ae10ac99e8caca7cb335c620834b068205c40b6855f0aea15ec2bc8d891a9e0a8c6ba804702aa3404a01847b24520bdc3e187470efa0f4c21793e4a80705bc0b6814a94bb152c2d781c78c9a3652067c1c7019e00fc0198d271882088452e53f98af616c252ec1c7019e361463e8a69007e349c13080331882007c0dd873b0e7a1c8491e8a5d1b0235e420d83f7014a001403a4a5d807e00f42038c7d1b0a349c1308cd706720d2c13c84e9068e109c6bc9193083611c46c682f305ba29729fad01d02aa3402534c033188200f466b81631af9033e0e380cf006600f462a816119d5277e0b589df150d033e0e38033019d277e08888ea819f29a40e380cf13be4fe49fa5401810e02929fccc4d04ba0ce41a5827909d2109c624841b01ea4fe40b588eb007a30cc1d98111150d4fe653d876107ce3112534c339069609e40e380cf13be4fd412e84e90066109c624864108362a2407a8a6927f229ec3b08c4507d231449ffc64b18c94fe62a3840707f63144622821f0aca40c48b881baa7af0f942cd49df82de05c48bc89df190a190403681c7003e) (q (ReplayFast.packedGroup 6 0x31141f48c48906730d461e8c4509be0d041a384e518c20c74259848306022aba418d31527da274a415c25d0c7e0b0240fc47305de075a40dc0cd01e916be2a585ae8feb0fbc8814257895a4b6204cc04d1f3501160228099035a095a3aec8390b974d9439d40998b9602622b0c3ff0ec1119627484df09ca320412c92c28133158419c834b27be09cc0228099019e0d04150875d0fea4fc440d93eb103e00a412c882910721cec39085550066119404083c108325004658803325421f4a414ccbb0506357a40fcd230506329240dc5bb25391fd604c875d06820d2c150856106724f7c13980450fea14cc41482590fa634aa3fac25700891d761a0834b054215849ef80450132320463c8c6918ea081c141816f02e200cc950801d07be020440c4561a7be15840228099069605bc1a081710b960a843ae8c7918d231d4103842b050627ac421807d00391d761a585cb06724f7c1398561008a0264067834106960a843ae816f02e200cc950801d0a6e1fd49f8929127d6207c0408831103621ea40fc817103e206e12c842b19491fd6420808127de20623aec16f02e200cc950801d0a6e1d7494893f11052210c12c92328ebb0ce41a383e507d20f9c9c18d371baa11c423982591bde339c17982dd1055172e07880448ac301140b781710ac206ac018801c8ac3355c642804501320d2c19c834104e6029c12c820701e20a8465a828313a601f49ec446582de05c440b801c815303c4150404586960d040b8816d008a1fd40548c4902de05c40d692631a65111616c89d48767337c0aa8d08808b02a46248099044e0ecc06785bb0132011443f89830c8e15d431380a918923664024844506960d0423282a12422355a232c0cf0b760264022887f1306191c2ba8627053a03d21d9c87f013201144c180cf07ca04521bec2110ae6475a054c0a908ca11141be843d0872026420c804510fe260c06784e9069605bc19c84df068213940b8816d22f209cc96f85610b964b0c6d4821d04b20ecc21687590eba32c438f916d247a03ac0db8075054600140d680a1003a043c01e8cda8b9713a426f84e502e205b40248429085634fc660821d04b203ac03a827f245515862e58c80888b05bc0b891790ac10df6232887f06fa32041f58099088a15ac64a93fd01e9111611391d686fb1194010809901521064022887f1306033c1a5816f067205ac0b8917904e64b7c40d8bc90c76111469f8da9043a01248eb851906f9206e326817102de45e454882591a95119605484190132011443f8983019e0d2c0b7833902e230b4622917904e630e496f825918b218ec21491d5151d02a60b78171015211948bc8c38814b1c7c052446586720d2c0d98273015230b404c8259019e011443f89830a9605bc0b584651866206c323857525be45d401e860d0756049a40dcc4502de05c462c8429106a498a232c339069606cc1398c2d0132096443f80451306033c084846518b218ec8f347f5a80a03d2232c339069606cc1398c2d01320964067804510fe260c2a5816f02e216ec323857525be17ec8ba860d0756101c1d78c4d003a20dc2328c650d723172306c2370b5d04562a5860c8153033c04c804510fe260c2a584e902de137c2728171022a0f941f593f71902499c8bc8cdb2586087412c80a9076636a4306c647236d0ece0b8816d0c7629441609279196102a601087590e3e45b4054810f036d045604c804510fe260c08a8c81044e0eca2e5c42919290ece0b7817127b60124067854b01320d2c19c81b3004a09cc03a87150e3246fc3b18cf9192a191c96f917518f2409c2b9933d18d1045630680991066087419c834b036609cc40d887f02d61fd447585cb14f603d401e83b3150e277c08a8cda8feb0ce41a581b304e60264067804510fe260c2a5816f02d605c4474801d035a14dc3fa883101ea0eac2d488370bf629f4093811494fb08740108d531b6a011c35c837d0a9236b2474c339069606cc139809910fe05ac01e83af077223a453e80f522b2045610e802102e205b4024933706fa01d428c871722da06dc075933d022a334c67781e71de1206e0b78171102e276440d89d690670264022887f1306033c274834b0672137c27293df04e64b0c11380490042152c99b80751a7e1c5432392df237e45d44194e0789be0d0432686470dbe381c9848e0899f318ec214844c906701249f692a48c1b20cc38a91bf0132096412a8021019e011443f89830a96089c3068cf9266e4f7c69f864725be45d4952cd23204e15cc99e8ca4a2eb15d40b78171035a00741d785aa99f309640b7817122f234aa306c87f0c1920ce04c825910fe33e4306c0491a5620cc01d860c99f302640108cf894bb34140aa8cda930705bc0b88c8d14ba260a67cc22700e9260e6468c511b7a36840b78171130633e402483eb004205c40b6821d266e01d41be8deb0e2e146438f940119764cf4075829d1abd33e602483eb004205bc0b8816d22f234dc10e825900ea0df438c85190eb6475c215843d254a32ea43fc04519f245d4628817102de06b400e803d19ce0554687936110fd479e6198339068e0bac16b8a6323ab19346324ddd80ea479c9294d3382c2337a67cd175078e011404c816f02e232346288dbd1abe0084108804719f237ac8bc8d3701ea4fec1be8519267933e6023821102de) (ReplayFast.packedGroup 6 0x326e274816b09be13940b88a89258531e60b5817115123292638c01f004a349c544c42504e2032a41ac425019520b620680451b4a20b403088351b5a2a2463c8d531ace4cdc6ab4a89881a01144168061106a36946d68a8900be33242b380450082103403a87150c563c4c63882851aea323652891d698e3011402f8bc982b63452544c045008236046468d5f1bd600846ee48359bce033c2dd8045105a017c0308da5081a2a245e488351b42357c68787bf103637ca41acda5105a2a24022805f008200242068c9b0e8e48f43be80750042008c6408c7118da20d42b282811911326e2068da5105a379c5448bc9019e16ec022805f00c2206c64d8d531a0a490c6d84c9b808a20b402f80610082103464d8dc1004201d438a91bf1bf2190c6ab8d090f7e37326fccd010f4a3642544ca891b7a0fc46cc4de7819e16ec022882d00be01846d280411bf237f40718de69bfb011400a80cf0aaa14ea6fcc62f081a15f46e08da11902354c6828d991b6200841fb874b248537062068c9b004237e46e08d5f1a1e1efc6f94df987e24d9a64dcc8d18e231e464d83f10f7d379e022882d00be379c664c0211991379e206804500823694416806100be033c3248db51bce37046af92c11a1d379e29880cf0c9218bc2dd80450082103426f834107e2159403a923d0f6a18b42ca86dd0a8219747094dd989be0d041a384e50cce1ae436e4cc982b631c2662ccc50afa33242dd86cd0c9218926e4c1e90c4d0c6e18d8dee9b5b36b41f88dc187d636f26d6cda107ee36626d2c04500da358a6c2c56d24a607841478cac9ac7018c07a4d4b9aae0a0c65a440d881a033a69dc22d044e3602206c2051a76334c20687571a96089c0ad8d009a9710341028d3b19a61d5c02280651a95207640e8d4e9a9708541138d4e99a700dc6694d3b881a34ec620821b187134ee11082271a4d346e9f68d4f1a4e082c6204d13885a2faa675c03d1069339e6758ce718a133be2c0929e99d733ac6af820b1a6d33ae10c82251a45339e61e820d1871334e2ab827103a51036206805914a51036206802f106a334a65fc07914a5103665f854b040a0ce426f834709ca3154669840d0106015c02e924505de075467384b30aee4ad2673c40d24da05d410d8d9499a703cc022805b19a6057c67e820f1a01334e6be820f1ab532fe6698cbf1b02083c6af4cd3997e08a410b8d4e997f016c5294c9581da0112648c28f085e31d6986898898ab00240168044976705bc0b885370039294e07980449307137c09784e509660d041a582a11af232b46ba8d4f1b1236444c1828f09062b6240dc57d0c4d033e0678dc08ee31dc48dd40cf9036033c0798c909037206c65f8c5500862ecc69d80251b0a087452980750e2e1c548b691bf268e37f463a8da50856475c81183cd0ade37e423d8e011f2e381263acbb31a7631540128d85043a206c65f804314a601d438a862b019e32441a58039068231a46b182a1046e47e414189e907fa379a634c16f02e206b4034801c98c30ff49654c5da3ca46ea5d9c16f02e245e45d98d1318ea36125d9cbb31b4a31746308d63025e206c65f8c691b0931d65d98da518ba31846b1805f00b232fc62a82111d4d31a61a58341019a10ac141806b054201e45634bb380ce01745d94c5d98d23154529c3f707ea31746f38dd91a26499c5294c69a7be0f940678c91006e01746d283e91bce08d498a80c1236531869ef805b00ca2ece689815b18a9294e0aa8cea9037033c0778c90819f2ecc62a8a53197e025c067805f10352ece5298cbf012e2eca529c09718c23154529842b1b4a01740674a5398d2358c06684e9012e109c1a5833902d60d0413c8d8505420a0c47e8acf013e294a634cc6118aa025c02d80ce98c3033404b882c98bb0fac1fb83f51b4a379c80e8dd8985b0a3c2b6842d24412f2607180449767015c0674ab180c64f9a544c3eb27f52a1e03080ea94fb35e46e28a7ba4a6355a528cd79085235d209cc1390d22346a4efca0d13d203444bb49d999760fa465849d390fe260e216842b1b5123a603493008e9f1d3c3b6487f89d2137c2728cb5198210a4658487b885627aa421c3e9176520d60b7816b24d120ce0108dc890630fac99b481b82b6344a3abc0450012310440d8c2f00c21d5c19c834b106609e40208c55185a097441893ff185a315412e84e91892109c320841b151120c661e8c4106960d0462c82a3050a18d44188205106d20ce62088351066316431d8c4890671d5c022881b106630ba420d2fb025920d63ab8045103630bc0308c3d00be30d41a0834710820c4c17d8835187a31041a5834118b20a8c14291d51561210661e820f188120ce2ba8832906b1d5c08a83e5106920de14292bd24a520d66248757008a206c617805f186a018461e8063188a31043df81a918c231642bb88338c8e16ec07186268eaf011440d8c2f00c631140308c3d0ae6017c61a8c2d18820054628821310660a1462c8c4907d21efc630857d106a16ec9238c5d0a8240c43d6862b0ead20d6022881b185e31446248c4100c230f41098c2d09d20d2c19c827918aa109c12e841b047e2762419cc2f00c230f46208c510426018c622857300be010400a81e10e8618ac3ad87ad105631540718833106a31241098573206206a42a08c5918ba16ec2be9246906b))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c27282a307661004308805700b24fc403b85af0aee1b8418a84b302711846001844d819e16dc3ab44018802033a1d9c34b06820a8c6208d751a9e21041d98045005a1fda1d9cd7500aa36240b6805700b232b46c28d01085e0a3c3a3931f131104b6001840d019e0d2c26f8341068e139432686470dbe0ecc2bd85770b3e0a8c09680450eae015c02c84b3063a04e49f889831a0104e60b6897313e627b409c89e48767033c1d984018b6e01121d9c0cf0b6e033c2a580030eae01dc2d8431b80c203d2001c00308024fdc067800308020f9418d806d0b6e499c02280f500be0ecc1f58a5c880301b42008d630089100600183e5025b16dc067400380061004308831b019e04b42268d990e3629f469580250f3a36a431d81ad081a033c0b7816b02e2109400e80cb0082018412a807519621c6414493648f3b033c18d812d0e3615ec0d6854b0b76191c212853b0faa17e238dc003089a04b430880cf0e3606cc64d471b889a000c6a98047080204b4067831b081a34ac01280750e2a18ac9298da90b76191c2ba80ef06960d048dc444d825a0c6c94680ce825b01b40228d63081a100400180450e3611340208015019e0c6c2a5806d1902008403a87150c5603d40308d5324a636a42dd86470aea04b238dcd9900ce056c684444d88320114036871b1ac60114020800308020c6c20680cf1902045401080750e2a1c64315876308991c6e20c80450082000c200831b081a033c1fe8c81004201d438a87190c561d8c22686470aea2074030805f1aa634146da92fb250236c2226c0411b5218ec929844d1aa601844e9400386361c6c0108023000631b493393dc8007033c18d86110e36009400184010a9610343ce80a7084a03bc63c8ea708563fdc6918d3f035a15ec2dd8647025b188c2fc812d0a751e76067861102d605c4544471b94f61c6c02483c70802184418d840d019e1e7453e80ef00ea1c548df882d10fe274c8118dc4905b01242068075019e05ac0b8882d04aa20d253ec23119a51e760778841078e475c43f89d30f3a355a53dc71b019e0c6c2a585bb0c8e29ec2fc80c10bf529ee18d8575019e191c2dd871b0a960d2c1a087d50c4e294607791e905411f562ba86470b7614e43ea412d8b760ce46ec86cd02591c6e02280cf06361c6c40e805f00c215d42dd86470092103403a8715237e18ac313862304fe393c67e87a51ada1b346b8481d8aea16ec323834b068246e498c85750c8e16ec6e480448e37012420680750e2a18ac02284010e3620740328a510ad62f22528c4e909be13948eb8a51198210ac6e24a51885210bc65a471b809201d438a862b008a018438d8a51085229ea528c04900ea1c548df804500c221041e8805f0c56359c7018d14908315ac2b98d66903b0f1c40e93f11c9d1c6e1be91d70ad6359a38bc1e905411006067831b0a9610046c485750e2e500a200c0cf108210046ba871b081a15ac6464841804231c463e47178636101c6bc80cf080235d438d831b081a35f438b8c7d00424cdc28d8d891b22191c2ba92fb1b291c5e0678611080235d438d80490636152c036840d02d605c46388425019609541388d2700ea146c38b87151b2245b48df8577237614642a491d707a23634528847b0cba362470385ad0b7647a411b471b87d635e2200c40107ca29f40318cad0c2231a46a780470636103406781151b124a3463e8087185a35e2200ca7d00c632b43088c691a9e011c18d840d019e21046be8401022a362499f8d8518fa1d1c638871a908329f4033884094fb0c6c067928d008921060ae8d00905b1c5c38a916d237e0f3c28c856b237634fa3ebc0ef00891f5619c8623108237623cec04703b201d438a862b237e494c53e90271b511846004803900890c6e067882d06360f942db431b905a184418d8d808e9706ac01b801c8e1710ac8eb431b881a033c0b7816b02e2155401c84250b6e0f14065825504e234dc012874b1abe06b4634801d1b420104030806500ea32ec68787170e2a45b48df91bb20461e942a48deb1be61c2c18d474b804a01b402380750e2e1c548b6862b237614642a487d503c237bc65d827f08e22ac42074611905a01b4067816b02e21e743a5801f004a1094308474b8f3a32942068bbd0fae01040318d790e96355a3ebcbbd0f3a355c0238d79081a159c99e874b996a1d2c3eb4bbd905a329463480351a661e764168039105a033c2128ca518d22ef4416840d02d605c40658255199e1e7439e923d00ea011c02180ef1951333e067817102d6032c1388c69081a349c691804700ea1c5431587d7199e3c4a5decca5105a1034067816b02e2007c0128c7118d2190c21280cb04aa09c46918bbd23c6333e63c827f15613296416806d019e3694652801f004a008c212816b02e2032c1388ccf0aaa16dc1e28473081d184606582710c2132966a18039081a033c0b581711b32012403a871722da109406582550f3a32926a1c039081a350c38b80750092010c0778cb09a8745b4036840d019e13a40b584df09ca05c42aa84250b6e0f14065840f08e20954138879d2586350c02485650a8201d493290309b4b1034067816b02e235d40248c7100ea1c5c8b68da5084a00e40654da5881a033c12a82710f3a349a638c16b02e231c2664c79d23820f3a652c42502d605c40658271014d) (ReplayFast.packedGroup 6 0x46de2c08624a36715ec2d64dcd8d1a04bc6e6475780b61d5a6e4c57b048134ee1c38dc9274d310669d8c51045231027cbc3871f2d46c61648312a343467c1148c52a33f310c1168d82a2f71a04176517580b205228b0c59f0a7545666a882151885452e8e285ad224b15dc370511f868a09ca704ce091ccd444e2bb86a6a20711842754bf18c1e2fc285cc60517e940c616f8350a04f399c1108ff8a03f061404a4ff79fa6056c7484f9b80b2053a016c02d04e53e5e12382a1227203342ff91129f1f016c8094f49854e0a842c08f1380b60802787d085210218c48414ef987ca165a778c2410472016c9014eb7a21e4e9a753c14126fd37ce1cc8df29c9f0e5c8914c8d8bd23232709c0c91bf9382672c820d1d2d381e16580fb05d5381635086e09c070cb451f4e0186ae0d5447945db8bb64d126fec1bf04ed37e631091949be7188430f8d569bdf17bc13b4deb83860baa6f3c6b905dd377635c82f09bb317ac89f4dcd8d8e372688781809b8b1b1c7c781809b8306c46ad4db18c3a34ba6d6c1f5227136a69d391610305369635b824b06a103a60b782cb2245039e07480e6818b04740624da180ca07fa6c8c68105dd363608b811d003936261928b689b0b0de425b8d81a2360e826bcc369240d35d61b3834505be09ca6b8c527259135b61a283370696036a5afc345066e0bb2073c0e70039265e5af8135132d359e16686669ac70bb4177803b03a5357e27c84fd1269356e165801c9aaf0d9c891912f059a14ea3a9d1a707061d4a664c69f1991352e1518d4b054d354e208841304a5353e1cc86b30d3e1a6406dd12f01b60d426a5c0610401350e16683509a7f14ac29386aa9a6f0b3417947bb8f761cea699c351225e092c29d4d2b839609da691c7ad237e408a68ac0390789342600b814e9a0b198c29d4cfd811e094a677c50907361b8266fc12102f9333e310853a99931a6429d4cc584964d1265fc379030532ee30f934499731c4c1d04cb587260d424c1c1bf13060baa656c367037e260c1794ca986ce0484652c0c902f932860e2824084f70b7c13d466b8cd6149264dc2c91d6d32560df8240991b0d9c0e5824704e9185e30b861b0a75322e1c292b28e1b15cc3864611845e1842616c04d1859146e1f7851a99130fa47874c858aca40c2640c231266531f61c2938e98c3153c6304c7986ce4b721e5c21f079531c602992ee98db089496b4353809a0d4a62cc22323f931561c090b8988b01547274c3d8afe4db261cc03d234130d610991f88f4b014c3d2481f8aae207a3eac5590fa930ce01f9254985f0d949d14bc9881646ca5dec06923612ac601f901e9513047c0be46c7870e1b1a53ec1e7242d29ee28083950db92976099910493e7322c64484ea93bf467c0c044b7826a0602243c4b7090d27661c88f4893a714241cd86dc93070d1419a81bf04e925ce15182a701124ada43fc367037e447c96e487b8bde09e2420c47d1df120d601e921d270520b62fb913e90530e6c968481f806e09c40eb481d883e13aa3fbc55303451f5601e91de8f3b016c11991248eaf1614100474b80b245ea386c28124c248e2308c05b0b0a4dc22d7c135026e266a232c16f02e21d2a226c4950d5104e600483de822b49ac1ef40f980be03aa001c0cf000604543ab846501f24a3462240f988ca04540018c49027230bc07c8c4d18821d5c20680cf02de137c272817102da0f1c21583e71d4e30f40d680390b6e00740328c35095611fc4d68a250b5207b40f4844d2619119608a800301f21d5c0678465081e16da232c003022a31246288c410c8604e46178757081a033c0b5817108ca31a461e828323f21d0c212875b01960954160446580721d5a226c27f05120a0c62c8cef187904e60018139022b0454096c057192904561a0834b01f2294c02d82a100ee017420681151b3a35f465c8d5b050621ec6dc4115825a294c02d807700b2017426f84e501f212ac1a0834b05420f9420680cf0b6e04546cc85af1a1211fc4f6411580820f9420680cf07ce0fcc6588c811aa636840438115185a36a2096c0f9081a294c1a584df068213940b6805d00f2016c02c8077054212ac4f4870d1a0233f41418ca081f304b407c805d14a5100606085f8825b18441fd80f981f2000c200844c81f3294c62a812d080210340678339068e016c02b87d501f2354c6cc8cb123f20a0c32187430eb60b042aa9245239a16dc12a881f08c903e62068401025a1f541a0805b0696015c15084df09d2016406784e501f232d46548ca107d206a43df8cc5198103e62068401025a1f541a0805b0696015c1508059008205b43ce83a9081a033c1f48d571a1215548e685b7034e47e42398c850e8203e466f47d58682016c1a58057054205b46ba8d79195a0fa43cec07713bd04b60968da1000631446c0840d06960d046de8a5300b6015c3ce89d9054220a4215807713d5100665f84008f3b016c02b8d5f1d4e32ea38dc055229510061f2812d000610343ab8c41188a31242008c3d1d4e03bc61745af9a9635e2200cc51188a15940d683e5081a033c0b7816b02e231242aa8039084a00741e280cb00820184239825504e230bc6198c39085600ac664412d880e04b209cc0ef0ead04b6067854b025a4e44067811502710ece0798236827304b4067854b000610341a584df0682)) (q (ReplayFast.packedGroup 6 0x210a65dc24f1975357e2788d5ea2bb0e148ae42d385a6505a61ec067187951f61a580030b8e0ce413c4973a62a25ca9a0c367268127fe09789fe8e0f017c383541382de504aa3ad47528f9510ea6280ca9e33416c78c8f41050a3c8282dd05b288640faa62c017024d530e11482270436394aa60c333062d52fe0088009019552562a79494a97b15641e254bb88e20bbaa5cc379096d52de0329214a96b0b3433b8666a96751642d854b18b0e14eaa57c039078152b62618bc49a2b109468a54ab9e0a12a2a54c22504164142a47d48f210208b47365489a9123a2c1098e5ea94f138423c54a586d61b0aa51c33d06660bb2a50c0472321527e166901a81ff03fc09354938356524a8d0c3ad0a75467e8d0919ea93b13c42778a20a9370d141648d4aa9330034165811b25fd337e1b48cdea533116494c549788b2054aa33c2cd28cd32d60b68cb4a8f717b49ba51a1844e4682820d47b2081525601c83c2a92706bc13a549186d236340be4ed984b6096476c548f844e08a4745548d9cd6085481e548b8a9a15441765489842208ac82b4b938a9e0f0a3afc4f109da2e4a181c75f0605521e88d92b2a90b0d5c1aa88f6a9070e241c587e4a3cb0d9c8f2548186d64f1c361547f85fa2802a3ecfff207e082c736547b8452089c1078e60a8f30b2c1a482cd220551de1b48dc105de0bb40d58d8ca8eb51d472f82071ca151d610e82111fdd51660d59458a8e745bc17854718176007294cc2cb253151be0a68106a8db0de41d0546b8cfe0bb2a34c4f109e613bc49d54678cee406aa32c4bb09862ee2a31c6771ac551862aa8650a8bf0bc4177836703a5490e33b92429a670d9c699545d89e213cc2768952a8b72dfc27d8926a8b306b411b5457a13a430c1f88e7ea8ab0acc8ea54538aaa0ef268ac5551a29514666486e0a5cb1acc16492e4a3f35144116821723f15146a288209044247e2a28cff1042a394aa27d44f28a208341128e5ea8a3394410c8feea89f40a4745820b20ad51362ac8680a8970d1419b82f2a083512c820822d1cb5512e10a82171cdd512625f84c3176d511e02f8061236151161b4816b1ab744bc6ad8350a0b70a24141905aa8870a3c842517b835606c48bd5441897e26e28bdc5390a5a45eaa1fcec904c23ffaa1ec4bf172150ee73681611ecd50e6177865d1b234a746c854379f5e39b40aa8f66a86b12ec25f8c029a1300446845433837e381a95ac39b256950c61bd8379138950be2c184aaa67b1bb435f4997a67a265aa16c1e704062762a15c63d20fd341668284eaa56b05b4359912f256932961b68ca495130db40618a88a85301948ab5427841a3a026d4c3911b5150961479044a8470e7ca07d40f1655508601d8272a83f116c27551c98b0647221bfc37f070e2db2249c531092537361c881e7070e29f46e68314905b0dbc416541d86de0d428b0c5a522c1506e2ab85f8a833024420b51df87361acc0b6912f227e17848ef541788be199aa0ace891f0205547e654138d6a0b4c1a84c21a61208fa5f8c1ab035a08e2575caeb18422bba575cbf115d6180456d4bf18c062fc2958c3a9256150462d48656855308e4154823ea81f0ca45cf540d847e0a2c152540b8cba1a9a702c3951c0942e62bc853a984342e4610522b872648aa96ec1e713b20a941a292dca56301549588c44a8130e440f394090e661fb436393a70d1a17fc9d95409870e4dcc0c080cd025e4ade4ec834514f90a5e14b92b6855300c415453ff84e6155c9ff540783e60a82a02c2cf06a1500e01b855103a94ffe01881d49b5344648868dc5068a36a29fec55104ed36a61c38da8a7f700fc93953f78a9a1a0a9fac38b074d4fc613c8275006e4cc29f7c037006a0baa9f6c37b26a5098e1aa8262999f187c66753eb8b5209029f3c5bb0b02188a9f2c54303794f8e0048126a7bb0dac93486c2a7b746bc97f53d986d64f1c9d1c2ef00760bb29c7c02f046d4dfe0bb92a0a6ef0e1c0c0537586d619f43615373870e060a974c62b07ca4ba29b6cd89173d46e68dc8a3ea6d714c42d65365842e399a9b0c3d5081d4d7612680b325994d362a8854d05e14cfe2159074a67b04dc09989bca66f033415253338a6a14bc355531f8aa617ea0e7c1cf05e14c6603282a4a5bb1b3496e5315835e06b4151530d83e64e6402f82a4a603141437052ff85d64a740e94eb79d6e46a297dc5570bf54a1635b9284a5df1b341a892dd852a0c5296bc14102760072968d2c1259301941504d438d6a350a960c2a705424af62c08200a56f023c9a652b5a27e177c8ef40c586d203126f5c45d09d504761b4811d1bd54ace1aa83a0a54b19f46bc52a1a53a4dcc1754dc5870e44648868dc4a53b0bac2ad82eea523062497f528d80ce053a753c3931d4d32d61648cb4a4f309143a9526d85da0d440d9824304c549a617685571ac51b2e3f686caa4cb354c1a852638bd61b0a92ac1452361490e08d82eea467141c0c6522b8a0e05140c652218b061a9a908c6a126851d4e3028752a40f0e3c37583a6a3fb088c82051f99c96088c73045db8c2a176a892c575224947568ea900126ea39ba8ead1d5043208947f451e780ae016c15051e5868a0b8413a51df93a64ddc6974e039c062e7a880d101074d4756726820d1cb547061e29369007209ca016c367039200b28dcc32716d1) (q (ReplayFast.packedGroup 6 0x367c1f98d9a8e4b0f9439284d50a2a36da392c3e50d6a1acc1f486a500620cec1a485270afa134c6bd871b1ab2371c31c924508e620dc177825503ad0f4e2a08dca858718e470741db845e08d410286b31ac2360c0ed8da300aa15cc16182f705fa37d4a7f857d1bda494c3a3877d0d5211ec1e984291b7d0b0e1618d611b46360c1a6834306920c54a7f857d054637b41428dbf08522b7a161cda31b0635841a683431b7e03c41508cbd050610ac55641db846a360c1178d61010a0f940ed82c3050a0a0c6f6876119790b0e0788d611a220bec1a4834306260d3415082c30ac31adc3598b4283b708d41178d61010a0f9435b834d06861acc1a487271bea0c5417e81db01e20a845a182c39b7e32f46f6842d1559076e11a8d83045e358414282831bda0b0c65e4085846a02142b081db1b4515860428235040a1efc315822f1ac2360c8df86b300aa15cc62287c323de494c1a9827f05ee1c9423d92591bd9076e11a822f010a53e46c140858f7e46fc315822f040a0d0c1a48561010a0c4c0ed8567186a2aac91c86b509ba1acc2718ca300ae330468e87fd1a0e12ac02a86af24a615f468b4cc19a1a1374271868d05fa4abc25681df1a0e0a149208d16955730d42b38aab1946330468e82fd0f86077c683828508061d8468b4cc18d660be46838055188a47bc929827f08f6496468b4aab8ace48e20edc22f06920d0c04283130f7e46fc35a86b319fe076ca7d8d5500a61e941e883cf1ade11ec357857d1ad210a46ac41db810a08bc67f834906860c4c10287bf0ac24aac1a68cc10b0615fc6b782a31ad20bfc0ed840315560a24a7e4cc1a9ea017435b86b5035614ec2ad8d6b198235bc17f865b0d2a11ec24083e108063572a7ac5631ade330617c81db82be3572042c0850abe53fa042c205045e1efc2b0862b0d6a1acc0ed8085186a4bf417b87251982160c25386ae998346fc102862b24a64bf417b8c3509ce1ad426e86b309c653d4357857d01e23302a7ac47b07a22d260788cb28e4b08143df862b23ea034e0788cc6810b076c102822f0f7e15848df8343069202146aa83d108f61c94054831501a502a635b834d06861acc2be80a90c591c96a7a94fc81a708bc3a58cd51aaa08143df856129ee1ebc3e691bf1ade49bc6ae8081269649142318d6b0a82196c16d8670810b08bc0ed82050f7e1584392803106860d240d587fd062a53fc0428cd507fe3c0c24b81651ab902162bf8d6900b21d2c8aa93cb02fe021406e8cab0512034a0edc1db169202043934b49840a08bc3df85610c5654040788b48aa0308bc6aa804f29fb03c465541db840a08bc3df85610c56076c0788b491aaa013c6554b49986a0154659471b9ab201546cd41db81e2076a161c0810ec1076e38d8205045e1efc2b094f70f621d6c315834d06860a840ed82c3186a0bf466342c39ab2081432182c283b7076c35b86b319560a246b48b438afe18b238dc081045e0d241a18315168d15863158343069235442b3871b062a364c17e91f50f86077c0268d77195e1acc1ff85611692362c3078b428e3718ac8df871b1aee1ff62c194fe8e371acc62287c323de09fc17b847b24b2362c38d80f1195d1efe1178235040a06ac3d687bf1b0635443fe8d930ace40546c786b70b36491c2be8d8b0c6e35ea3fec567202a363c2cd94ff248a35fc6bd92af0c6e35dc2bf8d8a8f7f1eb41178235040a0d0c1a494f71ac253f46d180552a021a343df82fd23ea0c5468887fd0e8e1df48f7847b029a061465e842b1b7d540611a822f040a1eb4a7b8d6129fa368c2b980551bea54040f087470efa47bc23d95070afa5412a83cd611bda06a46df55058d6a1acc35255038a4e1a92a80c2351bea08bc6b086b70d6609fc1428ded0afa18b2a7fc6b70d6a06ac2ae853aa9fb08d411794f99ac21adc1a684e70d6a0d3c26e8343069206ac2ae83ff239214ec6fa83150afe0bf41518ded050a2aaaa7bc6b70d6a06aca7c855d0a7615fca7b54f9a9f253daa7dc5650ace3552a7cc6b70d6a06ac2ae853b0abe15f4a7c859b0c863562a7cd4f90b36190c6e792af1b3553e6a7c8055202a53ec6dd8de30c864642a7dd2451c2246443218dcaa9f3367c80a92451b5d53de8c78dc70c86166aa7ad1bf0c5630d46b490231aa953ce12d91ba9d7b096c75e54f18ab24472a77c47d0ade1a52365c6330b7209842ea4385870a469c30787330d950a461bb82b707420cbc14854ed8bde194a93cc0d124f137ce3598df2a8a30e44a28470d84121c3239ec05925c11c8e31d88368a3300a412c940129da1c8c28c873d1d3953b61a9940129d71c843a15027a04e53ac85883eb219953ae1f783f52151409e7488e8907ce39f27c2cf851d22059471e4f8582ce05847c24e59a04e085472c54e982be3922a73c411084d53961049044a9c7057c7e654e185ee18ac3e154df808e084403a51ef8ae647baa6ec6412111536e13f8c449cb3082472c54d989fe4b4aa6bc4d90a2d535681682211d214f8e00993e2a2030d8488054d3818209daa68c199024d533e1af94a3074d4476263911ca5f315542fc86b725f1533615e92b28f4319143e387a0a99717ac37186baa9930d943788dd8836b30cc0da80a6a98f15e41ed5199a332143aa62c5df2689505e2f886790d85495e06892568ea703443a94843809e) (ReplayFast.packedGroup 6 0x137435986290686063463a8cb7198618ec142842915b931d6359862909ba0d0c1a484e3050634346f68dc70aee10ac18e84b318e93436141842f041e27aa67cc3e91af632dc6ac8c311b8d30de1f28c368b1b069c958422b87ca08ac2c7858c8f7f0a144f7458f810a1e92115c22b07a70a340d5855d05fe35840428c331b0608443df422b87ca0fdc1fc83d30b1e08ac10c81ab0aba0bfc6a8458f83561574a7f82ff0afe35646e394ff0abe163c2c986391af5163e02387ad0c56163a2eac5b90c6217522c7c3c71a190f4e1f286b709ce0d3c26e81ab0a7a163c17f91c91ab202141a1834926960f4c238831528fe378a2c6c28d07ca02146298c3322de33e42c7853f0b1a315c2f78a4299f306ac2ae82ff187e53fc2bf8c5b09ba1adc273834f2392318c1468c5318960f949a5846329fe157c04293fb05aa0fcc31b8c4f08e2317c32d86710f9a1ebc2c982131885065e62d8c3f069a0d0c1518c430426065a61bc085265d30c631c8213009a20da3d2c05d265d0a360d585511999065e14289e4810b0214146819703561e942ad82ff02b6341c0b381611b3e337423891648f4b02141468197069a139c0d5803f0aba53fc17f81ef03e2056c683816702c2367c66e8473235e03ec8aa92712302407ca3b42ff8d6e1ad4a584085851a065c0428c470b0e53fa146ccf9032e08c404282ff18a6159462182050d6e1ad42ae94ff212647a40f581ef0b0a316c631859b0f5a46fc81187a5186230dc6258429051a470a67cc1970462021417f8c53078e474c62547a388e652ea17fc1970462496417f871d87d636fa17fc197046249646c18049078e1adc35a855d23d237b468887790efe1d8c38e87a3004633a417f84731b7e4da420c8cf89a2349640cb823129fe16146fa86b70d6a15748f48ded03de07ac2af835b20461e9423d8cbd1eb634423d1c19704621e8a92cc197040a1adc35a83f10aba47a492c93e18b364a4c6bd918f1b8d4a4e32186371b1549660cb94ff0b0a07c40f781eb0d6e1ad42ae91e9040a0fc42b287ad237e0d6c23d87b5247a49641f8856500921eb48df83cf06b611ec214842b02b6330c7ad8d16a4b3012403a802324b2053c07d8ce0a4b3342c3d28dcea4a71ad4359858506221aba910c5850d4942e635a86b32441424e3218c4a9a3b312c1f98c4e9a1b35ec61a92531b8e366c3b08cb699e71c548df91ef08f61aa25b2c635106d1efea7f857f1bda09540238d83106e18ec6df4197810a065c11f47a39b46081403a83e507de05849a587a31bad0bfe0b38dd6832f1efc17f833b09ba0d0c1a484e30356154466694ff0b3e15dc2d08575062a2d940cb84a905860e9c678cb47064a2df20cbc1970d662d1c5e28bb90d22385a0cbc6b10d661bdc37c819702992d961a48343062a06ac2a88ccd16ca1c963928db296cb0fbc1f58dd3058636ea3dfcb65010a314ca7f8c3f18860d341a183490aee15d418a8c6305461efc62d4cd989321a92666c6b70d6a42e2637c021004631ba660c55d0d6a1ac455547b78f6e4a4a3e8d4ff0aba1adc273834f09ba06ac8e4857f0fa2382c31880008fa353fc2bf8cc11bf635a429f804722fa0fe43e88aad02c233c2660c63102ce376c556816119d92d9e033849707f60f725b2c08527c12beea5d934a955711c434047f5808e45f23e8cd9f1bbe15fca7f47a388e633a217fc34906860c4c04284dd09c608fc08394ff0b3e15d42bc84b305fe318c6b78d1d1b661fd46f182c31c2d0bfe1a1834906260bfc392c34d06860a8c6bb8d550f7e36aa17fc34d06860a8c359872519fe35a417f848315662d9c3018b608e4b0bf43928d1715660a14681472585fa120c5b142c38d621acc28a86f683b71a446b782fb1a39041e35a86b322250216102822f010a0f940ed8725020e424c161834906860c4c26e86b309c619b625586a885870f9417c94ff269611cc1618aab1a0d0b0e17c8473248a0fa41e9857d06920d0c18986b30d5244741618cd902ae340a161d4fb0d621acc336862b0f5a164c31786f7058519b63368cff02ae3352336c0550f46340c9298d1684af11d434041078e4a076c04283e5045e0814083825709ba138c259934b248a118c239866d1a3a055c67a466d86760d241778343062653ec3368cff1aaa33546b582ff09060b6c57d466d85fa19b468c8ccd1a0e150416d865b0fa21f0a336d2250e8a1d9433684831557055c66e466d85fa1ac40ab8b6515f61a543368cf284af137427184b306920d0c1898aab1b3e35546838db305f612045b141078e4a02141f284dd09c6095c392805d00620d34273834909c606ac07980f1012a007455681069687021c6164aad8aba30e2392c08507ca1c945568aff892e3c0a556c349068608bc04283e50e4a1c9c18a834d29fe15fc1518aad1aba35fc6f187bf1bbd2ab6117872529fe15fc04283e50e4e076c1f9834d06860a8c1a483151b9e35ec6ac8dc70f7f0bf41428ab28e4b076c042822f040a1efc1f28725269612642398aac8e4b0d0c1a48725062a1d2c3df8aada9f60f94018834d06760d242ae934b0782491423182ef03ae4a5c55683e91b9e0f4c38d8d5919c2372c17e865b25fa0b6c3e84aad86760d241778343062a35dc6aa8db319ba36bc6cd82fd05b6190c57f47258e4a1efe3df8aab87da1ff61f48dba8f7f)))) (q (q (ReplayFast.packedGroup 6 0x8ac042858b233e146c6698589190635dc6aa80210c8645f40239191050a36cc2be8daa8b1353fc0428c3304aa157401f822b0d6e139c1a784dd035647242bf92930b1235446b491e3051232ac0ad816102ce33fc66a8d5d092e1c1a2c4c0472322364c41b8e0a8a370214619825529fe369c6c38d650afe1f4402388371bf50df61e394ff0aba1adc35a837d0af647a428d8589081e467c0428c3322de3c1c11587152526284a2c4c51b009253fc1be86b70d6a15748f4857b034e08ac042919f0e2a16246fd8cd3192e4bcc9f045898e2a4a4c11580850852162499c8a2925d611c46378d150ca11c560d380851bd237b46698831191d162602481a7106232242a08d0c8a370f1c35b86b50aba0df48f494ff0af6069c04293fb18660cec1a48c5718a6316c9498429201617bc8b793690f46103a1bed4ff0b120df462190930c76314c2ba8c5a86fb162431781a729fe08ac04287150c8618ec3e08ded1bf635a4997857719a6328c705802106fa146c2218ddf080e34449a547c1a9fe157c11580850d6615d46f48d6119a6323c010923722f91c5602485890c5e069ca7f808504561acc6c38d5119a631fc01087c11b064a4c95880750e2a18aca6d86288f8315d45184589834e53fc11580850b121f043fa8d871b06334c2ba8c7f1463362c8ac88308feb08aca7f85890f8201240d380850d6628c42ba857d1bd235846fa8cd304221fd403a87150c5646fc3e191ef0d22292a518ca31044e31ea518c1a70aba0214619822b0d6e1ad40d58211035237ec6f68cf922de17bc50947c1869a0d0c6218c3f18a615d41518c5b08520a14563859d15b9162611587c10b12310c61f8c5b042606a22c4c58b078e53fc2c481a7010a08ac3598049256231ec66180750042328c6698a311b0d330e38a94e119e5328e63f81a9192d31ee0d380851aca35a4669883118f51f062c581a729fe0214115857d0f8201249588ca31aca334c3fa93669947162c958804929fe15f40d3822b1986328c8c88d92994708ac65194de9987162c11580850fea334c8c88000994708ac99447f58456008492c47c1a9fe15f41158c3f18c61efe02a9190834f53fc2ae80850356171c3fa8cc31946314c31e87bf034e311a3dfcc4318a60d341a182ff0afe30fc3288c5b0546084c3df41a7810a30cc2e3834d067609e411594ff0fea330c6518c530c7a14fc621855f0d621acc1e392f5187e1f04109857d0b2a318c3d680c1034d4bd666187f51946314c31e80850b8e157435b86b523d2194462d84292017467c5144ca3810a30cc2e3834d0676328a661c0851866171c1a6833b04f21fd4a7f855f0456162c14685750af64bd43e080c117912876215842919851f066238c4318b630fc2dc8429050a1f048054821842e4aba3fac5c7143a20843fa5259991e31eca508c9c904353fc410828d0afe1942410c08518660d3419d827929fe49642ce8820a65f362c1088d68a4b30214619834d067609e4036840f104303048b747f5943a01b40428c3304aa53fc3fa83d325ea208420792589043137427185750aee15ec254932f10424cec6bf8d771b2610a423e8bea9043137427184a91aaa3574214882117d54cee023821116c94cbe26e84e30952362c6d58e0b1bbe35a4108930f88fa28e297ac6410c66360c2ba8d8a8feb2874036808529fe157411581ab0b1618f429f9259081e0bfc2bf858b069a0d0c35992b10546291c51489ef0c1e1fd292cc22b010a467c5094a1d810a287492c8c330b8e0d3419d827901de407a958c06d233d496695884070b8e4c3c958925925ea02149fd833b06921e8c9b44a3d88e60bba50ed2b1080e01b42e3808518660d3419d82790ca24cbc320919f010a30cc51480c126d22874266843b14794cbe958840707f601b46bb8d8b1b06012429f919f19114ac62e380851866139c958916ea4b3171c0428c3309ce4964958c0c1084d49668b784c926d1474e0798c828ac309fc2b0487b86860d242bb857b1b6621ec6aa47f58b0e160c6b487f51c1546f60b38de4a2fb0844023933b29bd45961148d7aa03f1adc1a683430d66188c314858105413d6e2c0862c9447085c6a847058452362a347c6b70d62506a2e4c04f0856487a0d3d1bf0c560ea40d387c323de1a3c3488705149a17245114cf999f2290a68bc6b50d621a02688ca15099a28fa686c0851bfe334c64c4cf98b3a14ea651c0f304f128c60d48dfa904311f46b7466b8c0e1804410866b146130de1148d7e90f70c5410a91bc8e3b01548be422b87ca45bc1f2934b04561c74042803b0aa2074c060871d010a0f9443d85b28e4b328c6238d9b07ea367a115c71d07ca021419d83490b6621eca0182ef0e3a0f9404285510b6215d42bb857b186e08ac1a1834908e20c543928ca39946312c1f38c4e99470fac1f78dba90f70214619834d067621ea38ecca3186e08ac629871d1b45328e1158c371923474c62583f11b3530de61b822b07ca021461994ff22de09541a1834d00ae016c150805906761acc94b86291946366c6598d551aee36ac2168c9099470d0c1a682a10d6618a467c8c7519fe340c6858ca31a2e10ac648c63b05062b7263ac4dd06860d3415086b30c5206341a484e318ea360c6578d511b1615dc18e84b3192131d6359862918ea35646558d69085618ec1448adc98eb) (ReplayFast.packedGroup 6 0x457488791a69a2303941cb914e9a1b10bc7754d0b8a021b62683c3950dbd0c0e2fc8276858f0b1c1814cff87124d0a67ccf29284a425a679c38b227133b605e827299c31b9c7f64cd5870e12da669ce09041608948314cc3a00208847374cc1a3fe086c10491fc99470e3c36d4c9d8436029a642c26104b241ea63dc21b1cd531d612d8d7e98df0014053825b1af52f4e1a68bd298c70874103821f1cc1095e12b82ea98bb0d7c75f4c5b84b63b0a629c379299930de05e817c98631b9c41647a18f42143a5e9c00504e92bee373836515f52d960b08f50955b0db45564b49873e0682522c39914892d1615c92b2832f065c0534afb871e0e9a56ec35f074d2b1e0029274955b02f489646bd86de17b435e4a47817e337a522c61d054d28f61b283a694631bc43c64a29817e05f2511c37102f928761cc913894270d7c9c44a0d86d60bba46dc2c907120c4a469c23503a920de28086e50a2d208627f84a88feb087c10390568d1f1a3c83547e389fe12aa3e8d06f1ff6098476247cd871647423e0c54729e51efe27f85168eb30e5496e472381e609da38fc2591dbd1c7697387588e371414275471586be481a382c50703411bd615b83588d1f421c2418fae8cd73b5c053825920ed16fe2dd85bf054d19a6293852f0bf9163e17e828503bd1626089810f11b5146e4fb811111a512c602d92e0887701240128c5c86fb0964014841b037646d4a0042ff84ba2d92146c54904b2172c988422ba6f611e20d4c0c11865069e1f983e720d9065e111821b20f1034e2a1821f1909021601f800518d24f52002c4e309ba1ad435b8085045630cc2ae94ff000a034c6dd819708c64da46bd81a71b7e08a40d4858723d216146cd8dc71e0e373c2548639261d06a60d484b102ce312a0d4cd590452366c38d92af231a373c2be8dc6834f00146bd80d31b7653fc115828d0aee15ec6cd8dcf1fd635620cbc00501a636eca7f84dd06860d2427181971b7e0a342bb857b09520c540af81651a16059c670874b1895065e00280d31b7602140cb92eb02ca33820cbc00529fe157c1158dcb032e459480a4197800a08aca7f808527f60b540698dbb1b9615040cb8dc70f5e1f34338865b1b9e160c2c28d9b1ab21f8c6bd41978afe16042be8d9b0e3606a46e740d3832e00140698dbe832f02149fd833b0692101c9338afa81a700146608dcb0a82162c00294ff0abe02149fd855d186608ac19d86b10d660d2433482ef155a11cc6cd9369239a0ea4625919f1af601242cb87af0f5a46fc1e780d31b8e16042be8d590e3a373a069c58b0bfe18e47838a450cd6291a002c08527f60cec1a4800505fe034c9228a3c81a7065ca7f80d30b0a0b142c494ff01a616142be8583032e00140428c3304aa03c450e8cb31aaa36ac6188d7681a753fc042822b09ba138c06981a7147628541ea84a8834f034c17f819729fe08ac0d3858b09ba138c94982c50b0e12a45dc8c1717da0eac32a8bd30876305437a832d17310b161148a22834f065ca7f822b0afe160411482c51afd034e0cb94ff034e0df406981a70e0a065a069c72308f61c54069437d8afe0df20d3c72305fe021400281a70456137450a871f07fe0eac28d858f0d1e287c3248517145610ec51f4723810a065c0d38ddb1afe30dc321871f1486377c3248de48e3f11ec38a80d31b3e10a42c44715800a0f4e1ff92d881a700140d3808504560f4c2c78cd3069e034c07885ff069a0d0c1538cb305122b7a069c47d193a351c069458f9b4e11f40004589810a28aa1e9c58900090bfe0cb858b000a0214619825529fe157411586b70d6a137435984e309624da48e682ff23d216149498f0709520f4c5238a2914720d3c28d860f23c50f4e2ae82ff032e1adc35a91e90e0a157400284b107a61626214842d1691146e6d58e0b08fa377a1e9c1970aba001425891cd26d253fc17f85850d6e1ad48f484dd09c612a494980851866162c7838beb06fb08a41a7cd771b2611f46bf42ffa6d2065c2c5808518660bfc9498f071486288c114819685ff157400291cd0962065ca7f822b0afa0bfc6cf8d7f1aba378c32187be85ff13742ae80050962473427194ff0afa12a49b48197034e0214619822b06861acc1a48315058a190c1148a431476280452585ef0d220002162cd771aa220846c941a98cb649bc8fd8670832f0014162840b1b0610246eb81971b4653fc2ae822b0d6e1ad426e84e3035235848f485851bda37d4254842908fa2fb2162c005032e069ca7f808527f630cc01f822b06860d248b782c51b4e368c6bb85ef0aea15dc2bd8dab1b660c546aa863b05fa2d12162c34d06760b1439e808300ae016c94b8c75203e287467f8d03041e2832162c33b06920bbc92282c50b6617bc67681651bb50b1667481651bad06a610792af035237d42be8dec832f0ffc2c7400586fa53fc2ae80850d6e139c1a784dd06860d240d58005188e0a3417f91c90afe314c61f80a1862a318c17e8196800b0df40d3808518660954a7f855d04561adc35a83d30af6161c8f4919f1b4e368c6bb8dab2526334c641918f23c600843d787b10f6a0a2438f875b247a32cc162807502b60e7c0b380051a0e36dc6cf80a10a2a06140b981a087a70df40428c3304aa53fc28d83d31b4635dc6aa8575044e011c3918daa8a370df40d394ff0abe)) (q (ReplayFast.packedGroup 6 0xd24176948b04ae015e3e18ccd0a7615ec3f8857b0aee1c942cf805710f6311a3e1c53329651d2e0028d2905b2363a39dc0050e76351416d8cd08e770b648e74107800a041c6948c7f04c2361a386c70d036d1c862a792ca846715ec1198f128e1b03cc2a784e7069a0cec002827300821adc3588bc9084e19342fd46af800a352416b8cf4836f001419d83490d5e1c340db82eb01e6001469c8d83069a139c19d84dd0d62138c647827322c6096453384fd11c906de38686af000a34e46c1821b000a34e407880f3197a323c6df837d005209646f481b70e761c84a00841920711c360028d3905b20b5c6f8935519d11abe0028d391b06086c19d834904821c341768df105b2360c0028d390322275412d82590d5d1c3600286b506761ac41a493550ab20bac34146af991e16dc6f44695800a34a22c7c6b50d62156455545619a3a0fdc1fc8dba8a43360c6bd83e91aed133e6478c8707d2320a23accbd06b732dc1f48cb2869f35846aa83e91ab10ab627384dd09c60a0c9f441f9800a30ec12d8c5683bf31bc6e14107800a077c0838d3c83bf096c12c8c92832300141a6833b04e616dc5e9410784ba31da054c0a9020e2b943008ae8820f183c3028c1881532fbc56c860317d5015e27184dd095200141a6833b068616cc325864d054609d405480571ab235746b78d6907ce10a423e8bb08153138c26e84a91afe0d3c6bd8d8b07ce10a45d8405780ae02a4083828513d227ac1e489ec820f00146a0825b1bf502a60028207055a34d40538d4908fa0f9c5644057800a015c1038d351a82352423e828514a9015e4ed89d707922772020c05718ce02a46fb8041020e36dc3938520820f00146a68543044200941f8922302ce1ebc6f2916d0321010670b80a91bee010402b8c67000a35340838db703be09043cb41df800a353463382211ae608f4a3f41078a86088401283f124462d1c1908f568153015c63391bd008202a40838e168153279402080050d6e1ad419d834904ae0bb4580885b05fa077c6b9404181521a5405481ad0d6e1ad42b0805718ce010429041918e1a06f2020c565000a35342a1805718ce0fc40208221004a488c0b381610f5e1eb46f28cf722da46fc07d9347037a0d6c70a82d508f611d40a584cf032204a2054c2f7000a353402b8c67044200941a186b3069235cc18a83130e4e36dc3e1874122da4d1c0b38e151bca1c3424c81bd2612150c6fb4041800a353402b8c67044200941a186b30692010417b80a903f235cc189814700ce36dc3e1874122da4d1c0b38e151bca4c2438693e51bed07e602080051a9a015c6338221004a1adc35a84dd06861acc03081ed00d201940fc81f3031a36dc8f9854f1bee0fc42b28a1913d225dc6b291d681530d0c1a4831500ca0c5a020c05718ce010403285208083010470b80a9217236da054cd730ae6010470b80051a9a015c6338221004a1ad435981671bca49ac70a93470e6e18ac62292391a42017c24c8ccb0d5e0a3c2be8e0e808335cc02080051a9a015c6338221004a47d43a0874722da1df49a38e150b1e019c0548db68b1f015c633852182b63482054cc670a4249ac6f24057800a35341a684dd06860d242718d97043602a402b805b00ba016466582a11ae636dc690831305060bec3a58e170966120c55740a98152163c4f287f7000a35346cb821b06760d2412b82ed13fe08cc4fc49ff8d6a0d0c3598349062a0c4c2bb8cd884af001435a833b0d620d2412b49e5800a353435a86b105aa0b649fb8e148fef163c05480051a9a365c10d833b0d6a1ac41a487f704af153412b93f68fef041c70b800506760d2417689f9046635cc3a2c2fd1601163e054858f0e1b00146a686b105aa0b6416b8e15206a33da2c7c0a9248a37dc054858f05f236dc002833b06920bb458683e91ba51a569258db68b1f385c0028d4d1b2e086c1a183490b1e35cc11c831528fd163e6fb833b06860e9c6cb86b5249636dc6e9858f0c860fa45668bc116fa0abc32b8655150617a40d1458f9bee00146a68d9704360cec1a183a70d6a0d246e9864307d22f0450a8b7d0cae19540f393b70fee0bb2054c0a91ae6492c35a84dd0d66138c2c791a30951163e6f28db70b1e1a5492992191c2d1a566f2815f1a41163e0d686b70d6a0fb42b0cdf703bf15ec2a7853a815337940028d4d015234840ef8db713ca1c320efc3430692076418990b91a4207646f280051a9a365c10d84dd09c6385c2568481235a08e44ff40a983b200146a68d9704360d0c1a481df0e821d148b6876501521c9c70b83150ae20bf42b08239140115860028d4d235a11ec34a851d1d3a03cc64f40a99b2e37940ef87470efa36dc2c780a91c1e2794811856093cb0f9c6e9474b800a1ad435989e522263bc22c7c1d91bca13741a1834909c60c54254874b02ca33da054c1d90151077e0028d4d0436077c6db857306a615860788cca83bf00146a6821b0e4e385c2b882fd0b1e077c2b08e0e9d87091c4ec839106a229f4001805f0b8e4f7c13a4e618722091c164851f01d205c4a3e93ef003a511ca034e0b871e4c0236ac6d50d4937d61a2833705d537b601f8c33265649ca3aec21f04b21d726efc0af28e102de05b924e815702ac092458993f20ca4503451b8b12146a6e5c557034536ce00692269b4723cc2e889609acb) (q (ReplayFast.packedGroup 6 0x163c1c580e9006e25cc6f9835f0c1a1c941d3466d8bae030416f85d704e20bc42a9860d071617e407785be8c1b175c1c5824706be350c2c7912f191a185c07787da8baf163c28f838b2246091c1af912704e607242eb8dc101be4b022ebc35f048e0e2c6a185d701c611122ebc7db00c233ca16fc2470b1e0d7c1c582df1aea51f41a842df81820b7a2cdc06300d20a8216fc38b048e166c885835f0b1e0b7c1a8846523ce06fca498e61039600d40748973074e03bc150879719d645bc207864b2365166e01a858f071603a4123897306be171c2dd80031a8615545284597a986330c111822d1c99039e153931501cd163e1af8349000a0bac176847706be163c1a480051a2e0bb22c7c349000a15862ac82ec8a430b249cc44e3849e531226ec1f70549133e88d91a688eb0b0c36e444d8d3a1a5c29d4445848e1112224c247229e1116150912d1b9609ca1e5c5050db10e061b586be86b7140436e82c30dbd0d3e92b91a6808f009410580470ee24bf2134c26904de0d421a1c5770c190b1e2808628858b0fa422491d9243d0b0e2be91a5227d0ab603183dc850316ec2bf853a84af43cc17e905c847b13fc2eb41df807234541e281db8ab21b0a0dcc5bd0323023420b410787be14bc20b40d387d22c142e440a181423d0421590ae814310a42168f2c80af01743e940418062234a015c3490d660d0c01580d301420644020810700ae03c464841918e4e0c4c22640a18082041c02b80d3032203c42b382c5000a32443b080a107ee029c6bd8dc71b9e150c31c87b6814300142c5823906920d0c05041919ab20fdc0788c3e8083041c069802b00ae162c0208005069a1ad41a18239054206440dc81db1aa232ac1448d69257612541a741db8b161ad40ed8caf051e362c95d84950a41076e35a8283055a4aec24a835a8373015c06982c513e106462c7834906860c541a682a1000a162c11c82c506760bb44fc8a010322349416c8d6a832300141a4833b05da001417e8d931a92384466382d90506278a083c0d300ae162c002823900ae034c1628a1481a7015c2c5800501a609040158191233e1ac450b80410a2a13c450840d380b6064408380570056492c1a18349037202ac10281db01e600140698d291b1635dc6bd82571a05034e002823d1b56350464b8dc703be034a11ec005047a029c1e58c86847b001427384dd09c608f49618c771a8e03c4653423d8a860f2c641823d18e5095e2a1823d80a632220edc10703f106e60fc924b260e081407880050372076c6d58d410a8603cc9118c9703bf1ebc8b6883883b7001431c859b0f5e076c8b68d2d1072474a0edc0050f5e1eb48b691bf2046329c41c80f318d506e60028d291b1635dc65785431a46488a0c8c1070082015c01581db2496162c00284e7067613741a484e30a4249140c882ed0a2a03cc0ef86ad099e1cec0c980f108ea07ec12c81b883f7293c52f80d112fd07e635b86b31eb5076e02b924b1921041e02b924b020e32440ed41df88e6135a0edc0570b1600140838241233e2852083c04100ae00ac0ed82c3000a0d3419d83430d621454079827301e20a9c324810714fe13c454241db858618bc13f924b0b16001427384dd09c6148407984cf0eba06e696183e9014d06de01983be805700ac02b8005044608a469440aba0260c5c0fd402b83b6492c0ed81b90056138c273800509ba4b0c05581f9036e1a342548bb8836f076c01584e3000a137435a86b323463522055c00508f611f423f8d4924a633ea015c05703b607e40d680050d6e1ad419d84dd0d660d242718543015615649aa853b05d6157c2c2859709521ebc8b681b713ea2c3c58581bd03de00ac57c869119e906de02b854303b607e435a86b7035a02ac2ac853b0abe165c3d9879b0d6200141a4833b26aa0bac344846309c613742c284a903721abc0db847d177613c426241b785ae3372055c0570a86076c0dc81f9035a076400286b70d6a0cec26e86b30692138c17680ab0aaa14ec2af85850b2e12a43d68bb9142a2f1458691bf03de06dc1408b4708fa0e0416340ab800a0d2419d82ed03f202ac6ff82d9161902ae002834906760bb402b854303b606e40fc81df036e1cec2b29223007a1ebc3d6916d237e06ec14081ad05b2326468c806501f602ac00e41df800a0d2419d82ed03f22c320dcc1f900ae001427384dd09c634d42a18223047a367c91187af22da3ff467293551bc2077c9a381b9005227cc2db8c751bb508f692581da83f3015c0ed81f924961ff46cf41f987da0fcc9258d9a83b7015c0ed856100ae0b142c5800503b608f450a41db800a015c2c5823904ae015c1a18349062600142c58239058a137435984e303f212b40ed8a4b140228ec3488de307e6373a12bc05925a907e626e86b309c642e433641db8d6628641a18349062627f426e84e3095a076c50741df85b237820dbc2d91b5d015e0db8041000a1adc1a686b506761ac4386825727ee015c161864d04ea1fc422287c303f2077c933873a83bf00141a6833b04ea27d44ea81df07d61d2c12d92a91a591d2e9548da6888b0014694874b188635ec11084448fe351648b0444593ea0fac9548d7683f31f0c0028c3b03f2111462f47c3800a086c1138c3a80af015c0204725833e1bda02bc54f000a1adc35a805684af001435b86b50676) (ReplayFast.packedGroup 6 0x27ee1b58686899f133c1ac47b383361eca197c4430c0a034419746df8682137c36f49f5810e16624f9c20920c527b66698e091ff2086481b49eb899a145a4f4d10d223206049c086c693cb115426384ac93c71e5ca5549d78caa16ec32b49d5839237024cbc30b060a0d424bfc2cf275925de29a85fc909f01a442748e58a4e0f022e5c7c104b6172a385c3eb0e15235e1b886c291a715342a586ba860f09b413383068f770034004814e8d9700c499645478836151c0dd87bb0d9519b61bc866d299922de0b7938d28f911261c88247054207cc358836f08924e340b7940488930dbc3588391048e51f48c28448916702f466f47558eaa13bc50f47558eaa22ae2768a32912f321476340c981923294447c5f722524bac13b4755873e1d52134c00504d1220e0b68e4e8bab14fc2ea4877856249e2308c0050c212196002935690c30014640484f800a49ea2cdc6e30b3508f6263823c88730e6421c48498712460a2e4c3e90b911e1e19f87868847001499241b9884606e2020c5510081211e19d8bd29047178c6624819800a30ea40bc36926fd20261a39478900b0cf4a4d47f9801e4f623fbd4ff26e11fc616692428f9b0dbc8ef4787869a35b23aad321017e337c2c447278a0a4654271844c8e4b141423ac365071e11d2356c2d10ccd11d6373847519c110d63718dd8880313c42768a35293a13cc47080bf0332337c504832913f50cbe1bb84350eaa1e1c1978cb886b71b941ad43a386de17dc947412d86de220a076c0c11bdd005640b85370a6606b40d781b1035600540768361292609cc2e38003080204b42f684a50c4a0e8c42480ef074b0e947a5828320cd04b61b081af035609cc05e812c880306bc0d886b3071e0d42096c7f7101206bc0d5836104e6030427d888e81db205c0d781ab01da442c427887281db005440b81af035603b4200833304e604b407986ad056e0acca2c88228d5b211c15f9459103110062e38003035e06c4252812d08011296358941c880310041b3884e825b17b40d581af105e1eca076c81701da04b443b84fd017a1fe2096c1af03561c9c432882f09f61fe2076c817035e06ac139836f06da21dc27e87f8802b005440b81ad035e06ac4398361112e1f3200ac81710c206ac0d7882f0d5e0e7c0d68015003606c45f89459010200ac3f886ad13b21c9490b880501da04b40a5845504ee129440e8bc88fe306c41b38ec30fe1227e1cc8350912f03bc139482f86da33b240bc385102e0064196882e880314dc29681af035609cc20094928b3300a42cc91ba910717b4a49483f835a41147db909b19f20c0441f487b8c0634ea427c32910b52016427880490c30cb4412485f87264952427c4f7113d034e21580d2909b06540a548138a02204a41dc5012771204e37485168d1305b434447fd89fe131c28b47d3851e0a2481e46af835a06bc1cb87d28d131acc1cd912e870b0e14a2c808111050e1600c883b28b203c40798bf1035a06bc0d8868910e60e140ca818705421abc18a87f08d5f14cc29683e50b5606b40d58849055e1abc45584c31ffe3b24790826120b6191c84146af893213521c2c12f28b2005407881ad035e006c0d8814b0292276435783150d1a1a841c246af872a204c35782af10911abe45b83750d5d1a263448873035a0c643f84689a8b203c40d681af03621a343fe89d906261a243508393070b22dc4098849070a225a3fec8730fe30c9443046afa90e4dda356c6af109a0ca442f40198356006419986ad03620bac176852d0a721fc434081210f651fde27e88048e9714b4a2c8bf10a661d2a3f8c6ad0356006419981b105d60bb433e800f003653423edc1ad03565394804474b810216aa39dcf151e4e0c0477946ad80320e24430832110b50e962ff8cf905120a1478e436388ce49da00cc01906c6006c0078199024a14b429c86b10d061cec42d436380320cec35881b103560bb4175847722f5006600781af002a06c400c836306ca1ab41a88003008a171c06586c329921d2c1d281ad0356346c11d88248e9714cc29685ad269e0204a2c436390761d2c1b183a5835e00540d88a5306a10d8e1d2874b06c603cc0d587db18b63b343edc1ab04c2097480447b78f6e098412e90048f6f3b0412d8eca8e971d2ca2c882506be1eda3a5c3a7035e06c41d28351035606b468d874a86c7000c1b1912e8fa7039415047c39fde084c81447b78656216a1b1c3630f67201427e88b28ee33e3416c8f608e9706b40d5823710491c9e2fb836f29251c960d681b124b91c3615f91088d5f0c84192884e8d5b05ac3588371225d1a2629981ad0a7206c41898319072a1a92336d24d0ed1183637f913e8b3717642cd86df09b644fc19b85c48b370ccc89f458f9992462a1e5c69d0795139621e84348873187437042df83ce460a132c16f02e200743eb93cc8397163c1c5835f074e09fc12a824701d20b7c0e5816d09ca0d1c26f816b28fa4fbc17582ef12e606ac0df84651cc209948f3859b241631040cf80c101de0a8403284b30c1a19b450d8997144e10e46808d0f087a478a336c4ef09e6235a306c60d1c8605847a7460d82ae056c71a45d7854e068c15041cb8bae0b7c1c5835f074e18340e582711bb9072e1c5860d0bae163c8918247221647949ba81cb006e44a41e2460d848e19b488581cb0bae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8467f405180a213cc07047858b46195a3c1c18b0d751cd61f1919700c620a2388c3950d321b82364c45b1acd166e30a859a8bb31a8421c452d81ca20a2070c0e100a113761b68c368867141c296818c823b092c124906481c310cc08e80e085871b34161443381c2130c44283ab0bb1047625f88a081c301442788051100e047407088a906e213bc44584ed033228a444d886d02420ca442b443188860ea68cc939281c3201c0cc88b508620144403871101c21fcc1d484ed114210641b8847724c60eac2198783088e2252219c785087e22021d4c3a908c61324287879f223244349cb868d0652063c429880d27da4ddc39a812f116d0ea628784ed06f60ca442a879f221a1b242ff9145075222443fd93ed0866457444e80cd108a17ac27184dd0d5d1fee3cf9145221a0ea444883290866457442a80cd108a4d742f247f389de13b444484c906522142070c05101c213bc43340e18e2210c402888070fe621c44348601088603823f9c37124c613b423b886a8e23201c02887ff0bb313bc44644c990064dd42db8cde886301443f987fb116a22e421884ed114110c640388150bb222c4282872510ea0c9443186a11c0a17fc388812f249213244428899088e038607084308e234414398871108622262407c39524211766371939b277617640c583cb8c320f2a401c4550cfa048426484788ff7047445347f389e201423c1c88711220eac43e405180a222b221bc4372242060a218c3a9088610c2070c7830a1d037607080dd00311e1622187848f3311dc894411d90061fcc3cc811d031e0664407411d90061fcc3cc811d0ff51ffe1b88a288ff7063c40847f38f321ffc3f9811d0ff51e663cc8807033221d2401c86f00a220542768802902b063c40a486f80a21e642768803033221ba028c051033e21d242ec41100391fce0c987f2909744942d547958f2a10da405c6ef0f190dd627f89e4833b0b246e6405186ea22e4028883703390dd6425805180a222140ca819b0a2a20541ba880a909701444428195102a066c403880b09fa13fc42588b110ba226243cc67d2251202e453880b0f3121762208784909722d441ec6ef0a2d1e161d48784904f0f6c1ee852700120f021bac7fd06e9202e25e88a69003160c17a47ef877e0ef4004932286eb0dd4403479994a24674a5c46f3887a10c2028c051032a20521bac4f71141047619683250652209c40a880710ba0474431405186ea014441b88b906ea1e643798875113220049c987ef0e26314c30083a90fd61c4421b80d106ea202c425883d048e0e8c446480186ea1e6437788b08f33014428b84ff070e066c43c84f7100212dc25c879890f3202c44683ab11411e169f686010f09216638884309017066c27d880686eb22d427c8375075622321bac8b509ea13f41ba419d833a22d23ccc72f0e1e294239ac89d024221621bac19b0ffd067627e819b100d014626584b5114e29443cc8735297206744058879117201441ba84f70ff50dd652887990e6a0dc41ad8375096d21e652887990e6a3352405c19d0996133445384b514a21e6439a94b9026a21ac02893771149067626584cd114e12d452887990e6a52e440588a310d613f40ce87fe901713d427b8879033a202a528c3a9026a1212527c35f23d9289e2c18056808f0c0402347f582ee508409547c38fea1f0a50dc6770039047666f812105920da408e82eb000a32d40458a1b0bba4a6250dc2c9023a3a9c00c4a199d2e08548314a0d8592283250bc5ed0dc64e6a508c5df003928261908325160d225e76c889693ff082410d903c916f02fc1b885eb24c64e1c21393c309c24f041fd84b290e739cc10a904490b742bc2418fd0907f093404a482582ca38c23edc0e505490776141804d03b91b2e333901b09c2109c9b4422f845e1b2a224c543043e164a007c00f08911ece00788b688eb003c23a4725801e1c92393c00f0e4d163e007858e8503003c140444d801e1132161c00f05850d6e007835a8e97003c73040b7801e02da391c00f1bbd1c1e0078ee68ddb003ca2846c1801e3332357c00f29011a2600791a08d07003ca484625801e341230bc00f267917960078d8c8bbb003c96b453b801e333a29cc00f199114de00785dc8a67003c30b452d801e4f2a1d9c00f0bc90e3600793d2870b003c9e342dd801e45420d8c00f271906be0078706835b003c8d541ab801e491a0c5c00f0dd9014600786c0803b003c29d4019801e007200ac0512501003e299852d035a003c0d58cc1040a00542d6864d001e06bc0d5832d065621cc42d910b0031005600781ad03560054107821b1ff1061e107821b1c9504b623e9074803705640b18e3e802b1f6c007c3b30f661d2c00a8825070a14dc29981af0a7206c40d0816d0d5e0e34007812d06de12943448393030e062c31286a7107d003e00a838d001e3dac50481ab201214b429c868305ba216a007c00f0f66006c5048124871b1d2c3d981a10e4605b43a58825070a06bc0d8812d071a1292391c74b0e0220941c281ad035608e411b864d0e450b7616e9098876720940d681ab076627fa3d9c825070a06bc0d5882e8e9720941c287b3025a1d2a507c4ff07c5282641281af070a449c0d681ab07650056412838504aa00524ffc1af03564b3c00c49fd9fe627f482f820b1d2527f6112820d1cc5) (ReplayFast.packedGroup 6 0x285c64c837b17ba343c252c32916210dee50b8d2519320dec2528ca709de2a2c5ec8ccd17950dee69284ef142e14dc2ec8bdd1516329c1bd84ef142e26a46d4876906524acc58882b9033a287a653ccab194d244e19289129a4b285c2778cab1a4a03949158b4f16fd349698e8cab89de06646554d238ba22e9268ec1c304812ab64528aad082d346e2de85fc9a33020407a4d178bfe317a687c37102d60e6428286b30d42317c972861f049a0a5406185f5028e341605b8c969a07079c4ec82a5049e080c35186229a030e448f64cd98c36336267dc36d017a44b42fc836d048e02f42ab482f848e20ba29bc39102d60db412380bd225a155c02885370a6636b267cc37b139d2ab612782a2823f4e6c46b86ff0ce619e429d8c5e8233047c08c886781be038c00c47f581c607a4152451f8a3e037c07186828a3f0a949e481e90d05129625283710d620e440b580bd0a3e1fd451144a5872205ac123800f094a2a2406f80e310cd27a61c8816b06da091c05e8aad00a2155c2eb47c98dc627a22c4c58906561f223fcc147027e1fe400c4cf7915200625a5c5d121d5285e2778ad3142e13bc5a58cf909e633da67cc1990e4a51a267bc19912792d2e50b8193169533d627e894699e713c44e645e98bd234aa676c4c31349333e27d89028877150c1f8843a8fa7333c3e98f1f050a3c5a33fc5811b41073e33f8123039d33ae107905099d301f407a4ce589e62332670c2ed0b8e000c13441cd8362215413c8277049647dc0e6801c895712ac2544cdd9296469c4674cd98b3a1952669c3851acd263e4a289010c1e25aa4c4c9890c02263a668d0c720ee0a2479a4ccfa0fa414c1418f38860f00141834ae58c822b92448c2e5112109ee1b3827a949f0e245274ccd86aa4c0a36ac57d0da90c161829428909f31a442742df87220b7a132c34104c91d2e1b3874a8a33081c28c4ccb8dc6166c4924caf86522c6a535c329163124561928914924b0dac1c286be924324942218920942f285c2778ad2942f285c6578a6b169713bc6658d65179529ae2778bdc942f32642778ad309de33346538caf0a1a333c3718a171a620c945a587e714d52d3e1928b4e999f329c66684ef17b20cbc5e54ccd995e332e27789a899930adc4e34a17942e068225fc4bf12a1331e1928b6e998b0c9448d4cc386ee32e265ec4ef195532e615792b2996f0c9448e4cb389e6251a657c4ef031e32ae2798938994f13bc5bf4c9f8c062e1264cc4f109de2f6a64bc5e5144500de0eb803b006e288a649c579095129461b082c9149e36948fb814711324d0a016c031005e37d4016487390e6089c5284c9180660f12453c01d10aa229a023c571008d323e31f90d8991b181461443a5874a33e2643cbf715e2183c6144c8598de16b2641cf011e46083478a4c818bc2419263fc05f22ad31de0b28e348e371acc38d4c7589de13b45e84c73897e28ca2a5c54b27f931be1ea8577095d31ae82088e9081d319e10b903c98bf14147024c5b881e153c8e24c4788b62072622c0912779310e0ad8fc0987f08a41168e6a98771a8c18c4c379fbe08fa60cc24901292fc602c805d25a52fbe1a2824b062e2f4e34d801c9763116c5d844ab8fd212aa5ddc3d700d52ee613c85570bf125fe09f897e97631a6c35648b5847e22d411b4b1fa43611e23e1c7c31ffe40fc106908094bf52341138a5e93e7103c01994bc844727cc10b82231ff12c3e0538223041241424f9c9f3206d2c2e9a484a8904b50ec0b38824960b149c7fa4af99cda057c71f4ae9a40a2b94867863921a92b9631a863f21a12b260b7916695571f9490184ae950b19544eb862c94ff3d9c0ab8fae94bf083c72e4a559eea39fc0aa8fc094a3083c733455784f2155c1394a19a826178a504c033081d27a628293ae93cb051c09f80b48bb7092c2ed498386ce260a494c5830aee103a45cc53b0e4d176628285d8916f13c42798928916b15442d548b18066409a456c03324fd22a60b78dea9113116c2f140b5911202d400c42fb85f6413a453c24b04f1227e3598247113d22962e09418913b22745048b40913b282444e48a3828e04fc00c48a1837e442a44ec3291601226e1928b5884f70d1413d45f585920c722f1c5f50bc60072444c88900312266351869b23e521464288a18912b20d42134891800a40c2446c10709d5222e9e78822911347dc966466788b6199a061c01708ba4192058c0b10185221e25f8c12910b12fc5f24881859e129243ec4170a6a14bc35348759bea4c4c1784871837e449c13b86b916bd04ae0098009025521be1c381ef13d11fd60b582470fea03f4252486da86a3052435c5330ca521a63f982a08187030c00c4867859e0062431c8771705215e081928c90ab17cc2f0801c90a750d4268908890a308b49b2484786522ca2028c6b52309001e02880068a4b0144292470980a21c22291c0510a4521160f389d901e208fa073c10f02222c7a063c39702da17bc1b38247191a4cac6a18847018e14cc07480e6902b03a428f814e90230eac26a480d87561354a53480789e62572401ccff296e2122272c60501a2469c89084e48fff0dec15b910718f91fce08087f28ff70dec1aa915d055e441a3f9c065029d0cbe15b832e8fcf0de41579487234d1b1e39687e70d8e4ddc346812f19fd1cd62c1873481c3)) (q (ReplayFast.packedGroup 6 0x5142a9858f0bd64dd4a64864f171e1d340c784f712451d360a2858f29922712327c1450aa6163c2f593750c9e063c3a6464f828a163ca64864e8db71da45a2458f953a154c4d78145033228c436d439b8dc6163c1b58d2f079618641cd49af938a063c4d78bd4938b27145cf4147828e04fc68249c58c9e4db236dcb3d12c5193e2a986db0c9e380c4e1819d15d91b6e32781450aa6163ca188cb90ed244348ae8bf28c9f05142a9858f1849166e2f586e30b3610d43c183330c321b6c2bb864e8cf31aec32986790ce614ca48bc0df2791176645487228aa727140a28553299217645a68a6909f6245a534c1990aa7176457e85d90652154a2ecc1450bb2503a388c723117105160a28c1e8d8f0b24a4585ad236615dc424437f9e0a2d7c155418b86d64ad433e9375282e0d74072818a86bb29a4a4f853a83170dac0c5414586ba064c0a2435d953a270c388835d06fe1b1c5b491a90e661fb49a98bf2938b0c84595435d828a2714164835d03321b1ca0484ef0e9b258c27b8c088d8f1c44612436598ba0b241b2867d26ea284c9d18a6901f64c346b382a486bb05144e28aef03320e2416486c70e9a0d741588aec8f8b33548878ae086bb0d943588adb06ba13dc3e2867d26ea171c001926c967b13dc27d8bce95df1c4457749c58e2227145958c2528120cac51f4aef95de21dc5fa4b2d826a34ea388cafb0e224db258ac2df0bfa0b0ca52490b96561c9e1908b688e23242c0a2c145173d154e1908b3c828b307c0a28a9c85a30ee46ad41459b122cb42a982d117aa051470087110e4d1dae07281e713b250b43ed874f849e44ea393cc2526062fca388c39302da0e7c284942306d60b2494287110bfa0b7c7014711a94a1abc33d86210dd9051659682d1028a0e4c0b682bd1c020e7c358874f06ee53343b5874d0e4e1c4427b836b059218342e38b150cfa49b258acc0b26062f82388cb15028b2cb4284855317aa0e4c0b686b128460dac16492e51aa613ac3888b49028a04ec2309375282e177c2fe801d19de160418a4b499aa620a467e80ef0bbe109a596c2d1169127164e289c28c1b0dac30642c386d60e6433d82c295c3309463e8aec92cb14242ef85f10bfa1bb44e9853b0d724532388d2db0e2122e621383b908260062393c9650ffe23fa30bc6170bbe17c445c844d0d9f19d43644617a94a32ec357867b0c421c9a161c675058614ec8c184e303ea0e120c5d41707321ac427182a7054a0d141a581eb01b6185c0c5845720361b0c367881c85870b0c271853895b723fc43b89428f8b2b8443b8be08bfb177c2f8853885a32a7416885fd031e1f140c79431299a1da488c835515b646a45b6930316ad2b6e0c79431299a1da488c80bf03060604066812f15b61d3c9ae8b2c962b0ca458a4b2d86522c541649399192d2c561aa8b2d26062c5256dc35510ee1ffc5fa474f86aa2bbc9818ada8bfb0b442a98d6d17ad0b466c485fd06e21d3c51486b11ade271468782c905a1343e62f8d31072a05ac97742d198be0b44167853b282e460218ec351052a0c724e2caed10ee2fca3a7c55317a9098e2f886ae848b0914661874f04c526be27d89628f8b26bc66689c48c8b451c9ba45538aa613ec4b185fd831e270a2a9cd89183e2a741cf84190c8a358437f837909f653343b491190306154c3e289648aa703341c8939b2776154c2df85fc8c8b307c19483791ac235cc54e8c5f0bfe106427d85d1057a53343b687c70c8a10f458a8d0f128535ce54e8d6f86f253343b49119096e305236ec2c30db9332e95f831c806f0dc49ce8036867b0cf42ebc345059a175a1e5c6e30796332a6b6cccd178d23ce35c92688f8b368c4798943057a1f126b5c603056e425a6b4c36f048e44b41cc86b301d225cc310861f0d5d359e06f80188cff0e548c193430cfe1b826b0cbf309ca2bb250ec24707320dbc00780ef01c61f5c896855700a2215429d81f514390d6e1b5835a9abb4e8c07f4d598a7229ea1d9c6750765351e6a383da9aab092c1c24d51a3ca4fc26a7c1b901e935361b785f30a9a1b0a6a4c3570ffd351e1568cbc9103091c1c88880997b15fc92582a4993306fc0f7938b047203cc2bb8203224d31d600480ea969f05ac1b6889e86130c246a7439b93a60e6c355458f8dc6166c49285270b1d242e1b286e71d7d163e30c858e8d2312ec34844ef8cfa4f72252ccbd193213bc63a819916fe12940898b4e8d23315409b86908d7b00d4a21439b9a5e18546d889d3073605b4359865d0cca1af41a8825319fa242a6a2d29d0a71350615b88f49a7b1424072861d087220a415293bf1e0934b61b78d2c9a730e6c4348828902b0e6c0b686b3102934b61648da51a59242e68488289037206c31385811091044e16492a481cf039c48581131299205612380e5102a20a269ac6b3073203a41238367148a4de406f87b303620cc46ad4d2d85920e5469641238246046c2ee80dd105134b663c83850d3e07bc8c14d2b89e6249a694c24d1a01349605e81bf224e37d412485e500ee07b49c54cab868a0cdc1774ca78d621d2a588c18f12191e4e20d8e1a8d231a443c94a3d99fe21246d98065242a4bfa50bc1f300ee08da40ad2c910291f2603c80f48bb30e243788a3c823f1f2462f9149023d14de3008d3a86f734940c78ca709de2d3c6538d2509de) (q (ReplayFast.packedGroup 6 0x2fc2688117084e4f0c209841103e2325c35783d90b3a103a42ac147173117a661b865484f713cc47c41478bd20ba40c088ff073614340a3827b0df62154431427b873623fc0c082e904f617a24c2d1190ed2330c2788aa484f7051c13d886390c6291c4c291a71965261688c8769198613cc47b498189e2230e279896c90c713c4403c4ed18211dbe6b291a722321da46618aa6879713cc27689551aca24fa0a3c50d07961f340a387c48bd30ba447f85e90dc32e1c6b28baa8d972e046b28b948bd306041e585e9148e22da2f4c3cb0ebd09ee13d931c85d306041cd82e91381176e1b5843485d32714174439d89e23392174c39d0ea109ee28286b306d228a405f816b0bb617bc94b80ed0bd209ec226833f05d21b2c69986190dc10e762f59375073a12ce27984ed11850e76286814782d60dac93183cb0bd6072405f8a2926aa4e1c21382e309c2104c20884e7192e1abc1ce83d70d46051c259476789e2201a3a8c4f109da26ea398c5f729a50a4639891190ea21da4148472ba34e110c3954181873623fc0c0931c8e2703046fe43598886111c4d1418186b2060438984a501921dbc3b38c168edf13c45cd4713817a337c389880f0ede2612407c0bd19be1d7a389c36906f628a405e898083030d640c08713094a291c3b384ed18011d9e1978bec8e2729cc4318b9683031c4c0c0837b148e1dbc5fb91a722321da466187668edf0cbc27884ed17cd1c4e0c0837b0993291c3af418189921c4c0c082af056e1d9a0c0c4c9070606043b79119234e2fda3b7c76925661d9e2768a94830313241c1832f0ece1da488c910d030231f4276812f17d2203c52e8b528ecf4acc5484713899250f45d184c90e261e7c276850f08862e02389c383223244348d3818118fa2e2c0978133101e2ce21acc9c10e260d6466489a086b30dec523944113421d9c1ac89cc8ecf1dbc3b3850f1366110c4c2c4ed09e2303a389c36906f628a405f8713130317dc6fe888e8e271c4c3d3c7a7056e0abc4c247a7933e0ac44c0471389921c4c27689b7088626aa389d4410a1e1e9c38989a106ee4acc4c34a318dc61f3250ed4c9094923fe5548a1d033223fa517c6a303de212250ec39b143a1292064c0c10bee37f40644a1d935e2716523931c935f13b457149a786d637624c1c16102b63d524b0ce4902ae38f239ac735248233ba371c6e30f191e86221860505621e824a7c4fd1751250e2768b90926b0714a35481b8a1a135ca2490888b87206c2e18a4e9247183c64f439b873613cc0c9818f124d242e3028b8a8d0f31f44b344e789ce49922cdc6e313a6532c2cd85eb0cba1a1c46986568c4f13cc48644a98c4e15fc254439b89e60e6c58847cd86d61f321cdc18f073623fe2798902918f253c221893e90bb06fc076485586ce17bca7692970cae092c2ba862c8737217425288550736063c06085f71bfa13cc322c32d11bd0e6e42a818f073613cc47b88c712ce251c661860508861db43e386450f89231e1578d40914304ec94c48818756519242ec85d10a921d62fb860c90bb21d442e839f0a1a1bfc41684a490eb2174a3d818f0f8921c663e8b6f18aa256242ec85d09e6063c47b87fb128d217e6468bfe90bb13cc0c7896e81bb037407a8f9b03192156279818f09e225b23e6c67d0f1a498c37f47c589e613b44a847278d222dca378c5ef1c25182e2768b128c0f4fec07645258c0e182c292421984323bfa36fc427076e21720a9c00d0012054a36ec05f22fe03e2327ce8128ae0fb473a45ed807a0f022c7c00b18e907c603f807900310516857908521c63d0442190c680a307c40c9814500a207c41b780c10bee44b46188aed13862fcc6b28c2487270e4c0b281671c750e4e7c181611d1d07c60a28051018217dca078dfd1c05073607d91ea839307240e680ed037e17dc1b792970492030489691290f3204ac9aa80eb1a31073626e81a0839303240d040518392064c028401ba86e006c7a6815d1c6101467018051039a05140e487cd26da06fc0b6836f0d620b241c98cb51b4a31e41c281ef10be080c9848238839b05140e4805126da063c0b683931a5a163c37f41c9828a01440e681f10bda07248dc45ed86de06fc1d394cf22020cfc33a91270bda21520f8c145039a072402891b903320dbc0df887110ea02e432782cb03e1193e43881bf18f24d0433a867b049600742f6c0f31b924e2a0f8c12726ea19f44388c7903620b3403b885503e24e2a0e6d36d0393073457d89c300a205141b78ca7033231742f682c907121b7c327867b0d721bc436386b112c61b740e492eb0e4e28fc57682b5183d1c9e1c48c1f184a30243e28111182a335c4bf8a508dbf0dbc33e8ce126e91b760a2827701e613dc2cb8a2e8c9f0b2450993a3235e049c46d8cff0026404a2f6c2c919324d046aa8c788b1f17b4450824b067e51ec2f68dfd037e02e44c18b5f235e0e140f791b0839b07340d044df89be1b7436f41cd80a205146928e0280a3503c0c98b2b0e4e0514a07858f143a0e2c123800f01c61ecc1b78881184a01440e681f51f2e270a2c7c90b028a503c1b783890b1e1bc41d3458fa81e064c327858f17ae2b444d38d65178d163ea07819909f6163a3a6c0090249193e57d940e8b1f24d44b088ff118e13944a14553a34e0adc6c04145953a05142c794c926da) (ReplayFast.packedGroup 6 0x48cc9158143027a1c8c090843306fe0ee4674838f094e1e5c0e48f451dc243cc82e8257010e01342b8923103c90e3e286870111620ebca24838317690dfe1bd850d06fd0cc6123836706610dfe1d783b909ad05a6252814705aa02cc286870102d22fb4072882913a6465c1bf87a107073d14858842b21990dfe16a80b30a1a051c380816906bb2044268427b96be0a820b4c0e51052274c697861f072e0dec2268143027a1c8c09083bb0865051e252814706d60b5405980e50a1a09ec37f87cd0c1a2fb435f886d09a2177c7a2838502d2433213dc14706d60b5405980e5072e4ad4414881504f619f49ba941706ba259467787bb03164e941bf427b828e0b54059818f04f60aaea528cbb0cf619d41c2853b070509ee072882906d64ad428483970d7217c42ef838f0c4233bc37685850f760aac1a2827a871f0dac95a86b90be2177c0728829003a0b3413d8389817600cc07a438399de0dde2c287da86b3019c39a427ba35e0bba0a3c36b05aa02cc07283970a1a0dec9198617028604f437f87cd0c1a1c8c35f85df070a0484219814703930ebca24414781ca143437f922b028e3d14866816902fb226c5c34169885a10ac877857f2161051e1cb80e506f648cc09e81430e460484219850d09ae01fc07a4121849a4b32064cb651c8902ce0a380c911fe0e6c25284bb06be11ec28681c9070604d425b873309e213cc3f689df0d1a04841c482c908ea33fc424938905d636cc03280050296005c0b78d5b02d219f40be8c5d0dee25b465480b282fb1c5452389690e5625220b4c2c909da13cc1af817d299205a40cc868712a905f6a2e8ca502f9048625d81c9026a13b427884a508f614340a681212992304413d8727185509ee37588111fa5048627984f1094a0484135878d0dce09ec1c184b70e661fb4279847b10e225ba135c19912d904861c184b70e661fb427684f1026a12ec23d850d09a23f4c60886e7181a31f460940b38e2a0b241af816b19be04840628d79016647840028a4f1e1a09ac129852f250633fc42488610ca10726252876f06b2129428681c906ee0e3c43c839c871f0ddc0e48359094a11ec286838f073b1bdc62e438f85920d7c35893750cfa505c9ee85c70bbe284c9d182ed0236200c1c788db242a00441298003149d0e3e0f681ef00324f7c209850b0c490dde0e4899b0d22273a13dccdf084a4dd20e4c4f106b227340c1c6e70f1905f60be8d910a6a3c2a0b4c38f0d660d7c37384df2756170c2fe8ca2822722cc0d040c98192051c47f839b0225045e1b48a2882271294089811706ee060c25b84f122321da4661832d080205a4523885d04f505a60b486f128b9060e08984a50306291c1ce418382261d4208bc4a5099222da089c4a50a1a0724252836b24c619f44a18377022612dc27691190ed2330c54b4113894a0dac931867d096612941b592630cfa11ec2868862819323fc1cd81130192045c0c1839d09e613c44b4832f1291060e45984f109da0cb41928a351a4a2d7208bc80f116d0326089839b0a1a068406484a48227051c47f839b02264c7408b84a5148e05a61c184b722321da427684f10ebe330c54c4117894a291c3a84113873614340d08113028e11ec47f839b03060f2c1c1847b0a1a1bfc3c684d1286a18341b584a5026a12dc51480bf0bbe3f4c39791190212045c23a8ee1124a1f64185925b0e521c3c3cf816910e600842af8f45090a1c2c28743cb873623fc0a3847b02260f2c0c1c50d0dfe1e343d3885282270e6c28681a10736051c47f8183079612941b5847b022650d41ca8a2908eb0e0c23d813513be1a349a194b723050f2e1cd814706d623fc252847b029a14345238a29017e50d42688109070604d425b8eb11f5e1cbc88c89df0e521c3c3cf8169090a143c0368021044e0f1c41883eb0ade216c8eb80f51fbe110c7d382fd16dd060e3928a470949051e0c181470796066450e8766879723fc1cd8147030611d41e581990ecd0f2e4e08199094a30c41e54475873623fc0a38183138213cc23a47a18a1a12a6440886c88eb06644ac88f110ee2502174c96b1aca25120c1c8ff028e0ba41bd819903061c54a6484f109e625246b28970830723fc23a84f106f606640c184a910aa1fb439991a717fa21e43d044a986f606640c184a901a223e41bd8199079721e41e541838306034447c837b07960eac9ba85c709e624ac476894b128a111c645488597d213dc4a5418386f60e0c0c187330fda12a442ac37b0f420eaca5693a91aca2fda3d0c8851aca221a254c38303061ccc3f691190f3e143c27983cb0d0e0eac497844712d511d61bd81990f420304a3e84f106f6141423a838310aa115444584a9096a22f406888f989e62522254c4550a0a0edc22684a91c1522f60c191190f3e143c27989690886252242ac50508ea51723d0c4f10a0a11d42798969129221dc47c42b38566183c30289ca85670acc4da42e9828e23fc1cd837b05d21dbea64819907391c9627689b885d333cc174837b03320d6443c84f311790d660cc84b285d31c940cc89c706f612cc1d5937519da0d642e387a1191626d2159c6031361051e0a384a483031f942554147828e0ba40c088ff073621543b78c1b17da469c2678985056617bc0608dfd14751dbe286836b086a07243b78bec90c70dac93185eb1452)))) (q (q (ReplayFast.packedGroup 6 0x44dc8af816901b50dfe1bd850d0dee098c37f819905aa02cc1c5835f005e0ddc455837f095e4b1ca478c330eae33021bfc3d50f2e16b4170437b8a1a135c37b82630dfe066416a80b307160d7c219802f06f602041dd837f09c61abc1c2801d0b8e0b343338003092218943468d4f019a0e3e27689b9222213cc4aa437f81020eec89b915f0c461e1c20884270ee60ebc07780af048201ec2328d5a86f7143437b837b04c7149c294826286f7143426b88ab239a101c12b4377a4524f6c1a28c7f25a10bce29d8e0a851b0e64164875925ca079c16f91b1049a1c1ca1c40dd82c23d9203dc1e900f6037411f427ba1ae0a940fb8786831301dc0f4806a82ff30cc23982f0827704ec00c416d87d642aa0a0c7871a9504ee391812081cb01f468e40dd854a0a842ba878681b3260c4b040c782c23e02021c233046a09ea017c02f094900c683f933f1e5100be16a80b301ca010c09d816d0592037406380311b6218bc017847b072e12ec0bf9089028203647e9847b21e617d424192f12161050645080e502821c8c09083b90bb905fe0b6802f08f61434408413b82764ada0b6c18f006203744d3945c81b309fc7fb831301e607d47708c33250605d4878821b0519010e06e8031134e0b54059818f01ca36c4017847b02fe05b413f850d0d525174a33837728ca13540158d47219a43cc7a282f321620e0c0c487bb01b248b43bc80430b9203cc7cd805921ce040c041859f103a1b7a1bbccd9071a1e144354031806212921aec24f054d062e7e084832139053e9608345049a205c341413d868a24d43c3403185aa02cc072802f08f6143406e82d5016600c409e81930df5010e7a28e91008642c41c190270ade0f3a06ec2d5016603940c780dc825b4224096909a82470b7c0f38eb50549037616a80b30316048c017847b01ba20a41c792b70d52053c17983ab09490bce23d850d09b5053e23d850d09a250d41ae40dd85aa02cc0c58123005e11ec09d82f3029e1acc69789d30c3e18843558677094a11ec35586631a7e1eec0c4850d072e05b4312880d01f649dc06e4287998e2e8a0a7c4a505e600bc23d82d50166048c286818b02761aa4a33839706f606240bf816d10220ddc25d8de5071e0a1c208928509d64d7c22c814e850f08147a290f321620e0c2b7828720ba07ac1db801c86ef12ec84443598b42169c00e42f385aa02cc1cb802f08f6048c286818b02760dec3dd812f09a250d417991af1a5e274c1ac84450c421a3469f879f0d561e4432e84871a5e379444182ef06d644f487690cd070653745f1413b83ce27640a0813b049a070c00c42f3894a062c017847b286a143426882d501660ddca2e4123831e048a0c6d2f106fe0a92091c2d5016603940c688290316274c16a80b31a5e187c017847b08ea18843598883072e3c141508337049a048c1ce84a482470bcc0918d4485e734fca3186aa831b0b5405980e5094a0b54059839705e600bc23d838f090a064c0c5850d0992063419b82a71d6a0eac26dd46509aa0d767e990b1090643ca0c6d29908f60e5c1ae818d09b60e3c0b684df05924a1428485550bf51426388842703e603cc03544df88f6143426f834505424b0402d83ab28ca13547fb44df89be0edc6b144df89b6072421384772541132623d850d09a250d42228fd321620e0c3cf8483170e44349cb888485e70bcc25244a9a746073c50d42f385aa02cc1cb82f3066e0a8403292c102761c8c09084a885e70b54059802f08f6062c242839d06ba0e5c0b684c90592050409d92850e221c8c0e492fb075603d439e82f289930b54059802f08f6062c1ce835d072e1eec684837b29324bfc00c8065054a44d423b8d62873b0d741cb816d0a1a1344a1a839d1bca050409d8d010e460934254c0f500661772242c18b005e11ec16a80b30a1a1e342689435094a0dde3c6836b0d6211ec1cb913f0d7e177c1c78675070a42c420f8485031a3f4c24190f30daa0dda242c16d2521062e0c584a4879714ec22b83ca88eb0d141648d38888b13b427988c70a1d062e16a80b30a1a064c37f818b0a590aae78782ab0c6a18e487042aba1d218fc871418b830a0b54059850d03261c0437f8445031600bc23d82d5016614340c987010dfe111458a839706f61eec0c7836b235e379c155444585aa02cc072844485870b2416193dc888b0b540598193005e11ec28686ff10521c041b58397088a19f49ba941710f24f744b287f30871111628686ff10521c041b58397031e0d74155839d059223ca0e1c1c3271e37d221cc345059a14ec15144338d661ac437b43cb9e2252d429d43bb83d6168411f439d8f764f6c1bdc34510d10b8661987c284af30cc2cb402f832600ba0b4c2e12949051e1af93f482872f94026c4f7128d00be25282d501660134072818f005e00c43b3413d81ca142469e8a450c3a10e44148345066e0a943ef858522d60bba018c36b0bd6498c33d86750a66138c15286510af60e12017c0e5072e48cc9158143027a1c8c09080f5086601f4018802f1bea4b02026c4a5028e05a402682d50166095c1bd838f81ca0e5c97887db06ff0a8489b91350afe1e1a1bdc50d0e0203945f684a907050d76072839702da091c1b38d110182350c2224257828e0134286835c839316fc98f404d8a1a1c0416a80b301ca0e5c0bf827f06f6) (ReplayFast.packedGroup 6 0x228c31186a30639028e1c88adc80f7010c05194350a1a00bc0a682d50166037c03d81a106d228a42f280e3017e1f2406d80e3029d028e16a80b301be1434017807b03420da451485e5017e028c30b82d50166038c02187c91036038403b80f481c3512428684d70b66439c114840081470b5405980df0a1a00bc03d81a106d228a42f280e3017e028c3e4944881470b5405980df0a1a00bc03d81a106d228a42f280e3017e05cc021841901c2081403b81e91a320a9426b881b226e44d40d68ee11e8a3a4482e90f3010e00842b8835329d6028a070c2d50166037c286802f00f606841b48a290bca038c05f804301b714343e484d7103616cc8738229115501ee16a80b307160d7c1d3804380f6291c2868433005e0b5405981a10086038407282c907160d7c06d81e705be46c43ac89350612038c3eb40db85920e2c1af80df293205a436686990d3e4c3439180450032073c06d40e58a1a0b54059807b005e291c0d0804305920e2c37b84ef03ce0b7c1b291b081c30b241c5835f01be046c62f80e1071e187c25488a280871434017807b148e068416a80b3008622041c5835f0866046c1db81410242039206fc24d01be104c05780948247038c2eb404380f6291c01782d5016614340d0835f071604f40a692990246050c0c183cb039e010c0f4829d0275060e48b87f5077200620a1c07b076e1434017807b148e068416a80b306be0e2c09e814d0246060c1e58917075613542d981431ac60ee421c880503ee37020a1c02f029a4a6416a80b30a1a291c0d0838b0cee1004a4780f101e609ec0e488b882474a6421986f726ea19f409185c709de4e8c17782ed00062244126801901c606340c4413d8a1a00bc03d8a4703420b54059838b06be10cc22a811b071e050c07281210a56073c49a8043027a0d1c0f48d5b08261c6a090c38f075616aa072c38f07160d7c072846501e201dc07982650242356c00c87f10279050e16a80b30a1a00bc03d8a4703420d7c1c5811b076e05061c7814128ce0bca08dc4330dee4dd433e85c70bbe000c09184ef27460bbc1a8811b049a0064071807703d25032091d3750b8e000ca0b83450bae037c07182d080f7048c03d82c9289250d4286843305aa02cc0a1861718be1a8438082df109233fc1af819918e61b1c14a93db1a0201fc6204143a86a00bca20850d08660b5405986ff0dee221ca04837e80f700bc09194350a1a0b540598143088a512404082d5016650d40179441096a143421986ff0dee221c1af838b0332098c1dd807b05c2138c346940b0d4e198c3579111059a171c06682ed00060a94118839682875124a1a84b50a1a31cc0e183990c2e1414380838f075a452c12b8f130285070e37f86f706be0e2c0cc826306ee32140a182570f2e3c4c2c284ae82874104660807f03a5048e0e1802f05aa02cc091839902860b240e28b1503ce0b7c8d88f111b664e7c9868265051907160a182c905aa02cc09183990a1a070c219802f038a1c041af81690d321a7c0e38c330ac107160a182d501660b0c091414385aa02cc09181c3005e14340a6814304660e72021c1c5047208dc2a680f1008508ce1cc836b0dce098c0d0816b017e147c29d8d43049a0a5c64b8d19029f351c0c441438246143416a80b3005e0e741cc84330dce098c0d080c5017e050c0a780df01c60a4ca22414f817e053c02d80f4828705ac1b5839908724f741a88675049a14ec64b80e30549048e28686f70dfe066416a80b30716070c01781430466079c16f91b1024636cc8d780f11842284a119c2c906be4f7433a81690d4a07d446d8db327b505a6164835f1479050e28686f704c60b54059814302d20e14078808104664b2c152438582d2050c0e186a90a1a1bdc13186ff03320b54059838b06be10cc17085ab03d64d2c11b42e184c601ec1dd84e3003a0e141668cd31aba0bba0b4c14303861aa428686f704c61bfc16a80b307160d7c21980e502d202041e1416981ca090411f81e903d609940b489170909050e28686f704c60b5405981c309a2050c98d91b3054a03c461994751155050e0e1850d0dfe066416a80b307161344455948f01e206347a48c3305c2065c14a80a102851216072823f003237046ad81eb250a1e1c22f8cd288eb153c2d541c78d02036c6c881c705d911961af839901ca328411f81e904ca11941668dc10a76245a232c38f0732036c1a88697052a382a0e1c2d50166070c28684458c2e0e76380819928b905061cc86cd0d2e05021c7c6210d3a382a0e1c50d0dee098c37f82d5016610cc0e1838f06fe340c51781e701e216ac11f438f8592098c1c5835f06fe01ec51781e72362245c27187f886ff0b24131819907160d7c47993dd0cea0dfc35180db02de13a421391eb25410dfe164838b06be212467f81f503e604fc06d837b8e4601120e1c37b0a1a1bdc13186ff05aa02cc1c5837f071e0e742d592cb0af60a8c0e183c2873b0b54059850d0dfe0e2c1bd837f071e1bdc13180e507850e3e16a80b30b6622aca4780f118663d2417084b11be90dfe1bd850d0dee098c37f819905aa02cc1c5835f086600bc1bf8081077601ec27186af070a00742e386c9059a116c001868d05da0e5c1189337071d0e5e20784a1103901ee04083bb226e457c31187870822109c1d780ef015e01ec1328d5a82d3)) (q (ReplayFast.packedGroup 6 0x154412f411f8666497a08cc37906ae154a062c36d23ee02c413940b38b9e173453840379246047a017c02f09e6046448684f3006e129408c84bf0986031201bc4f3006e02cc135832102320a3201bc4f3006e04644c04037894a00dc15994c90232259c2188946806f02cc2798119006e0c8448e40b389e6095c1358147039202cca04832b0801095e0a38119065222da0a3c1470326072413181190166502419588de828f129405982c3006e095c13d876b06520464490814685670464990427b82324c72135c19304c7046446541c989e600dc4b7811984ae098c16881c9056600bc08c84f1166233341c2411982320724159802f09e2299a08cc2d1039209ac25280bf0166037c159802f031e1374417838f151209ec08c82dd26a207a415284f10bfe264c75b8b0285a30724159802f006e13c459b41c9839209ae159802f04d613b42788b2484d7095c13182b3005e09ac16f84ed05a22c8216fc4a501660b0c159802f09da2982135c03704d5072601b84a505be066428686ff03910b466668b1285670ca4131c19909e2098a13dc36d2259098e12b8943006e129428686ff1752072605f82d12775047e55f8601156d02ce059819301660e6c08f827a829f45a4328411f831e02ce059811f09e6232a059c0b3023e26440cc82b3023f13c4279814f023e240a0a7c11f029e26bc47f8329094a06641d58ac3156e2ad416f826309860ea455f414f823e00dc0a784f3120d053e08f803711fe06641948ac4823f13c4279814f023e35944a3414f823e00dc4b7411f816612940cc811f1aca07240a782df195e2e220a7c1c9023e359405984a5029e0eac1948b17161231f426184472331053e6b28199094a0eac491814f16ee4e9c26191988393047c6b281c9065202cc30541c9833200dc27686ca823f066405984a5006e047c0e4832f05be0ca459b42df817e0b7a197c0bf05be2eb20e4c199016600dc0e4832904d713b459341c9806e13b45ca411f833202cc01b811f006e2e9c1268b8b08860d3a08fc32916660cbc58e4037805e13c408f80371669047e0e4802f006e047c2788b34823f00dc597811f006e189a08fc037031e26441b884a505860e2c01b826b0a1a0de45328b19057a314c19284430ed21db458084ed22321f1c59184b7023e2ca21c5c26b006e2c1a1b8c03701660e6c1b88990870b13c458d437186e202cc01b88ff165e0cbc01b8b1886e300dc13580b3160d05a615b84ce806f0ca41c58329070a063c252839706e228a40b482d504d626845d18b87073a29e401b88771582037c16e832116820cac50b8a06873b1e642524397865209ac4a1438589e20e121c7c4dd023227a21c5c26b1a550e161948ba904d72bec27884f304d50dfe27e8c1a86ef0e3421343658af60c621afc05902950cc645284ea863b03c40ba430992ce21dc47b42f388b24f3a171c33529810b867ca8f9304263e72161c0c10bee0dbc896425789e20b0c25280bf04ae00bc2768b3516460b7e2f588d705a311dc51142c384ae00bc31342b38652268212bc4f10565072625294c90392095a159c4f30566287413542b384f60acc1948ba88567129405f85eb11ae288c23b84ed06522e4213dc4f304f50a36194891084f70ca44934257894a14340b481a083070acc0c1898c829f053c12b8b8484c710fc2218aca84af10fc5bd424d9246242a0e3c5ef01da071c060932a848b1acc1cc81c501d235a443385c70be60cf4001912284670abc12241f787224eca0e7c3451aa1062607181888393176c2cd41c78c0e30ca0e2c0b9066102ce16a80b283871ac464041b5840a31aa0d6c33f17dd030e0b780c2831b225c0534183856626220bfc17f287e097475e417fa0561c7c84141738ba6348a0b5c2b913dd05a61b8843482a70a9c0fa8786829f111c2218b76828f239c0a38908822f255408b88ee828f06d446a414394c629dc18f8a6c82833eb483b847f20d104f67e590cb08fe429a09dc153297e454c06541238f0e1712090c4e909cd046e2e380031039045e666893e8227119c40e40e580be4c62070c1711a51036e238817e814730fc83c82271d01010e359839901d20d9c06080db28fa227a017c043005e1acc16a80b3073203a425280a3169e036e1b382470182037c19882790aae048c00c40a385aa02cc021850d03960382017c4a500860d9c16a80b3048e4a5c28682d5016600bc02181cb022613c428682d50166010c2528807039621d2021c4a509e213cc02180a301b6291c2768c130bb6304206dc96d0bb625ba051c0e501b6028c02182d50166046c1b48a47022e13b41bc8c11152e498c171832516b60e440ce8dc50db61d5208dc4f30a1a1f14518896c81cb028c0728a47128503960518d2a81c300bc0d040db89e200bc06d8a470e49036e0518043005e143406d80e101ca1b8c4e640e58f9a2742070c02f0965036e051802f0a1a1b1425987cd139903161d5892c814713c40cc80432992230a021c043094902660a6929880f7190c3ae404385aa02cc021850d005e01ec5238147034101ee02182d50166037c017850d00f6028c0d0816b06d2031405f8a290bca07cc07182c90a1a1f2415284d7289200ac40d8ee11e8a417404380db01c216cc87385670426351c1c1809881c307cc07182a505be01dc2be88b481b70e4494280df1a62) (q (ReplayFast.packedGroup 6 0x1cc41e241c380a206542d093750cfa21e42f0827b24fe070c63c8c95059a0d620e1c5a126ea171c001805110f219f43c685130386283422941c38d6211b490e8091038516862c48051032a0dbc2d080b9038116860778051032a16842fb82c307464c2c08f8345150e03e4189889c8b430dbc0ed83b10bb619cc45385a102da08fc9b092f08bb70dbc02886c30d7e144c2ed8479223a11643ec85dd8ade03220e0c1c122e6163a2edc5c7000601440cd803d0252049423680170385175e1b786bf0a2a01422e9c05106de17dc28a913e8b93067c02845c39eea3d3c0ae8e348ab706540058009270a03d20e7d47d06de1ac435c8277023e073c2ad93310cea34ca2d6ca33057e2e422d3c051255a169c09a8c168b4f014495689c68b370864521456f82ae057c0ad8e368acf0cfc12380aa8ac32cbc1948ba28aaf39fc0af8e4283b749fc0ed83c08aa70024006884c8a9b138422e8c19003114e611782f08a5b15548e643c9879209120a7c693029d147e2f3838d04ae507a26ac61b0b3e4f42264c7d109923ae412d8ed28993096412e90108967311c1c644859bda09da229c4b70965103e1b586ef1bb101ce039824482db103c0b6438981be0e2400c416d82da09121cfc81d24fd0e76040848486e311941e14193832606541e542b980ce4902159c199079509161228bc5056613545be42b3833e0aca122c2b3073a0e7c15982b9033e2df412286e5106e134c3c68370848b2f0c159819b04890e7e27d8bae86e30ca458642b985660ae40cf8b7c85730e7c15984c906e22edc4d2845315060ae45e284f517861b946988cf088a70acc0cd844f125a17dc28f42b986f20d542298a1505720e843b49119221a4dcc9d38bb5019a10b421785ff0c1e2b34152924b20d113561b889a5065a114c50a44c989aa24b42648bc505660c941948b47161a0e541ad851e89ab066c15944c989fa2f0c5da8371134a0acc6b28acd05862a0c6668bc10dde17ac33c4453873e0ca46788b0d033a2b346b28bb4880334347bd439d833624b200dc12f00350e1632190f886bb105c2e0835c86470f04a7883be848b13f449641e98f5215640d5918908220f020e5c205186631620e2c6ef0f7d0256031924080870d9c3598d35038a0e640218247048a03a4433914f0542025430f845319f607a424380651052072c0cf8323070a0e745d4891b119a23844b4893b057e10f40998fac873b34d402182450732071435980e910ce453c30f8cfb048e0d9c04a8453090e072c0cf832309f2244c48f4385926213e44a4432389fa072c0cf81c50d660e640748867048e0a84122804306ce34d404a8453090e07a45d484fb14420c8c5a841cb838a1acc1cc80e910ce091c150824500860d9c69a809508a6121c0f4914f0c3e33ec0e58d5f073a1004191838488a71ecc2294445997a4bb20b6c445099205b426a8e768a3f13f45e1450f84824e4411b44f389e6292209bc135026e2652286c52b2a05142e150874f054914268458633211913ce519866f13f1121e1c89362887f067c0cc8487033e014421f44f18722332a273c4e7078113b653f816502be3d32273c03d223913962728fbb02b639da272c15f02ce3902225c5f114210b4631786fd089618a41684397872e066c49344e3917e52e449944df91aa234419688df1a92292a26ec9a10dc22b0226dcfdb1d2e05547c54219865a2e8a105c2191c4e3c6c1058f0884330864711820d1c4108661128218814b02943c544d78b82109a26ac4c907d23a2a268ce89085638aa267c0a72952509c72e44c9888a05b41f983e71cf105b61fb83f502d9131629c8314888b193ca2b83f907de427a126c44517b100de1268037174d046608c897513ce280c6b28a0a823327c451588df148604644be44b38966281a261c473039912fe23e847f1fb112ee6d9923a896f0cb41938b40851b0a348b744b3865a0c9450044b18aaa17e2254cadf0c022bda222c44515aa18145e644458c061804567424d806e0934562438b943e25f45158a4309ca27c208ec34b023909269c187a90d85025612480ad012a10545dc434f86522cba168d097069e11141688d6b07150d3e15882bd069d0e6e84a942b211d0dc60ca837103260e6a24fc49f10fa13aa252c4a51ea6058472344a582b6055c71c40c98192059c0b28e2c894323ac2e7893a892323d45a58936887304d409b899886930d2400282ea87970e5c1b8c329071e014421f84fd06e213d427c83cb148e10e2243c4fd06e112162d4823e88cb153c2aa865688a70d9c1a88d5b13aa02e419a445195ca2ba431d864321e90c0e7f882111ca507560ea8302866b0cd488f444fa696534a0a2c40b239500be0178144889700bc5754051805e0142162c02f0589034e01780d2888f00bc4214445805e295a221c02f089510fe0178c22887300bc5ea4435805e114a219c02f08a110c601784c4880300bc5b543cb805e30221ddc02f13790ea60178956874f00bc4e1439d805e2e821cdc02f16f10e5e0178b9e871f00bc595438b805e29d21c2c02f14810dc6017896286db00bc227434f805e2af2197c02f15d90cae0178c1e85bf00bc5f942dd805e3092168c02f153d0ace0178bbe851b13349b4427b801600240e280ea84d74be413b42638d3a37e212fc09503e1095e35a86b7003907261cc8ee8828f) (ReplayFast.packedGroup 6 0x22e5d8869b0cbe4f0420988a2810b022401f8c6924960fec042858700ae01a40f380b104ea022c14a829b02f5022e2ae803f000a492c04480b104ea0f1404281e70b0e015c034819301ea207c138833d0372022c04c80b6811731a42c3805701ea064c1e281e707f601a409d80cb2532022c06190d7053106e607a819318d201a40dc82930196022c48b90d706660a6490e918905dd0a6613d81a0852702dc94c84a3115109d62c38057084a03d20bdc0f5033e00fc0bd85dc833f00fc2ae8005112205dc0eb812504da2b22058c0890b0e015c07a8275000a157401f884f18d2492c042808903ce067c14d829507f6161c02b80690bba22440eb826d159202c40924275800a157401f884f18d2492c042808903ce067c61e8275052649dc24e8856852702242c3805701e909d6002855d007e213c634924b010a02240f3819f05360a542c3805700d205ee002819301ea455c0a48351002e09b40bd419f87f631a42c3805700d21944137832b04f6145c0cd819301ea067c0618017037e032c9ca8269801e1be20dfc26f084209d2061c0190e46052404683c5243a1772044c03f109e022414e82690ca209bc19588670112157401f884f00d231a492583fb053a09a4328829301864da49a28587003a0f8c14c94131f3209ec28b819b033e06fc8ca86f884df114457482ab0a1106fe2538ead037e04a2134c587250e030c9b4808905260a64002803f18d215742c380fd10ce06fc0eb826f143106fe1658891275902260619369000a00fc63485870aba1f940448269083e0b7424d81bf0a0e326c275888903ad06fe16e80c326d209a404280890fca161c05c8a87011e0b440df83a30bc61a145d842d1800a00fc634924b26d2107c24d87e507f6161c02b884f1562293c9a1839505be0b442c3851f150a09ec37d42df8d9e112a168c5dd024e066c168832a85bb161c94342698aba492c061936901120fec2c392870fca161c07781c1a6fa4e1c21384ad08222f4a044c7e50b0e022409f9286811300fc63480c326d200142c3806900320224985928701fb1274251881c8187001401f8c69018611b407e80fb0e0e219c16e40fd818600fc634924b07f602142ae858700ae213c16f829d05320a4c0f3889103ae219c448800501fa2b2413483610ca2058c0c181c106410b7e0348005007e31a4061846d05ba064c07542dd8b0e01a41f180cd078e024438d84eb04f6141c1d382df05ba0cbc3078387086d030e92583fb0b0e015c2ee8085000a00fc634858700ae492c1fd83ab05d20614034884f060a20941a78103017211e414e829303ce0c2c1f1835104f6067c06182e709d616f4328845106432cbc1948321167d0d3e634806900321f64048845525150c2e634858700d2219c14e83e30206128c06184eb0b7a1944228832a85d30a6418587e4858739ac73786371ce10aae57486370c7a424213dc58700d2283a13ac65106560f8c27f88a8849b15d428a88d30a2213342d586470d761e0c23493ce849301f403b801883bf219c15241db8c06252a0e1c0170249069e0068013010504660d88774815b4f141ef400f801e02b41b780510a2a491435f400f801e02b408c83d300a24ab441b82c30c5217dca6980f101e606540cf81c303b634646fe8235048a2cbc1558451034e2ba20edc24900a104660079129015a17dc2ac80f3023e00cc9be83a300a2077c28980f1033e04642298dfd113906b648082e9119104661a289e5062e50bc0d6400f815a0dbc0ed8051106e02b40788051032a067c08c80ad01e201440ca819f09ba003c229411980a2066c95681188493066c956859b04920466229832d001e0462124cb9913422eac5c381350a6d077e056836f105a077c0edc07d0102076a0efc0510336067c0ca8837255a02b441681df0b3603c4229800f04920e2c196824b89ee2e42124c4df065a0e5a0efc051033e1e342c441cf8952180c42f41c3865213720e0c6410c763f740af90e883072be40b3815b1f5d058e2ab81671885047652a85c302b2058c72140c9830604d405440b9802e004c07540ad80a20dbc05685d30bae156423891c103be156c1e240ad8b920144956836f0d6220dc06480f5015a030405c81df03b6070428981c30d864dd4235867308ee047413a93f1039e14bc12481470496093415082a506824f3a126c8250b9201449568629072618d41a780368497014441288370b924ab400193cf054a0e4c01b834f0c7643140b28f78849305b411f806925e245e44bf889c839f105c1ac84eb02da31a411f41c38b92032402881c10a2603d40ef836f017203040ed83b1012e065441b819b255a1ac42e385e10372000c275921d08aa116422b81b1003a0f640e1816c8383172406480f503be0dbc05c80c103b644fc35f878d0bc209c433981c10b11070e412857b0aea0a941c98037049a02a40c194b90e5a1e0427d841d0c76263a0e0c359048103260288195106e066c956836f0386073c09481df0b12070412485f705860e8c8948427261618a407c824b278a06ac0644249878a4da46a6824083bf0dbc06081de839f070c028819506de09ec12485a1039e0f149b481df0be609da0e7c051032a09ec41b92ad06de17dc89f82c322520304213930b111e18a407c81cf125203269e084a5104a0e4c06486350b4d16860df8c951a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x82610482211cb5147e02d91f0884736648348423041e411a211d0690436089c11480a71cea108c84f451d8a4a1d8c1b643cb887e0f2a153cb5f054d0cf680b833c8a13002481945079d3e436414c90ba8a0b124c36f44dfa2e23be201dc237047e00ec9d8432f865e0c2a262c5551921130622e87e2897f1ba461544bd9cde41e41749080839f073c64344ada49630ec1ef436589520d942d544a98a9e16d204dc09b095236f413d8c4889530ba404c8c508137026c626444b88965292240cfbf09024302253c54f1095129666e8906872701541c942e198c60b82058cbc928c23242044c0b1011107860f092610615128e61a821325d11286012821d00e9126e545849b154912765c280d1133d126e2e68aa0871f15c41c744918c6a16e4142856d0c25120e68581c91ae111ae80c8515201911a64ce81331675114604093ea87e717b490e80118a4e0fcc00883de834b33d45fe410ba90a442204dcdb904ea3752003c1a504c223dc04d810b000d110e74790c704ea0a648718609215d10ee21d8e8c88833eec7e082991c8910ee14c90ac886b29943c68a9688672a2c27c8aa488630d5ca36441d85de436c30284a8882f471c8128f032261103e27f879713c61f8a1fcd0c5219e0aac85040b78a62149c33480b687ef13dc1fac4fd18210fce29483b7082d05ce24888f70ba21282059cba9016629dc2e7817317b10f861fd935906460f821f8cedd21c2106c86143ef9cfe1e4c74643ed8b4a32821f5c06902d90e16320838487d30ccc95c43e79f6e11fc83a43e58ad610a431d80c483174624a26413d827a062c240847d1f710f461e883e50902120c79643e590823bd21e8cf311e8611fc77d43b388ca52ba1c0c38107663cdc1498f2e876702641558f2a87033cd479682951e790dbe88e949708f10c861d98380862f356430a8d0685671ff4a6b84ff103a514a0e5c00f160906160c28e6b056241a20c2c29305d239a209dc08f1c9a04ec0b38ffe82f31f3c18640c5858a0c2a047c32107fe3fec20590010aca0f4409d8fff02be05947ca8f5907ca016407d877b0f360c5c23191eb262e023c09d8fff02ca3d640af8f9501f60c84205900107a20ffc7fd856507ca1dec3cd831708c647ac0bc80590066031490492710efa1ed43b28019014e0bdc16482ed0ab21f5420c930b056616ec1b7900729de147432c8ef90346072a047c13b1ffe05947ac815f1f2a03ec190840b20020f441ff8ffb0aca0f943bd879b062e118c8f581790066016400c86951a4e01540278fe91e020614047899722a90f961e880a706420c1c21580f11e010f66027842b065e09121e8c47b06390c8609d8fff06423fec14980a6877713fc8bb4321814e04ec7ff8099246a400216dd4d70fc50b168ec832082771c0c09d42b3a4a2400c21482c4827704ec2048e4d02b605847ca8f5908e60acc0e6413b82760b6c8008e4d04ea029a1c7c01506021eaa09dc2db2002029c14a8ffb0066017409d808285b70eec72682db028a131c18e42db8776393493392451eb2401417882db071d0eee1dd80a6865f476419743bb87763fec2038298879f05dc9f143cd80120f0a1ddd235203a3e54726815524ce3d621d4ce8521a20b4485143a7949a13f447143a388ca44d21cbc1e707390b7e16f869b08950e4e3e7830a871711e41b7c57d03550c264a3830912050cfe19f93ff023d0d86019832286b73b3c76b847f1d5d0d460c6817f0526132213cc36704f10d3e433883e869341b48258207201d01d61f28074867b0f942c8433b87ca1652197c3e508850cae1f2843486430f94219431787ca10c2186c3e507a10c2e1f283ce860f0f948e1424587ca0f32038c07104890bbe220824480df01bc12242e987ea091216ec4bd04890b461f8824485630fbc12242ab87da091214cc3eb04890a561f4824485270f9c122427b87f2091213ac3f7048902661f98244810b02640424271872a1312136c2250875051e2bd814680a3103c028426790160142131c33b069105162a7814484a7141413141bf86b601420dcc091155906c612b8624832b095c6ab418f831e0ea40ca88c4831f063c0cd83ba8343305c5cc8a9b183a33345f6419f9526301c6008b8d199a2f7a0ccc54f0bd90646009874c82f70ac415e8aba8173163c05c81268277492c11c40c3a492115458540bd8982091205bd13f13f61aea058c68f08fe11f47da4099897e3f3c24190e481133eac347848120e502167de90ab090242d2034c03f0aba0014034858718d2015c04480850fca03d405883c50132099c18380bd04da06c44cb82cf062e520c81081a106ea0f8a04cc0b10132001401f8c690112161c02b80f5010a1f9455880b70332293c12880ca816f0214558855d007e02c40448005078a31a42c3805701ea1f9403492f108aa48ac0618019016e023414c84ea818704fc94c40b1800a00fc63480890b0e015c07a80850fca01a442780bf01821c8c2128ab1037e3c3452780b108ba0f8a058c58700d2030c93b4099800a00fc634924b011215742c3805701ea02143f283fb00d2007404c80b1017e030405787231562094c22f84eb149e030e13d870507c502c601f855d078a02c455894671e161fa4186819f0bb902c62ae803f078a115c0028267060e09b435689970faa177204cc5870112015c07a84210321) (ReplayFast.packedGroup 6 0x3bc0c980e31d1e18ec73b8e7f1d1e10a40b680eb17ee193474840eb88324c2c24840e38c36192c32393870a2d01be03183dd008e39b473f87611d1e18ec03180ef1c36064c03780e3083206ec9858e8d249645a4075825d29123a2c13f85d50e3a0b020ddc4ff01de011c7368e7f0ec23a3c31d806f01c6018c6278c4d0326207422a934b270645a42c7827f0939038e6278c4d17b20fbc0dd82b280df018c3b0804701de004427f8e6d1cfe3a3c31d8c4f189a45a432884b3103a161c22a8e5f26960a1424e4047808e01bc03980e304ea076415680ef00c61d84022924b002245a425e90e31dba415c6eb82ff01fa43820ecc0e304ea01cc077804700c61d84156811d2696492c8b484bd21c63b7482b902904b2184a08ec80106e9038e039806f01de011c03180450ec236ec83b8ed7218e492c82782ff218a1554071811d007a17b41e1841f07760ab2071d0c51b7603bc0318045055a0acc07e81ba808f05b4221829909b6011c313904e808f03bc221829901c619ac053816d09b6153c0cd819303b20d0c865804700be08740b08f74843b073411e9214808f110408e804726aa152486440e382da110c14c9077043a136c0778ed70092064c8b78f5d209e16e4862842705160bfc20880e32536431a2dcc44305324d2c8b78db91b76107c1dd85b9103a20d422c83f88b73144c866428b9eba413c8b78ed720ee4314213930b05fe104407590c70b2a0a2a10ecdb9043a0844053904f00c2219226dc443053203bc0b684db02c605848668f75000e00f4985870689b71934866444382da4274221843b09b6193485844dba13a03bc768906b02da01cc26d900d04b216e2309c63b23b516e630d8475215e15ec31d91db2091136e84e84430876367c6ce819322de4d2c20f83bb09ca058402f92151edd110e0778ed120d642740b685c70c82106c12e84db17b201cc9c3851708863d74824933b0e4242ba221d09d1da205b480685470c36110a26dd06b213a19042e380ef1da200840c985b90c96145c9c3916f09b640342c7807304fe172a2dcd06b01de3b4412e909d0c82171c0108d9d0a9e064c85786532676412400380610af64c2c07588650b6209fc23582050b95124673f8e6d1d1a3a3c73b85b90ad610a41b687890f7a12443098e5f04fe2a1a318c4a90c290e3e32d838e8c4f15ec23a462580b64b8a1dfc3bf12b50abe1578ccf15a5188631386210c49189e31090f88c4b43fc31c90948c431884318863f212d188687d8635211d187661a828304261d0c3ad882a8c3715d423a449d9c3639443ae8e8a8417515424e820a82d72afc0b58a588c2f3c645784615a1ee0b7411e8c16806f0cb401b45f785ba3f4a0c4cdb30bb903960728188839317dc0e492da89b711941e0441d88ea15ec2ba82a50bee0e9456c841d15e11126036941504ea136a1f0c5e107b90cfe47283e086670ccc19f41bb8c2a11240dd46158a2a22b4008402d86ce00b404194330031142686190771e6a30d482743f5817a0fd21fcc7d902390fc60cd80fe837722b42ad401f9da20a5476e40078a2a066c1f8816d22de40cc0cc8449003e00e40bf827715160fbc037807307f23b5c0538f75218a06ec003873687f310ec14c841b1da10fc628a80f307f22f248b7803324fe05fc13b8a8b07e20a54768841b21590fe607985151dae2f241fc44498c9a072c23a43f9a13a41dc861916f00661594053927f10720fe48b6863f0f5e11221fac19b07ea25421dfc5cf06fd028616e80a10c2908ae32685b480230044284916880230efc413802b08aa13fc04d84eb00220f042f6800904550efe8c983bd036e0efc293813902d9185616e83c9213912ee0c984ba8b2b14042ca4123803a14cc091460f97f634ec4d8422b8456026c005888c8c1b05c4895460b89fe11d42548c928c1317f45138374847f13fc326851680d308fc03482408c0f31bc9b0460398ce41e2155c6030c0e431c15590a28c0f026414a90ae8c07438c859829321a10f2e41e83ca898313041e544bf897e0f2a1f0c3e10795103e20783ca8907120c1e5446b88d60f2a159c2b307950d861b083ca8bfb53641e542db85b60f2a18bc317079517ee3f183ca87770eec1e5436f86de0f2a126c24d0795154e2a983ca86470c8c1e541c5838a0f2a273c4e707950a3614683ca839307241e545f79a160f2a1bac375079517d64f583ca8be720ec1e545e590260f2a2f0c7fd079508f611e83ca858f0b1c1e545db906e0f2a2ebd11d0795174e53d83ca8ba330bc1e544ff89fe0f2a263c4c70795133626683ca8997132c1e545cf8dde0f2a2e6c6e90795140628083ca8b931b941e545038a060f2a28bc5170795144e28983ca8397072c33445c38796341c2dd8d5887374ccc36c438587360e1464790d28a2314441e544d781e6068e2c081a309ae00722dec3cb11461302161c281003a17042ec842684f712f4161827504f641da2d5c02b0225015e2bf805684cb02ec13287228b4f0a94060914f1a321f241c8820084cb099490945a59d4218ec74445a1885215ac19745958732129a089c1132705164690a8f6c8ae320841e5419b83360f2a2b6cff702ce53a228ac5150795156e1e5851502d9156636886cd0cfd155e07890408a5318dc84b4525a42a060a104c315059e0d7a0c3c187041204ea0c3c227030d)) (q (ReplayFast.packedGroup 6 0x107c9c18003112a13ac22c845706be0e34008802d25b2018c155803301e20e04035805b0b0a020c26a80eb051213b2050c011005a4b64031801f055600cc0788381087e064c035805b010602840f3814d02fa10b4217909d016b057c7dc40a1802203c401692d900c60aac1c081cf0bb6038c05080b51381038e0cd81a480d70044078802d25b20a9403582a5002200b496c806305560e045f6842d016a1f4c4c540b581a210b421780472139007e28b8011006603cc071808314a6047405a937d26164f3c00c801101e64df41028063005a4b6401980f1070210640a7817504ee0d440c0817b078614f44fa801f1dad05ee0168f11076e05ea0c0c2dd153505ee00880f301e2064c031802d0472068c89b92db05a619843ac935528dd053e0168f11002210fc0c9934b0aba08bc07286f90da6053c44e82cf04e1053e94c9183029902d608e801101c6294c0198083005603cc078841f2706207422c8249016a0d3c90785db0c51050e2348b97133a2e7429b8b82823b17fc28b819b032600b42f283cb023a04964ad88cb165a25ba08ec5ff0326047427e84bf274e273208ec193005a1fb439984fd097e273466a8c1a81c7145c008843f00ee016402d80e308a60c642f2802d2576199490b849281c7038c28b4109a47e0e4428540e3805a3c44008805b00b201dc21f831908a5030e0cd809b017b021409e86430111026e1bf895a80c700440318bc90c36191c325851701e64e1a031c0110066189407882a5005a101403580110066189403180f1054a00b404d8f1915cd026e0cd82a5008e026c1d24063802203c400880330c4a00b420282a500c601ae16e80a11e322b7a031c0110066189415284a9005a10140318f190fa618541778bec80c700b45734057955e0c9455d404785ba2b9a016c01109fe00b45e4814503262fc422a8a5300560eec05e80c3294e1044071402d802200cc023806306c203cc016934b07864e0c11c852726fa48ec035402d89fe0044031836100562fc422a8a5309d62074208802d0ca2053c1c58570805b011c008803309fe2fc4041823908aa018c1b085170056294c40e80e5032618341db86091146455c27584110bae10fc0cd8057005a19dc17386f9003a094c09086d304de2e8c08483091191042627e8aa313922fe43f38af280af0044023803309fe2fc4041823908aa018c1b0802b14a62074072860d0c12228c2eb80f301e210fc0c9819b24360aa42b8811f00ae1114980826f035a2cbc27e8ba5063e2dc2072c00f26ea2ac2031c04709fe066c008803300de018c5f88193010600ac05e916f047102f627f8bf10066183430488a322a9018e0088033033601bc1e181cd0a4e01aa023c19b002200cc031804700df115407f4047802200cc02d8083008e079c0c9806322aa07ac035d2ed0bf5018e008803300b6020c02381e703d6064c529822f09fe0d8428b80df087e03cc00c802b08ba22a440e841125da09dc1a885710bf606ac1b782f1078614ac900826f0ca2050a023c01109fe011c1b080f300c6115492584aa80c713fc01983c32706149c9be92ed0955011e008803300b6066c02381cd01fe17ec2568aaa808f0044019805b010613fc22a8181095607bc9764011808e03d401c819b00220f0c5c9852702da0f7c9f180670bb90046008804701ea16dc031816d249640946a3826f0ca2305c02382dd0c2d018e00894c700c606648668e91053242c2031c011298e011c07a80392066153c2898721005601bc391806301ca4fe41524063808e03d401c90330a2600ac03787230e420044a63854f00c601ac05e8f1901d72b9c0508ade817b011c07a803920660304a63819b087e061404d82dd153605ec318409b85ba0efa035c57b03da16c2031c04701ea00e48198513005601bc39187210022531c2db8193029a01ac2bd81fd08ea08c42f281b90d52064c0a6806302121772031c0f500de108421f8063268a1f841a2833708da0bac44e406f82de116493b40638a9e03d401c819b0e4601ac2bd801d08ae519c93b812519c5004602380f50b6e00e40c9843f09fe11542f0802b0022153c81980c30c164b2c93b8421018217941a0816f06961f842ec8973113213741928ab314de2d643fd8b74802300ac0b6809b24ee0042023c43f01de01bc3b08063008a00448b482ad09fe00ac02383b922ee047420f809104de19444518286808f01bc1568047017a07141fa40bd80de492c0319169269608ec3b08047087e02f487b85ad04f5038e2bb81aa80df05b42a78047032601bc07183c31b6606e2071c0ef02da064c023806f01d6038c0dd81b90a9e053436e81f70af6079c2d841bb81de05b40c9804700de03ac07185770376017c0a6921502961b741c8831108b20a8c23c824f035506ee02381b982c60a4c272419983320ba415890a8833339f41498e8881d705b42a783c1033200346d983f905d20a4c71981591c8101be0b6854f01de064c27f806f047a17f422a857700be095c02284eb012203e4075800d077248a40f18311037103ae27f845509d6024402f88a303d21c1c1b7406f82da153c02380ef0326464c1e1858f00de4df421385710bf610442bb8bd3245101be27f85170a9e064c11f822b0b2a12bc05e812f137218545f285371825011e03780eb000e011c74840eb80de05b40238e6d1cfe) (q (ReplayFast.packedGroup 6 0x176c27f819b001e4b7c35894a50d5e0dac33e91870b8208dc454873f01ea52fc35e91e10292177201dc575001e4b7c01d94a50d5e0dac8a0867d0b82010428988090faa0baa020d4a50cfa4da201dc57508ea003c96f80210326032c0208551028e07440eb803b0311032e00792df0aea033c23a4035806a070c06540cf8042064c2ed85d10d6216242b0889d010208dc0f391b703da0b1c8ad85c1033606f40e282e30bba060c0b186c30c8211bc06784ea838b36cc0a58bb305e506f609490fd0bba1b0c0a5833902064f3a0ddc06f0ae106e6a6a8025205906c607980f104bd06ae079807f03330d3c0f841859a2a13342db406980d205b2090c199087e04840bec5a90b1104862e68199087e04842e9889c8243173432a861913ae05f42e380030a02066c0cc843f0be61b5c0c285e70bde17ac1c681b106e6199409041858bca17340c9817d0a0217d42f984090aaa34540c283c4834f140428b4199833202040d380810b5205f42e685010bea17a468a8d18834f173428083ed062d06662e684650331069640e83c4833317342808317032310fc22941858b1e03d20c0c4f30a363e247b48eed1efa111c7b8417d887e1734280817d0b460c5c2d4845282fb173432b417b86522432091c38d024505561bc8cf8829f1aa42be86a50722124a09cc6a90afa1a94332831282670c848a040158ac6164c8ee8014825b10e45b08133137d04ae2ba9294823b118493b410798ee39fa075c6010c0a241a06dc4ff0996145a063c41f28a5007e06d801f018e0a6474b40dba1a642a41688e88818f0a5400f40ad815a10fc266847308e251cc2c440ad8a2210fc06384cd00560ee423385ab24ee02b42c440c7868e0ce43d18588815b11cc23880db195609e2050c4d30043008405680a1087e158428a80c71ce6190474440c7899a066c094851501d6190406340eb899a066c094851502c23daa012c0250f821ce425040a1887e0282064c5150cad02b626680ad033604a2056c51500423a7c0b08f9081431454a0885888043020421f8588800302b401082990562431400080a0815b000401090a105d210ec050c5150a0d01c601c903306c62e4a010c0011cf63a0c149843b0a2a3a7a000c0eb01420324056924b020e417c000821121150006925905f019e001c57f81511faa000400a874122da01c427f848b098e055493b934b1f0e3b8c8178c39004214f429381bd07be0b540954071800e2bfc7ea807108e605547c34107a49603ac05080c9015a033c2bc94c722d24d2417a80091726131c1dd84210bc24aa46308205020e0ba40ae8fc4820f416479f90e9218a2d0c76f40eb814203240678073904e13fc0398323001600241ef81070a4e0ef48c484e6819337a42a786c0815b0284749854f0af202b409c83c0815b15e42a78c57019e531c8b4924b05ea13fc0048e631c520f0c26383bb08423a0c28b8e1d18c24aa40438e99040a30b2050c0a1000e032426387ef0192131c9a58e550a86125c72384950002122c27f847b18ae162c06792771c3a492c0148e6313fa00543a0916d037a0b541c78e9b24d602b2064cbbd1cc63a0c1568e2915fe05448128e4700023a64180828f085a2d6420b8ade8143001c13a851521b101ce1f9919a80e30f741ed8527079901ae02e8033067d00462048033028a47349c1852725da145432b84830021015e0b28f7e808f072431140118a9e157400880ef01e644d402b804705320a5474b40478c42029c1d48e8900e601c41688f3720f2011c86740578c42007c73a80a7075241a48508f2b00e601c4023c2890b95007e85b82751cf9004689a8007096a00441db854f0aba113c310802d003e42ec85b9075217a11ac76a821f0a8d007e3108295003e43e4847903704b62a3a016c0a7112e2a8200fc295085243ea008d16f226a149c23a862117b209dc29384750336259c55084c9031a027c14a8ee4800f0044019802d00c64b6400f916f078222b4079835104ee001c32b85170a020e8c3108aa0800f004400f802d25b2001c0168011003e22b48b792d901e60d4413b8180803f0044079801f270e144c28084d9032600b496c80630142015c02381ef03ce2a148af80ea808f018c00f8513023a015c0c984d90a0200440799387014208142e3802d25b203c41c0843f0472080c0d9884500d616ec163862d0bde157c096814f07060324023414f951a2b641198b82825b018c008802d25b20e0416e812d07063b8413e905c80d7064c035411d8326007c280802d023a053c941857d00d5053e08e801f0a260044079938700664e0c0c984d90a02028402b80f1005a11e492d92b700d6124c36a411d80c6007c289801101e64e1c0c984d90a02028402b802d25b216140f386a5150a4b6c075c1cf0555015e01680110326053400f84d90a02144c0799387014201dc019938301e210fc02b83892532227202bc063003e144c01680110326053496c80571f7e3f3414a8fda80af00b40088193003e144c07892d900ae0b741c1813680af10fc0088063005a4b640788381032611a402b889b019303444e040a1802200cc9c1819b087e00b40d380830976016c064845301420c62064c011005a4b640318033055619540ef80a9019217da050c5bb0afa0e2c31685210321007e00880f30066064c01680630056007c05086510b8e) (ReplayFast.packedGroup 6 0x20e1028407254e15ec041802f030d004e21f80128107081405684072695004e04484b7005e004c041808503ea07cc0e180b9014708140514083805e0814041858103e6070c05180830173051c11382210275028e3fb8596810b0e44820818703ee0a8c2a885770f0d004e017801314be028c04480af044e021410a815c802712dc1d58205017246cc9f9801300121624164934d29160da409340b9896e00bc1d582050b2e4fec61982c901520d9c0cd80f5001e064c05c8d90815308140d440a3805e02bc1d5820518b6020c6b882c7099647c40fc91c50346004c620811c811312dc01780af040a162410c80850112020c2c080a31ae218a494f91c50ab20e12051c205005e02bc042808918b61454102802f015e12dc04280890106160410c80a30ba64c6c8af83848147081401780af010a022462d84cb01061604910861f0d11022610c80890152297c0518e6b028e3272054c4290c7639a2044ce71043608a41078e571d2a051c7324085865a2e1a041c20520824d6c0c3406f805e08142cb9041075a30cc06081a2805f064c037802f040a022421f8121010600de19684dc805f0814041806f01120eac0cd8153087e00bc15f82b5157213dc47d402f81e20814037808900f2070c04180af010a02f40cd81530832030c0c4826f0a260414054802f1af6050440e810306bd00be20c80af040a020c037808901e2030c04280bd02a60eac0cd810501520624289843f00f2070c01b826f005e362c838881d08fe1184081812c815302a4792907107b241f2082c0af040a0224137841f0312144c21f807903860eb41d58a090d66176c40e818b0b12118407f810528bd030e102806f010602bc04280bd02a6147c16386290a2e176c36686d3018608240a64153840a10fc2cd40bd840a01bc204808983a2001a042c20501f901be10280fd0106081403780ad09964d2c0088f8f198101be003843f015e081450483ad01e603c403c80851866066c041808909c2117403781b11bea1622044c4ff09563302042c4ff0a2e003c0eb854d0a5e15c422686f90afa3c1a041c205010a071c619843f006603f4660805b01060eb42998651071a07d4229408581be064c21f8205015e03f4078808908120eb40f88085054a023c7898585017a050e22e840e817b053405e832d064e2cfa05ec0bd065a0c9c59d412d825a3ec431b8fb2825b18ec3218fd6811f0a941c88152811300cc1028007010602b402d934b1981021606f81f1075a102401980af0a7603a4044808502d6081406f81f10722023c057803308120eb429d80e901fa135c20c87c3161e03c418e821f040e0d2478d906108fa0f62042c0af0066037c20483ad03e2081403c853b01d2064c0a692bd247e022421f80fd01e202141968142810b04f405e808507a204b410984471f4503a622e85bd226615c2044c3ad09ae037c0f88193011205341c88101036a0c52047c00527f603a4619408981e2102405781b501120eb410280fd04fe10640de829b011e30cc06081d70abe180c0e2817d061a0f643bf8749039107160e2906c83931cec0f28f14838b085c81d41bd881202bc0448205075a03f420c84d70542091c619808f811e2c3c64183d90692083481d41b5875a14ec0b5c57d003a457c208932682bb40ec214904282b32e4427b892681fb102c0a280ad000d02be0e483ad015e0ff40da816b003a1044102805d07560fec1d68257075e03f497888e901be076207ec205084e171c206805d289e475407a819b18c64a1c27f80fd11520b84093815902ba38ba0b5c20500ba07241fe81b50b0e47e205dc01d08220dda057c0f302d6076c0da81c9015e02ec0e283ab075a108421281d90cae194497885130afe339c0de41c587f607220b5c1c903b603cc0e981c9036a03040ed843f01e6081401c83ad0842064c05781d925e247540e280ef041605ac152857f057249043c382e1090e04b20edc3fd0391076627f936107ae095c67b41d7803a178ca7341b583920ff40e4820503ae30cc0ec83ff036907660e48205018212141d685e30502161c2ab82a483af072420181d389964bc40ec41cf803a208c0e941c9840a075c3d281cf0391076628a885083af073c003924b0a2a088a0e8c0ad09a5073e2bc92352496081400393350aa2061a0e4d24b2081017602e8eba838b133c8ea8c630c860c0a0e1c16f06f506f612b83e3003a004c2089102831341fc294908e82fb01540298fa082930f9c8444137890242c2099c52b26d503964c780eb03b623f2067c4f91271032e09b8b54809b013421f8b86809b033c0658bfd009a2f943c68a6a809b066c02640e38336251a067c5cf01c5032e0cd8cf480c7134c00340418aea00d42a782570a2213343258bc920660ecc2338009008a0cc407a403580c616a409080350bfe066c0c98041024a028627e8a48808310fc0cd832d129e249a01ac575001e4b7c2e880350c9604cc89f83390082093406540418082003c96f80350c9615d409985d10142032e0be8062808300d432580db0bc2464a01dc4fb17b100d62ba8475001e4b7c2e880350102461ca528588806b15d423a803b0996176c00792df263600d40729368806b01042ba84750076132c0c985db001e08dc01a873f01e900d6265819b006a177493e94bf24524a8c0a440418aea11d401d84cb0326)))) (q (q (ReplayFast.packedGroup 6 0x62428b85010a060b1c8af80cb0afa13c2025c05d002a00348738f47216e11fc215804d17d6020421f908f144a0afc5c1404780ba005416d800d008e439c7a390b7009611fc215804d17d610ac026908f070a0f9428b90fb0a024f9a023c05d002a016c52982db001a018c03a8f331e52011c029856507ca0c347a58777010216048b687f710720c7203ac06300ba005402d8a5314120b6c0408193033601d403b8643088e01ec80c855d158e160432a8d13217901ee10f807b144a03444bd4077810e00340258015006241d41228893135a25041ec8777026202743844075802a020402d8a5300ba0b6c0a48643088e04dc3088f8f063a09fc3ae406380ea018c0798ecc80eb03cc754406380ba111c0798ed480bb0ffc00a4033a9460a9a016c3e100c5005600a8033000e01d403580770bc206dc8e68145269614b41b8844f083214f4295838501e203cc05e802d052a017203bc01500ea01ac003800d00fa064c07880770a9e12a41b285af083901d600382f907a600462f0801080d7001c922802b1b6a41d485f806b216e150403985e1036e47349a5852d083214ac80c80bf01e203cc05e825b1e6627d476a4073800e00cc03184670a2201dc1cf865680d741d45e481450f3a03f420c85e101e2413411a80f302ea3ccc28c8ed480bb3b9487c8f47206e021c1308598808f3d1423f8f32802b001c00680470b16007c00a806b0b16007c02e84d3269611ec24a8ea524960f7c4f68e6724d60e3c751406b801a09d40a890df00d6045486e406b84ea01749a580a7044a134c23d924b071e415202ec5e107b50056023858b003e001c0068527002a30e422440158b16007c2c185870afe14c40158e8918ca3a847338ea50c6e01747518541002a02148b789ec80bb149c2988471278a1a0426983bd2282107c2474047808e3a5c003926701b1011e0ad800d9f9a01740358047179200342b6406b80ba0034035816d1f7e3f6c0788fb7088e3bf2035cfdb00ba0ffc064405d808e01747ed8275052a02647248fbf00d63f4a02ec0471a3e34845e480731c920a647df4047808e01742a780751f7e0a4c14c8fd31c92499c8e6879d248a03f47aa85e11f5201f411a84a906ca3e7c1788fe705ae1d1203ac05d008e01be8b494c7001217845c9405d808e10647ed8275052a02647248fbf1fa6491417c805d0f72030c7f28fe7040a3f8c2a085690cb618dc2c986550f5e1ec4457851d1851011e20c80db008e3f6c0378e4907a63efc2b2802301e23bf2011c04f004501be00680471fb601b40b6806d0191011e1d581451c920ff47df8049001a145c2818501083216847db8fe302564e1c7f080ef0c823bf4215804d0c1d008e215832e801b00341d683fb0812101c1d78e490a223efc7ed84cd1a3e34840119277034a3acc7f088331f6d008e2038fdb07f63efc00684191f9a10247248049021a3d54011804708be01bc03a87190ec60cac3218fb6808f13842038fdb07f63efc2b2800d08323f342048e49009216847f18511099a132c68f93a108c214c429a865f008e3f943178541067a0caa006c4091c9204347aa80230a220fec7df8049080e3f6c2b28fcd099a132c68f8d21051a3e7c11285430e16322477e8fe3114a13ac0828c6d04da00341da862f0c7a095423089771fc104367e683fb1f7e101c7ed84cd007a041420c83fb1f7e101c7ed85651f9a13340868fe10a7e18f4195878f0f6a08b419d410d807a144468f8d2107e22072082c28d078a3e7c2aa8c6d0c7a3f82064c56d1c923f341fd82748187140417c87b90db10296033921480ef00ac269847308e2119c0e885110336145400f80f1006601dc0798a53073e0e144b380bf0186434c7c590b71e8e423c772842b021a106c043825d014a0db2061c0f30a2a03c40618f811e7641fc76d810f0c3a2cbc29c9054818703cc28a81d1040a0a5479990751daa0df430e831d045e413205fd0d921760a5487c407d800e01f404d85110186032440c8105052a312405f80a6820b206462880bf1ca5032604d807d00c6001c05681b30481030e04d807d00c6001c056851105320b446df8dbd048202fe003916f007e044c064409b80c6001c056809b0a22119c2a7859f04ae171c00184eb023601f40c280bb988a03d204dc063000e066c2388515009a1aec1e4809a8173211c5cc40af853a2a1a03ec063000e02b4288807d00ee119c238847314a602bc2a7859f179208d412b9277087e0bc4076839f009a0f2459480bb01720c7205dc32914e502e616b82d90f6e1dc2057c063000e02b403b8a5308ce01f428880af00560e7a057c0c9000d02a628a8006814713ec4d44083887e2684003832d12fa018604085a9073a0fac228402f840a004c0998531005e020c61993fb00c207fc054831a80c3004c29a85310a563104051819500c20a6c2d34083840a004c0998596805f081400981332081004e017801301050226214830680a33a1c73f847d1ce900be037800700de00bc057816d0b3a153c05d842102460ebc1d5820501120144a2680b9017e030461982f127c64fcc72c40b9803a0e3432585130b8a073c3f0944b02ee03fa044c02f015e0eac037816d0a9e08149fd859d0176108409180bf030e04a46d085dc8107001c037c0850106022428a806f0ca902260098085810600bc057855b003d) (ReplayFast.packedGroup 6 0x7600080110a26064c018800d004a00fc11e8455008a07c48ba80470d361a8c20a83b10039011622a85cf0242005c07d813f07562c7c131849e807f0004040843f007e04fc229403f81e2064c0008081006210fc090800d004a07c48ba80450ae20c3c78286a3008e024c20a8413054200fa023c0010022144c275834d03610116000819b00fe46bc04080110b9e138422d81b1068a0cdc6c8858880830004079807f024200c426085fb095e17f40f884e108b61a8c0d8834f06ee094401fc62d016100c60068515005b00447444025800205c40b781f1189100360ad806d001a081452f80251e0a01940c9819b043a089c06e4025844e3eb2006c15b00da0094006851502c500960b0806d0336009401a84c31f0100960cd819302c2059c004804900da000428a851302da41dc7ba8dbb1b72153c01e868b039a11dc23683ab243a00b4018862f0c9a192c86290c7004a029c619886104aa476c8274031a192118c16a8db920ee00ac96392f9219608f4862865b029a06bca5b85450ce20bdc79a904f0f9618ac0ee402d8336059c0b085151eea1a2c07d8db91b7641dc289843f000216a401586f925f2431443f80250166029c172849b057a0abc14380e110ce0e641ae402b801e346ca52401fa43a00560488706801300540048e7502ce427200ac5152151002600885150002020484e800b213e00548538563003e42942a0865b08463be40048a330f5a10fc25c92ab25ee114a00fc01f2139005684e8015214a007e0cd815f02ca3ee47b684770399005684e80010102108c00a8f0501690056005909f0a8241a40009047241a3be43d6862b186a03c4795400b88160002004c0010326427403c8081047a28ec0b285910279001e09e8a3a8003002400080070a2a004400f4009800e2d9c0184001805a00242a78007015a167c12b84670a2200042e381850c9a046c0018011017613aa000c02d001210fc2a78007015a131c04d847124ce12d40008cad005600fc07a8277023e14540c980cd22de08c4a7680150bfe0134097805f029a052c08080b9062a1a34005403f818252ba015cbc9046a03b2000c0070a2a00b4004843f0056001c263809b0022194c000803f01de025483a825d1da900fe0168653000e0024056802d098e0104288854f0b3e095c00880f508ce49dc004802d000e131c04d806f1b6900ae00385150a9e00b40038009098e14440c9802b062e053400a402b801200b400384c70ca601041dc84710d7614440cd80110a9e02b42cf825708ce00ac1b9803f0a66011414b8867053e504a022c0f524ee1084132834106961c5a01fc009005a001c26386530082153c0158511033623dc0c98011015a167c12b809b08ce499c01f80f524ee01bc66d8cb1021e07ea015c02d0012001c263865300821444008854f015a167c12b8467005600fc07a9277068e0ce43d1403f81de1412015c5ff0a9e00b40038009015a131c04d84b50a660134a3382cd0d1a1aa43d18a7d03ce0fa409780cd1536002e3ca8488801300b4003934b292a05145c980f50a2a064c00580090ca615d40578237254d0026a4a8b9300120114003851509a6031c015848d002900b62a7802d2696051428785b2805b10fc00384c7005a40cc28a8553002900b600384750a22119c015803f08e200b428a86ba805b001c23a851108ce00ac01f857b0c36011c1a084e9094e109c37c802c808f001c288802b08ce183403880a9000e186c26385b3095200440c9801501ea03e49da814c807f046c0e540318a2a0052016c0ef000e004407a82a50a220e9400a803100ce00b2018c02b000e004400f85b70ca601c46e88d951c1a18ec5784023a6d2131413b40118022016c0088023219a538c0118011219a066c0c9800700fe012a011c011000e01fc0cd819301e2011c01f80231f16059487340238022001c03f819b032603c4023803f00b201741ff800700c641d401885650046034c0268419070a06240e581a722bd018e2238165216101767b5844707fe3dca02cc01101e2066c0c9800700fe3cec02e804700b200fc777405d8022016a02cc01101e205947a2401188120054015806300ba0164529801100e5018e00a805d00b203c4922801100d6153c3ce81930296053403e85b505a6186c20e808f074a0f2456f405d80b200b624b802c80231264008405b8816001a025c1651f0200fe92d85e1235d00d601a8167009500d60b6819b0326001c74890cd2162422402483e521de0174876864100b600fc06d85170a0215b47c2812f039a06bc1d580350706183a02dd0891d2206e4003404b82da001c7448e731cfa018c025807500b63a7c02e8ea10ad610a4162808880b7001c0b68e7300c639f40cd819300ea016c73380651f0a07342f0921480b739f4744857300aa0c34062877900b61d8c70f841b065501d60c9800708f611f40a68db31d4a0bdc1888e671f0a21cc2b981af09a20e4a031ce890b4a190474f805d8a2e1404095405b81e603bc2688e7c8097057c006404780ba0b6c0258047001a016c7998f451e3a1594638877f0e92489202dc05d05b60054025804700b6052432184470946413202dc05d05b6005402580470336016c83a904d0c860a0c1098c350e860204079875b0ec6237476a82c1013e0caa02dc05d05b6012c023800d088e10ac0268beb070a)) (q (ReplayFast.packedGroup 6 0x66c19688df002f13dc5194015880e0e12006c4b9057a41dc0c9819b001a00547b38111001622fc21e88c0802b00340cd81930972118c15e847b00024f8c90a8faf026a0cb40c1808112f213ec45d400d8336064c15e846308f60034079801527c6149200ac2bd001a03cc412400d8336064c23182bd08f600346d991af104a064c23d84b91afa35fc12a8001002202041af85131866040c00a400d89720af47d7800d02ae3d9a006c4b9057a066c6be8d7f08c60954000800d0022020403f8513186603fc00ac4eb083e05fa006c2bd0305002e09a866c8013066c00080810012003c19688d909fa28b2004c32d13b5001e15283e9241634dc9004005800200240068025006200140cd80071cd6312c00a8e1901de00e4712802d02c6041c28991af01f64874046801900ca397452f8283001500560188007001a025c07a8c4b033600940168163020e144c01e801f235d002e2b9805503c1001e005800500620024000816d010201e407880f3000e430c79a8ed70aca013c043830b0ef21dfc916874901ae142413f91f119a1001e018816d002200140af80151f8605940038f76802b00c400a801d02ca005c7b240158012159400a8031000a00040b680f102be02040b2822900463bdc7a7804f06161ddc3be916d0f6a20e43ee80a725d63f22011c0090aca00540188005000205b4078815f0102059411480171dd6013c043827d06163d8c3bc877b0efa3c1491687650f6a015c06a80d727ae3be423e887b2609005e018816d002200140034015806200140b680f302be004475781651d56001e0268028800b00c4011801d02c6001c002800901e203cc00a815f00a6000417d904f1e6a3b5c00b8573010e3d7a00ac031004600740038005001a00b400a800900023bdc7d2804f085e15cc1a98fc70e8e1df4186847b027a1b3408492888047001c002800d005a00540188009004600a40008079005641dc8278f750ae601540c980f101e63cd476b83530506021c01387470b1a1df407b8a81061900ae00081651eca3d8c2b98055032603c4775842f06a63dec3a3877d061a11ec23e814d00ae1b34187850b251100a60c980fb000201fc03c808122ea48540cd868b235e06ec21f82c90d421be400784ee8047001c002800d005a00540188025001200047358c4b02da3974083854f00aa00f40cd843f0a26073434583ab243a11dc236802b25f23a0c01192c71d0e014417e801680474e2ca2d849b02e60af427e8c26800f00c40068001004601940038081020e064c0cd915506220872003c02300ca001c2bd8031001a00049f982011e0a064c01494b70816041a014c031001a08f4962813f033600a473f8165039a38d2014c1ab0001008e00380010062102c0b140078062008c00e8007000205b403c80811412001400a843f01e600cc8098041005217ec26084e103310106018801d000205b40408c33014e00141ad825913c100ce257813d0053277451c82bd1409008e018800102da02040038c33014e01e400280091e0a064c0cd80f101e60874011835f029a03dc17b802902ca430c7fe85650a86137a014c0011eea3ddc7bf8eeb1d5615942a18ef908fa013c04380290a45008e000803102da02047828079000e064c0cd821d01e603c46198005001208f4962857108ba07c40d8883f1bea47c428d8400800f066c12a8001006205b40408a09000a001c053803300823c143458023083203041d5851b1eee3aac078854313ea3baa011c03102da01140798022808b003c018816d001a00b400a8025032608f41af81030a2603cc13540418062001c019819b000205b40408a09000a005402083ab0762003c0008079010203c4079833504ee0ccc0ea85bf01550106094851b1eea057c7a74033800205b403c808114120d9c08c82cb1c0e4a6417689f30182159c1394007800200c40b68081000a00340128611006612bc003403380620004504855d032605b4040800d004a01e43fb85810a5e14c430893fb0336001400a8305043a517c00780011486513413783ab0961001600680150062009400082050066066c007804102da065c9fd8079000a1574022936f0a6214bc2c080130bf209bc61384fd12cd0116301822919d501060198041001600141028031001a00940b18a5f27f601942bd936e808300cc102800d002a00040538c7b00f203c4079854b0082091c13991b307d1010610293f313fd00ce21f8205002a0cb4020859b006600340168031000235ec735907700f201fc0b28f650326066c28980fb235e48540f884550c1a516a020c32d040a00542cd8031003a00ce15d8a78803b3eb40af9076802f15cc0bc401580620034004801702da39fc625802502c605947448e350c96066c289803d235e4874742842f002a389200bc031087e00040908011010201e403f819301e603c4041801d006604bc00b85ff006f34ec5d5832d1495005e0008011010201e403f819301e603c4019835f0206005c92d8513087e0034012858904c613ac205865102364ef2019c031087e0004090800d004a06442c48041008a00cc09e922f006e28ea022c5890592485c3e9803713e100ce28690130b0a2b1c941803280830004090800d004a192c324803f029e4aec2be81390d6a1fdc9b78197031a278201fc319245e47c200ec001010210fc00e804108a5) (q (ReplayFast.packedGroup 6 0xc0cd80cf0012066c0088005000e000c0068c5311ee003c49d89710016038a006c009033600440028769221a00344b7800b128d00360088009000e000c0cd893d272624c2002c00903360014006896d000a0024001819b0326004c3b4911909f2138a009c009033600440038c530dea005447b4005800e0044004819b01c6001462988f7002605a400ac17b0086240a009c19b0012000426585db12d9001600084cb0bb6001c00180090336038c00887692232451465f8005002624ec00c8d170de5004e00480030336033a008c023001313ec0048003087e2dfa005c0070c024e4c88b843d0fd6001442c400980220c94194832d0012002c001819b002e13ec5ee810b1795002e008800b087e000400786f901b5004600180010016132c2ed84fd09f62f6a005c00b002600241ab843f0df2003c003832d06520c9400a80171b09002e00080110016006c00e856c8037000400d801d899a0fda00dc01103263e14052803480170ca40098009000e003c00a800b09ee10d200ac00f087e0682009c01505ee002400686b3000e000c194837f001652e488c8769086610c415b84fd0025005600d800d8a02000c0c98001001e176c2e484cd016e00340a68015228224942dd839a802b00440cd812901b100362e480010bb614041ca81bf004215542e14009800600ea003c1930336232c0c980a3000700540038003003900161e3842b0009001e0158003802a001c00185eb003e003427a80088007007c00180238336259a00fc0030046001c2f5801e804700041d583f6803f00540114009833625b2001c0090006066c00f84f512d9007e23183f680370c940cd8b7309fa2462004c001000e17c40048325003614042ed85c90b86132c5b1401b864a0ca4196862f00060024007819b290a001c21f81930342055400b83a10ed213dc0bd88df119625bc48c886f05bd005e0c982bd056e261c4f08aa714ca29bc0ce8a5a8013000c0cd800f0012002c27b88f68013066c0c984f71195000e0018009001e00540c989b900162a5a009c01f16e5000e001800980120054608400380020eac007801b00061da46298a968007009c00d80250b92001c35c80170a2a144c8868003064a31f49f68b5b1b522b5a001c0070bbe1ac42e380030002207422d8013089628dc1ea808106b205b2013c0250b92003c317843f033d009600b80090002036c012878d1805009600080db0756301200bc1930002005c00083ab033604a4004862f087e00940138c0501ce003c54982bd033e17247b540278002132c01385db06522c92013c0270002132c0168329164d00b61ab819b0252000429b870d065215bc04089f6804f0ca45894025833600044a689530996003c2ed81168037064c0008017875626e2004c009002b0eac000400989fa0032003c0010012132c266801b1806000400484cd0326006c4dc8007002e0054011800b09fa006c000800700121454008802f004245042668a990e2628d200dc4f7002d0056003843f1746002428a80150001005e0038009033600044b38515002900360cd89508013005c0cd80010756254400b80070336064c27a80090056006c464818f119a003400788f68037005c27a80090056001c0cd801b12ba25a4194800b121e23dc0608031265609e44828243056e1d4a00dc017001200ac003819b001e176c47b9485005a259c005819b12b24c0c4a04009802e10fc0cd89270002036c27f84f5002e0eac003819b004e002401286b30bb603cc06084210bb2006c4b440278336064c46488c1119a003c2e488f7199a233a00dc8f7079e0af400d866c804b005c00485db033600041d783ad004e3312004c017033600cc4a58007002e00cc01b819b0012009448a4009802e001c0cd88fd0c5203943ff82b710f60d54004815b1ce100de0cd89448067005c003819b032600cc0d68025198d00ce00b819b006600dc0128cb6806f066c0c980eb120e129406882908067000406d8017000e10fc0cd8ccd04d223da018c0170336003c27a8948805b066c4b5800b12bd009606f8001075a0ebc01388a301e603bc3038257004900ae0cd8029887e249a013d30b084e228c0e086a32781005e27b8001075610fc00b8b90804b13fc00080f3084217640f98bba802f00041d58193002e13dc4dc401780020eac0038017004713dc606401780460c94194832d06ae00041d5801709ee304c5ad8b230ffe0674571402380020eac2ed83f6803f2bd43a58b348033066c0c988cd2352246a003c0010756064c00083ad0032194432b85ff0a26173c28a8083003e001c1e3857f07fe095c01183d7009a070c161845b24ee03d406684368047064c04185ff087e066c0ac8023065a01a451d4023833600040908193026a34ec09284fd1855001e00c86570b9e064c28a80830ca217fc0008121087e05b40408007004604d401b40238002020421f85ff009a114c2c4807914a603cc00281211806008c88a8d3b085604bc01f8025029e184409c4025833609dc27b84c911ed008e21f819b074e0cb45ce40078032195c28a816d000203cc98581f126fa109c03c8a530a2603c404085cf0ca20eb41d78121033603a404585fb258a124c0a191af228637b466080070301006600085a90031007e0008121087e0e1c1bc8baa8033066c21f801902b1007621f824a8033) (ReplayFast.packedGroup 2 0x100061334004800503360cb4194800711be27e413380a0800f001403080008007000c0048001000a0484003819b12de01341928d651232240c1cb86448007000c27b84fb17a10026001843f0336516a002c19b000a002401440058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36568 : (runProg 6 (evenMask 217) (s36568,get4 s36568 0) p36568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h46 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4167,(R Z7506 u88 88),(R u1 Z3 1)⟩,⟨Z986,(R (R Z5360 u60 60) u124 124),Z986,Z986⟩,⟨Z1852,Z5839,Z1852,Z1852⟩,⟨Z2795,Z6682,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z186 72),Z4575,(R Z7667 u88 88),(R u72 Z186 72)⟩,⟨Z1151,Z5469,Z1151,Z1151⟩,⟨Z2199,Z6066,Z2199,Z2199⟩,⟨(R Z2993 u124 124),(R Z6857 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z5111,Z7846,(R u65 Z446 65)⟩,⟨Z1380,(R (R Z5595 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2411 109),(R Z6246 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3316 u124 124),(R Z7083 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5211,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1566 29),(R Z5725 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),(R Z6470 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3672,(R (R Z7271 u64 64) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4297,(R Z7542 u104 104),(R u1 Z36 1)⟩,⟨(R u28 Z1003 28),Z5388,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u98 Z1957 98),Z5865,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2831,Z6734,Z2831,Z2831⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4663 u60 60) u124 124),(R Z7771 u104 104),(R Z268 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2232,Z6106,Z2232,Z2232⟩,⟨Z3044,(R Z6880 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z504,(R Z5140 u103 103),Z504,Z504⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5634,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2494 49),(R Z6292 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3375,(R Z7111 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5265 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5745,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2664,Z6578,Z2664,Z2664⟩,⟨Z3761,(R Z7320 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z88,Z4382,(R Z7572 u88 88),Z88⟩,⟨(R (R Z1041 u88 88) u92 92),Z5410,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2036,(R Z5982 u88 88),Z2036,Z2036⟩,⟨Z2856,Z6770,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z289 72),(R Z5065 u103 103),(R Z7796 u64 64),(R u72 Z289 72)⟩,⟨(R Z1224 u8 8),(R (R Z5539 u60 60) u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u12 Z2257 12),Z6154,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3208 u110 110),Z6956,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z555,(R Z5166 u103 103),Z555,Z555⟩,⟨(R u93 Z1491 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2524 49),Z6388,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7154,Z3500,Z3500⟩⟩,⟨⟨Z921,(R (R Z5300 u60 60) u124 124),Z921,Z921⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5783 u60 60) u124 124),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2719 113),(R Z6610 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3824,(R Z7370 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4502 u60 60) u124 124),Z7621,(R u65 Z126 65)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R Z2133 u97 97),Z6022,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2928 113),Z6812,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z331 72),Z5086,Z7818,(R u72 Z331 72)⟩,⟨Z1342,Z5567,Z1342,Z1342⟩,⟨(R u109 Z2322 109),(R Z6204 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R Z7021 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5183,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1528 93),Z5694,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,Z7210,Z3589,Z3589⟩⟩,⟨⟨Z959,(R (R Z5324 u60 60) u124 124),Z959,Z959⟩,⟨(R Z1815 u97 97),(R Z5818 u103 103),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2769,Z6644,Z2769,Z2769⟩,⟨Z3875,(R Z7391 u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4182,(R (R Z7511 u64 64) u88 88),(R u65 Z19 65)⟩,⟨(R u28 Z991 28),Z5371,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u98 Z1859 98),(R (R Z5844 u60 60) u124 124),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2803,Z6694,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z221 65),Z4595,(R (R Z7672 u64 64) u88 88),(R u65 Z221 65)⟩,⟨Z1158,Z5477,Z1158,Z1158⟩,⟨(R Z2214 u47 47),Z6074,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2997,(R (R Z6862 u64 64) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z459,Z5116,Z459,Z459⟩,⟨Z1402,(R Z5609 u103 103),Z1402,Z1402⟩,⟨(R u109 Z2424 109),(R Z6262 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z757 80),(R Z5227 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),(R Z5730 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,(R Z6478 u88 88),Z2626,Z2626⟩,⟨Z3689,Z7280,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,Z7546,(R u1 Z41 1)⟩,⟨(R u28 Z1007 28),(R Z5393 u103 103),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1983,(R (R Z5870 u60 60) u124 124),Z1983,Z1983⟩,⟨(R Z2837 u103 103),Z6743,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z273 u8 8),Z4687,(R (R Z7775 u64 64) u104 104),(R Z273 u8 8)⟩,⟨(R Z1199 u88 88),(R (R Z5518 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2236,Z6118,Z2236,Z2236⟩,⟨(R Z3048 u124 124),(R Z6900 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z508 u76 76),Z5146,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5640 u60 60) u124 124),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2507 113),(R Z6356 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3434,(R (R Z7117 u64 64) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5282 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5750 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2673,Z6586,Z2673,Z2673⟩,⟨Z3765,(R Z7331 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4410 u60 60) u124 124),Z7598,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z5415 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2051,(R Z5998 u104 104),Z2051,Z2051⟩,⟨Z2868,(R Z6778 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z293,Z5069,(R Z7800 u104 104),Z293⟩,⟨(R u93 Z1281 93),Z5545,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2270,(R Z6166 u64 64),Z2270,Z2270⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6975 u88 88),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z5170 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),Z5671,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),Z6396,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,Z7165,Z3506,Z3506⟩⟩,⟨⟨Z926,Z5308,Z926,Z926⟩,⟨Z1770,(R Z5792 u103 103),Z1770,Z1770⟩,⟨Z2742,(R Z6618 u104 104),Z2742,Z2742⟩,⟨Z3830,(R Z7374 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4523 u103 103),(R (R Z7652 u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1128,Z5442,Z1128,Z1128⟩,⟨Z2165,Z6030,Z2165,Z2165⟩,⟨Z2946,(R Z6820 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z343,Z5092,Z7823,Z343⟩,⟨Z1353,Z5576,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3298,Z7039,Z3298,Z3298⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5188,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,(R Z7235 u88 88),Z3614,Z3614⟩⟩,⟨⟨Z968,Z5330,Z968,Z968⟩,⟨Z1824,(R Z5822 u103 103),Z1824,Z1824⟩,⟨Z2773,Z6656,Z2773,Z2773⟩,⟨Z3883,(R Z7489 u88 88),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4227,Z7534,(R u65 Z24 65)⟩,⟨Z995,Z5377,Z995,Z995⟩,⟨(R u109 Z1905 109),(R (R Z5850 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2809,Z6704,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z233 65),(R Z4623 u103 103),(R Z7678 u88 88),(R u65 Z233 65)⟩,⟨Z1172,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1172,Z1172⟩,⟨Z2221,Z6082,Z2221,Z2221⟩,⟨Z3018,(R Z6868 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z472 12),Z5127,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1406,(R (R Z5622 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u80 Z2468 80),Z6272,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3335,Z7093,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5244 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1590 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2649 u60 60),(R Z6486 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3716,(R Z7286 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4330,Z7553,(R u65 Z64 65)⟩,⟨Z1019,Z5399,Z1019,Z1019⟩,⟨(R (R Z1998 u37 37) u47 47),Z5960,(R (R Z1998 u37 37) u47 47),(R (R Z1998 u37 37) u47 47)⟩,⟨Z2841,(R Z6752 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z281,(R (R Z4711 u60 60) u124 124),(R Z7781 u64 64),Z281⟩,⟨Z1205,Z5528,Z1205,Z1205⟩,⟨Z2240,Z6134,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6925,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z513 12),(R Z5157 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5648,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2512 113),(R Z6372 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3464,Z7143,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5288 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1752 98),(R Z5762 u103 103),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2678 u124 124),Z6594,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3795,(R Z7337 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4435,(R Z7606 u104 104),(R u1 Z102 1)⟩,⟨(R u93 Z1088 93),Z5422,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z2055 u8 8),Z6006,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6799,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z320,Z5074,(R Z7804 u104 104),Z320⟩,⟨(R u93 Z1293 93),Z5554,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6180,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3245,Z7002,Z3245,Z3245⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5175 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),Z5678,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2552 113),(R Z6404 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,Z7181,Z3540,Z3540⟩⟩,⟨⟨Z931,Z5312,Z931,Z931⟩,⟨Z1789,(R (R Z5799 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2750,(R (R Z6626 u64 64) u104 104),Z2750,Z2750⟩,⟨Z3849,Z7379,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4539,(R Z7656 u88 88),(R u12 Z156 12)⟩,⟨Z1140,Z5455,Z1140,Z1140⟩,⟨(R u98 Z2176 98),Z6038,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2970 u60 60),(R Z6825 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5096,(R Z7831 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1357 u92 92),(R (R Z5581 u60 60) u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6220,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3305,Z7054,Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5192,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5703,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2590 49),(R Z6446 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,Z7262,Z3619,Z3619⟩⟩,⟨⟨Z972,(R (R Z5337 u60 60) u124 124),Z972,Z972⟩,⟨Z1828,(R Z5828 u103 103),Z1828,Z1828⟩,⟨Z2777,Z6664,Z2777,Z2777⟩,⟨Z3923,Z7495,Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4258,(R Z7538 u64 64),(R u65 Z29 65)⟩,⟨Z999,Z5381,Z999,Z999⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨Z2818,(R Z6723 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z255,(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z7686 u64 64) u88 88),Z255⟩,⟨Z1191,Z5492,Z1191,Z1191⟩,⟨Z2225,Z6092,Z2225,Z2225⟩,⟨Z3038,Z6874,Z3038,Z3038⟩⟩,⟨⟨Z492,(R (R Z5135 u60 60) u124 124),Z492,Z492⟩,⟨(R Z1410 u92 92),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2490 49),Z6284,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z7100,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5254,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2653 u60 60),(R Z6570 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3724,(R Z7312 u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4354,Z7559,(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5404,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2031,Z5974,Z2031,Z2031⟩,⟨Z2847,Z6759,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4727 u60 60) u124 124),Z7789,(R u72 Z285 72)⟩,⟨Z1212,Z5535,Z1212,Z1212⟩,⟨(R u12 Z2246 12),Z6142,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3195,Z6950,Z3195,Z3195⟩⟩,⟨⟨Z531,(R (R Z5162 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1487 93),(R Z5655 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2519 113),Z6380,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R Z7148 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z905,(R (R Z5295 u60 60) u124 124),Z905,Z905⟩,⟨(R u98 Z1756 98),(R (R Z5776 u60 60) u124 124),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u49 Z2682 49),(R Z6602 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3811,(R Z7362 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4455,Z7613,(R u65 Z116 65)⟩,⟨Z1107,Z5427,Z1107,Z1107⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,(R Z6805 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z324 u8 8),(R Z5080 u103 103),(R (R Z7811 u64 64) u104 104),(R Z324 u8 8)⟩,⟨(R u28 Z1322 28),(R Z5560 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2318 109),(R Z6188 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3258,(R Z7011 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u12 Z569 12),Z5179,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1504 29),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6420 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3546,(R Z7203 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z936,Z5318,Z936,Z936⟩,⟨Z1801,(R (R Z5811 u60 60) u124 124),Z1801,Z1801⟩,⟨Z2762,Z6634,Z2762,Z2762⟩,⟨Z3857,Z7386,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4547,(R (R Z7661 u88 88) u104 104),(R u72 Z174 72)⟩,⟨(R Z1145 u88 88),(R (R Z5461 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2185 u110 110),Z6050,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2989,Z6850,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z408 1),Z5100,(R Z7836 u64 64),(R u1 Z408 1)⟩,⟨(R u28 Z1367 28),Z5588,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6238,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨(R Z3312 u124 124),Z7061,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u80 Z709 80),Z5199,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1556 29),Z5712,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2604 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3645,(R Z7267 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z982,(R (R Z5349 u60 60) u124 124),Z982,Z982⟩,⟨Z1838,(R Z5833 u103 103),Z1838,Z1838⟩,⟨Z2781,Z6674,Z2781,Z2781⟩,⟨Z4146,(R Z7500 u64 64),Z4146,Z4146⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4171,(R Z7508 u88 88),(R u1 Z4 1)⟩,⟨Z988,(R Z5365 u103 103),Z988,Z988⟩,⟨Z1853,(R (R Z5840 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2796,Z6684,Z2796,Z2796⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4578 u60 60) u124 124),(R Z7668 u88 88),(R Z191 u76 76)⟩,⟨Z1154,(R (R Z5470 u60 60) u124 124),Z1154,Z1154⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨(R Z2994 u124 124),(R Z6858 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5112 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,Z5596,Z1386,Z1386⟩,⟨(R u109 Z2412 109),(R Z6248 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5213,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1567 29),(R Z5726 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),(R Z6472 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3680,Z7274,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4298,(R Z7543 u104 104),(R u1 Z37 1)⟩,⟨(R u28 Z1004 28),Z5389,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1960,(R (R Z5866 u60 60) u124 124),Z1960,Z1960⟩,⟨(R Z2834 u103 103),Z6735,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z269 u8 8),Z4667,(R Z7772 u104 104),(R Z269 u8 8)⟩,⟨(R Z1196 u88 88),Z5504,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2233,Z6108,Z2233,Z2233⟩,⟨Z3045,(R Z6882 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z505,Z5143,Z505,Z505⟩,⟨(R u28 Z1418 28),(R (R Z5635 u60 60) u124 124),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2503 49),Z6350,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3378,(R Z7112 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z830,(R Z5269 u103 103),Z830,Z830⟩,⟨(R u80 Z1642 80),(R (R Z5747 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2666,Z6580,Z2666,Z2666⟩,⟨Z3762,Z7323,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4390 u103 103),(R Z7574 u88 88),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5412 u60 60) u124 124),Z1042,Z1042⟩,⟨Z2038,(R Z5984 u88 88),Z2038,Z2038⟩,⟨Z2859,(R Z6771 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z290,Z5066,(R Z7797 u104 104),Z290⟩,⟨(R Z1226 u8 8),Z5540,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u12 Z2260 12),Z6156,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3209 u110 110),(R Z6958 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z556,(R Z5167 u103 103),Z556,Z556⟩,⟨(R u93 Z1492 93),(R Z5664 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),Z6390,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3501,Z7156,Z3501,Z3501⟩⟩,⟨⟨Z923,(R (R Z5304 u60 60) u124 124),Z923,Z923⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5786 u60 60) u124 124),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2720 113),(R Z6612 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3825,(R Z7371 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4503 u60 60) u124 124),(R Z7622 u64 64),(R u65 Z127 65)⟩,⟨Z1117,Z5439,Z1117,Z1117⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z6813,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z332 72),Z5087,Z7819,(R u72 Z332 72)⟩,⟨Z1343,(R (R Z5569 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u109 Z2323 109),Z6206,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3292,Z7022,Z3292,Z3292⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5184 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1529 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2577 49),Z6430,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3591,(R Z7219 u104 104),Z3591,Z3591⟩⟩,⟨⟨Z960,Z5327,Z960,Z960⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5819 u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2770,Z6648,Z2770,Z2770⟩,⟨Z3880,(R Z7394 u64 64),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4183,(R Z7531 u104 104),(R u65 Z20 65)⟩,⟨Z992,Z5372,Z992,Z992⟩,⟨(R u98 Z1860 98),Z5846,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2804,Z6696,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z226 65),Z4599,(R Z7673 u88 88),(R u65 Z226 65)⟩,⟨Z1160,(R (R Z5478 u60 60) u124 124),Z1160,Z1160⟩,⟨Z2217,Z6076,Z2217,Z2217⟩,⟨(R Z2998 u124 124),Z6863,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),Z5121,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1403,Z5611,Z1403,Z1403⟩,⟨(R Z2433 u103 103),(R Z6264 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3325,Z7090,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z758 80),Z5229,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),(R Z5731 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,(R Z6480 u88 88),Z2628,Z2628⟩,⟨Z3690,(R Z7282 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,Z7547,(R u1 Z43 1)⟩,⟨Z1008,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1008,Z1008⟩,⟨Z1984,(R (R Z5872 u60 60) u124 124),Z1984,Z1984⟩,⟨(R Z2838 u103 103),(R Z6747 u64 64),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4698 u60 60) u124 124),Z7776,(R u72 Z275 72)⟩,⟨Z1200,Z5522,Z1200,Z1200⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨(R Z3049 u124 124),(R Z6909 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),(R Z5149 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5644 u60 60) u124 124),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2508 113),Z6366,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R Z7137 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5285 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u98 Z1749 98),(R (R Z5751 u60 60) u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2675 u124 124),Z6588,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3767,(R Z7334 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4411 u60 60) u124 124),Z7599,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2052 u8 8),(R Z6000 u104 104),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2871,Z6793,Z2871,Z2871⟩⟩,⟨⟨Z298,(R (R Z5070 u60 60) u124 124),(R Z7801 u104 104),Z298⟩,⟨(R u93 Z1286 93),Z5547,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2273,(R Z6168 u64 64),Z2273,Z2273⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6979 u88 88),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5171 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5672 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2549 113),(R Z6398 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3527,(R Z7169 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z927,Z5309,Z927,Z927⟩,⟨Z1786,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1786,Z1786⟩,⟨Z2746,(R Z6620 u104 104),Z2746,Z2746⟩,⟨Z3842,(R Z7375 u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z139,Z4527,(R Z7653 u88 88),Z139⟩,⟨Z1131,Z5445,Z1131,Z1131⟩,⟨(R u98 Z2170 98),Z6032,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2952,(R (R Z6821 u88 88) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R Z352 u103 103),Z5093,Z7825,(R Z352 u103 103)⟩,⟨(R Z1354 u92 92),Z5577,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6214,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3299,(R Z7045 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5189,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z5700,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,(R (R Z7237 u64 64) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z969,(R Z5332 u103 103),Z969,Z969⟩,⟨Z1825,(R Z5824 u103 103),Z1825,Z1825⟩,⟨Z2774,Z6658,Z2774,Z2774⟩,⟨Z3884,Z7492,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4242 u60 60) u124 124),Z7535,(R u65 Z25 65)⟩,⟨Z996,Z5378,Z996,Z996⟩,⟨(R u109 Z1906 109),(R (R Z5851 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2810,(R Z6706 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z239 65),(R Z4625 u103 103),(R Z7680 u88 88),(R u65 Z239 65)⟩,⟨Z1186,Z5488,Z1186,Z1186⟩,⟨Z2222,Z6084,Z2222,Z2222⟩,⟨(R Z3020 u60 60),Z6869,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),Z5129,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1407 u92 92),(R Z5625 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u80 Z2471 80),Z6274,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3339,(R Z7094 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5245,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1591 93),Z5736,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2650 u60 60),(R Z6488 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3719,Z7307,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4334,Z7554,(R u98 (R u65 Z65 65) 98)⟩,⟨Z1025,(R (R Z5400 u60 60) u124 124),Z1025,Z1025⟩,⟨(R (R Z1999 u37 37) u47 47),Z5962,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,⟨Z2843,Z6755,Z2843,Z2843⟩⟩,⟨⟨Z282,(R (R Z4722 u60 60) u124 124),Z7783,Z282⟩,⟨Z1206,(R (R Z5529 u60 60) u124 124),Z1206,Z1206⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6931 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z518 12),Z5159,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1484 93),Z5649,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2514 113),Z6374,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3465,(R Z7144 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z883,(R (R (R Z5289 u60 60) u103 103) u124 124),Z883,Z883⟩,⟨(R u98 Z1753 98),(R Z5763 u103 103),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2679 u124 124),Z6596,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3797,(R Z7339 u88 88),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4439 u103 103),(R Z7608 u104 104),(R u1 Z103 1)⟩,⟨Z1091,(R Z5423 u103 103),Z1091,Z1091⟩,⟨(R Z2056 u8 8),Z6008,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6800,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z321 u8 8),Z5075,(R (R Z7807 u64 64) u104 104),(R Z321 u8 8)⟩,⟨(R u93 Z1299 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6182,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3246,Z7004,Z3246,Z3246⟩⟩,⟨⟨Z564,Z5176,Z564,Z564⟩,⟨Z1500,(R Z5680 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2553 113),Z6414,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3542,Z7183,Z3542,Z3542⟩⟩,⟨⟨Z932,Z5313,Z932,Z932⟩,⟨Z1791,(R (R Z5804 u60 60) u124 124),Z1791,Z1791⟩,⟨Z2754,(R (R Z6628 u64 64) u104 104),Z2754,Z2754⟩,⟨Z3850,(R Z7382 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4542 u60 60) u124 124),(R Z7658 u88 88),(R u12 Z161 12)⟩,⟨(R Z1142 u88 88),Z5458,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u98 Z2177 98),Z6040,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2978,(R (R Z6828 u64 64) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5097,(R Z7832 u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1358,Z5582,Z1358,Z1358⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6224,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3306,(R Z7056 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z671,Z5194,Z671,Z671⟩,⟨Z1552,(R (R Z5705 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u49 Z2591 49),(R Z6448 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,(R Z7264 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z979,Z5339,Z979,Z979⟩,⟨Z1835,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1835,Z1835⟩,⟨Z2778,Z6666,Z2778,Z2778⟩,⟨Z4123,Z7496,Z4123,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4262,(R Z7539 u104 104),(R u65 Z31 65)⟩,⟨(R u28 Z1000 28),Z5385,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1940,(R (R Z5860 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2820,Z6724,Z2820,Z2820⟩⟩,⟨⟨Z256,Z4651,(R (R Z7687 u64 64) u88 88),Z256⟩,⟨Z1192,(R (R Z5496 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2229,Z6094,Z2229,Z2229⟩,⟨Z3041,Z6875,Z3041,Z3041⟩⟩,⟨⟨Z495,Z5136,Z495,Z495⟩,⟨(R Z1411 u92 92),(R Z5630 u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2491 49),Z6286,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5255 u60 60) u124 124),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1595 93),Z5741,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2654 u60 60),(R Z6572 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3729,Z7313,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4358 u60 60) u124 124),(R Z7569 u88 88),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z5405 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2032,Z5976,Z2032,Z2032⟩,⟨Z2850,Z6760,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z286 72),Z5057,(R Z7790 u64 64),(R u72 Z286 72)⟩,⟨Z1214,Z5536,Z1214,Z1214⟩,⟨(R u12 Z2249 12),Z6146,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3205 u110 110),(R Z6951 u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z550,Z5163,Z550,Z550⟩,⟨(R u93 Z1488 93),Z5657,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6382,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3491,(R (R Z7151 u64 64) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z906,Z5296,Z906,Z906⟩,⟨(R u98 Z1757 98),Z5777,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2708 113),(R Z6604 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3813,Z7363,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4458 u60 60) u124 124),Z7614,(R u65 Z117 65)⟩,⟨Z1108,(R (R Z5428 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z6806 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z325 u8 8),Z5081,(R (R Z7814 u64 64) u104 104),(R Z325 u8 8)⟩,⟨(R u28 Z1323 28),(R Z5561 u103 103),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2319 109),Z6198,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3259,(R (R Z7015 u64 64) u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5180 u60 60) u124 124),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1505 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2557 113),Z6422,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3547,Z7206,Z3547,Z3547⟩⟩,⟨⟨Z953,(R Z5319 u103 103),Z953,Z953⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5814 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2763,Z6636,Z2763,Z2763⟩,⟨Z3861,(R Z7387 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z177,(R Z4558 u103 103),(R (R Z7662 u88 88) u104 104),Z177⟩,⟨Z1146,Z5464,Z1146,Z1146⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z2990,Z6851,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z434 65),Z5104,(R Z7839 u64 64),(R u65 Z434 65)⟩,⟨(R u28 Z1368 28),Z5592,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6240,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨(R Z3313 u124 124),Z7066,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u80 Z711 80),Z5202,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1557 29),Z5713,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2605 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,(R Z7268 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z983,Z5350,Z983,Z983⟩,⟨(R u98 Z1846 98),(R Z5834 u103 103),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2782,Z6676,Z2782,Z2782⟩,⟨Z4147,(R Z7503 u88 88),Z4147,Z4147⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4178 u60 60) u124 124),(R Z7509 u88 88),(R u1 Z8 1)⟩,⟨Z989,Z5367,Z989,Z989⟩,⟨Z1854,Z5841,Z1854,Z1854⟩,⟨Z2797,(R Z6686 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z194,(R (R Z4579 u60 60) u124 124),(R Z7669 u88 88),Z194⟩,⟨Z1155,Z5471,Z1155,Z1155⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z6070 u104 104),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨(R Z2995 u124 124),(R Z6859 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z5113,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5603,Z1400,Z1400⟩,⟨(R u109 Z2420 109),Z6258,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,(R Z7087 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z755 80),Z5218,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),(R Z5728 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),(R Z6474 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3684,(R Z7277 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4302 u60 60) u124 124),(R Z7544 u104 104),(R u1 Z38 1)⟩,⟨Z1005,(R Z5391 u103 103),Z1005,Z1005⟩,⟨(R u98 Z1969 98),(R (R Z5867 u60 60) u124 124),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2835,(R Z6740 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R Z270 u8 8),Z4671,(R Z7773 u104 104),(R Z270 u8 8)⟩,⟨(R Z1197 u88 88),(R (R Z5506 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2234,Z6114,Z2234,Z2234⟩,⟨(R Z3046 u124 124),(R Z6883 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z5144,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5636,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R Z7114 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1648 80),Z5748,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2667,Z6582,Z2667,Z2667⟩,⟨Z3763,(R Z7324 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4395,(R (R Z7577 u64 64) u88 88),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5413,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2042,Z5994,Z2042,Z2042⟩,⟨(R Z2864 u64 64),Z6772,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z291,Z5067,(R Z7798 u104 104),Z291⟩,⟨(R Z1227 u8 8),Z5541,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2263 u60 60),Z6162,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3211,(R Z6973 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z557,(R Z5168 u103 103),Z557,Z557⟩,⟨(R u93 Z1493 93),Z5668,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2527 49),Z6392,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3503,(R Z7157 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z924,Z5306,Z924,Z924⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z5787 u60 60) u124 124),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨Z2731,(R Z6614 u104 104),Z2731,Z2731⟩,⟨Z3826,(R Z7372 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4518,Z7625,(R u65 Z128 65)⟩,⟨Z1119,(R (R Z5440 u60 60) u124 124),Z1119,Z1119⟩,⟨Z2152,(R Z6026 u64 64),Z2152,Z2152⟩,⟨(R u113 Z2934 113),Z6814,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z334 72),Z5089,Z7821,(R u72 Z334 72)⟩,⟨Z1350,Z5573,Z1350,Z1350⟩,⟨(R u109 Z2324 109),Z6208,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3293,(R Z7026 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5186,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1530 93),Z5696,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3594,(R (R Z7230 u88 88) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z962,Z5328,Z962,Z962⟩,⟨Z1818,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1818,Z1818⟩,⟨Z2771,(R Z6652 u64 64),Z2771,Z2771⟩,⟨Z3881,(R Z7396 u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,Z7532,(R u65 Z21 65)⟩,⟨Z993,(R Z5374 u103 103),Z993,Z993⟩,⟨Z1864,(R (R Z5847 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2805,(R Z6698 u64 64),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4611 u60 60) u124 124),(R Z7674 u88 88),(R u65 Z227 65)⟩,⟨Z1165,(R Z5482 u103 103),Z1165,Z1165⟩,⟨Z2219,Z6078,Z2219,Z2219⟩,⟨Z2999,Z6864,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z5124 u60 60) u124 124),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1404,(R (R Z5614 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2435,Z6268,Z2435,Z2435⟩,⟨Z3327,Z7091,Z3327,Z3327⟩⟩,⟨⟨Z776,Z5231,Z776,Z776⟩,⟨(R u93 Z1582 93),Z5732,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2640,(R Z6482 u88 88),Z2640,Z2640⟩,⟨Z3691,Z7284,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4319,(R Z7551 u64 64),(R u65 Z62 65)⟩,⟨(R u28 Z1009 28),(R Z5395 u103 103),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1987,Z5954,Z1987,Z1987⟩,⟨(R Z2839 u103 103),Z6748,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4699 u60 60) u124 124),Z7777,(R u72 Z276 72)⟩,⟨Z1202,(R Z5524 u103 103),Z1202,Z1202⟩,⟨Z2238,(R Z6122 u88 88),Z2238,Z2238⟩,⟨(R Z3050 u124 124),Z6918,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z5154 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5646,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,Z7138,Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u98 Z1750 98),Z5752,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2676 u124 124),Z6590,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3793,(R (R Z7335 u88 88) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4422,(R Z7604 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5417,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2053 u8 8),Z6002,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2877,(R Z6794 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z300,Z5071,(R (R Z7802 u64 64) u104 104),Z300⟩,⟨(R u93 Z1287 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2279,Z6172,Z2279,Z2279⟩,⟨Z3242,(R (R Z6981 u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R Z561 u76 76),Z5172,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),Z5675,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2550 113),(R Z6400 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7176 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z928,(R (R Z5310 u60 60) u124 124),Z928,Z928⟩,⟨Z1787,(R Z5795 u103 103),Z1787,Z1787⟩,⟨Z2748,(R Z6622 u104 104),Z2748,Z2748⟩,⟨Z3843,(R (R Z7376 u64 64) u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z141,Z4531,(R Z7654 u88 88),Z141⟩,⟨Z1138,Z5450,Z1138,Z1138⟩,⟨(R u98 Z2171 98),Z6034,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2953,(R Z6822 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z380 72),(R Z5094 u103 103),(R Z7826 u64 64),(R u72 Z380 72)⟩,⟨(R Z1355 u92 92),(R (R Z5578 u60 60) u124 124),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6216,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3300,Z7050,Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5190 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5701,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2588 49),Z6442,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3617,(R Z7257 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z970,Z5334,Z970,Z970⟩,⟨Z1826,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1826,Z1826⟩,⟨Z2775,Z6660,Z2775,Z2775⟩,⟨Z3885,(R Z7493 u104 104),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4243 u60 60) u124 124),Z7536,(R u65 Z26 65)⟩,⟨(R u28 Z997 28),(R (R Z5379 u60 60) u124 124),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u109 Z1917 109),(R (R Z5854 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2815,(R Z6708 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z244,(R Z4635 u103 103),(R (R Z7681 u64 64) u88 88),Z244⟩,⟨Z1187,Z5490,Z1187,Z1187⟩,⟨Z2223,Z6086,Z2223,Z2223⟩,⟨(R Z3023 u60 60),Z6870,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z478,(R Z5130 u103 103),Z478,Z478⟩,⟨(R Z1408 u92 92),(R Z5627 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u80 Z2480 80),Z6278,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3351,(R Z7095 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5250 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1592 93),Z5737,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2651,(R (R Z6490 u64 64) u88 88),Z2651,Z2651⟩,⟨Z3721,(R Z7308 u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4338 u103 103),Z7555,(R u65 Z66 65)⟩,⟨Z1031,Z5401,Z1031,Z1031⟩,⟨(R (R Z2001 u37 37) u47 47),Z5966,(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,⟨Z2844,(R Z6756 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z283,(R (R Z4723 u60 60) u124 124),Z7785,Z283⟩,⟨Z1208,Z5532,Z1208,Z1208⟩,⟨Z2242,(R Z6138 u104 104),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6946,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z519 12),Z5160,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1485 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),Z6376,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R Z7145 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z894,(R Z5291 u103 103),Z894,Z894⟩,⟨(R u98 Z1754 98),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2680 u124 124),(R Z6598 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3799,(R Z7341 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4443,(R (R Z7611 u64 64) u104 104),(R u1 Z104 1)⟩,⟨Z1095,Z5425,Z1095,Z1095⟩,⟨(R u109 Z2110 109),Z6010,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6801,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z322 u8 8),Z5077,(R Z7808 u104 104),(R Z322 u8 8)⟩,⟨Z1307,Z5558,Z1307,Z1307⟩,⟨(R (R Z2293 u76 76) u124 124),Z6184,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3254,(R Z7008 u64 64),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z567 12),Z5177,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1502 29),(R Z5681 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6416,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3543,(R Z7187 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z933,Z5314,Z933,Z933⟩,⟨Z1799,(R (R Z5808 u60 60) u124 124),Z1799,Z1799⟩,⟨Z2757,Z6630,Z2757,Z2757⟩,⟨Z3854,Z7383,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4543 u60 60) u124 124),(R (R Z7659 u64 64) u88 88),(R Z164 u8 8)⟩,⟨(R Z1143 u88 88),Z5459,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2178,Z6046,Z2178,Z2178⟩,⟨Z2979,(R Z6848 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5098,Z7833,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1359 u92 92),(R (R Z5584 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u46 (R u45 Z2335 45) 46),Z6228,(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3310,Z7059,Z3310,Z3310⟩⟩,⟨⟨Z688,Z5197,Z688,Z688⟩,⟨Z1553,(R (R Z5706 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2602 113),(R Z6458 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3642,(R Z7265 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z980,Z5342,Z980,Z980⟩,⟨Z1836,(R Z5831 u103 103),Z1836,Z1836⟩,⟨Z2779,Z6668,Z2779,Z2779⟩,⟨Z4130,Z7497,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4274,(R Z7540 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z1001,Z5386,Z1001,Z1001⟩,⟨(R (R Z1947 u34 34) u37 37),(R (R Z5861 u60 60) u124 124),(R (R Z1947 u34 34) u37 37),(R (R Z1947 u34 34) u37 37)⟩,⟨Z2822,Z6726,Z2822,Z2822⟩⟩,⟨⟨Z265,Z4659,(R Z7769 u104 104),Z265⟩,⟨Z1193,(R (R Z5500 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2230,Z6096,Z2230,Z2230⟩,⟨Z3042,Z6876,Z3042,Z3042⟩⟩,⟨⟨Z502,Z5137,Z502,Z502⟩,⟨Z1412,(R Z5631 u103 103),Z1412,Z1412⟩,⟨(R u49 Z2492 49),Z6288,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,(R Z7106 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z819 80),Z5262,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1604,Z5742,Z1604,Z1604⟩,⟨Z2660,Z6574,Z2660,Z2660⟩,⟨Z3756,Z7314,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4359 u60 60) u124 124),(R (R Z7570 u88 88) u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1039 u92 92),Z5408,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2033,Z5978,Z2033,Z2033⟩,⟨Z2852,(R Z6763 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z287 72),Z5058,(R Z7793 u64 64),(R u72 Z287 72)⟩,⟨Z1216,Z5537,Z1216,Z1216⟩,⟨(R u12 Z2251 12),Z6148,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3206,Z6952,Z3206,Z3206⟩⟩,⟨⟨Z551,Z5164,Z551,Z551⟩,⟨(R u93 Z1489 93),Z5658,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2522,Z6384,Z2522,Z2522⟩,⟨Z3495,Z7152,Z3495,Z3495⟩⟩,⟨⟨Z907,Z5298,Z907,Z907⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5779,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2713 113),(R Z6606 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3818,Z7364,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4459 u60 60) u124 124),(R Z7617 u64 64),(R u65 Z118 65)⟩,⟨Z1111,Z5434,Z1111,Z1111⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R Z6810 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z328 72),Z5082,(R (R Z7816 u64 64) u104 104),(R u72 Z328 72)⟩,⟨Z1327,(R Z5562 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2320 109),Z6200,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,Z7016,Z3260,Z3260⟩⟩,⟨⟨(R u12 Z574 12),Z5181,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1508 29),Z5691,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6424,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3550,(R Z7207 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z957,Z5321,Z957,Z957⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z5815 u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2764,Z6638,Z2764,Z2764⟩,⟨Z3866,Z7388,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4559 u103 103),(R (R Z7663 u88 88) u104 104),(R u72 Z179 72)⟩,⟨(R Z1147 u88 88),Z5466,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2197,(R Z6054 u88 88),Z2197,Z2197⟩,⟨Z2991,(R Z6855 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),(R Z5107 u103 103),Z7844,(R u65 Z440 65)⟩,⟨(R u28 Z1369 28),Z5593,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6242,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3314,(R Z7067 u64 64),Z3314,Z3314⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z5205 u60 60) u124 124),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1564 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R Z6466 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,(R Z7269 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z984,Z5353,Z984,Z984⟩,⟨(R u98 Z1847 98),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2783,Z6678,Z2783,Z2783⟩,⟨Z4149,(R (R Z7504 u88 88) u104 104),Z4149,Z4149⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4179 u60 60) u124 124),(R Z7510 u88 88),(R u1 Z18 1)⟩,⟨Z990,(R (R Z5370 u60 60) u124 124),Z990,Z990⟩,⟨(R u98 Z1858 98),Z5842,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2801,Z6690,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z195 1),(R Z4591 u103 103),(R Z7671 u88 88),(R u1 Z195 1)⟩,⟨Z1156,Z5474,Z1156,Z1156⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z6072 u104 104),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R Z2996 u124 124),(R Z6861 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z455,Z5114,Z455,Z455⟩,⟨Z1401,(R (R Z5605 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u109 Z2421 109),Z6260,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,Z7088,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5219 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2617 113),(R Z6476 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3688,Z7278,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4303 u60 60) u124 124),(R (R Z7545 u64 64) u104 104),(R u1 Z40 1)⟩,⟨(R u28 Z1006 28),(R Z5392 u103 103),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5869 u60 60) u124 124),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2836 u103 103),Z6742,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4683 u60 60) u124 124),(R Z7774 u104 104),(R Z271 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z5507 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2235,Z6116,Z2235,Z2235⟩,⟨(R Z3047 u124 124),Z6887,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5145 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5637,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2506 113),(R Z6354 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,(R Z7116 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5280,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5749,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2670,Z6584,Z2670,Z2670⟩,⟨Z3764,Z7325,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4406,(R Z7597 u104 104),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5414,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,⟨Z2867,Z6774,Z2867,Z2867⟩⟩,⟨⟨Z292,Z5068,(R Z7799 u104 104),Z292⟩,⟨(R u29 Z1255 29),(R Z5543 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2269,Z6164,Z2269,Z2269⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6974 u88 88) u104 104),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z558,(R (R (R Z5169 u60 60) u103 103) u124 124),Z558,Z558⟩,⟨(R u93 Z1494 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),Z6394,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,(R Z7162 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z925,(R (R Z5307 u60 60) u124 124),Z925,Z925⟩,⟨Z1765,(R Z5791 u103 103),Z1765,Z1765⟩,⟨Z2734,(R Z6616 u104 104),Z2734,Z2734⟩,⟨Z3829,(R Z7373 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4519,(R Z7629 u64 64),(R u65 Z129 65)⟩,⟨Z1127,Z5441,Z1127,Z1127⟩,⟨(R u98 Z2164 98),(R Z6028 u64 64),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2942,(R Z6817 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z340,Z5091,(R Z7822 u64 64),Z340⟩,⟨Z1351,(R (R Z5574 u60 60) u124 124),Z1351,Z1351⟩,⟨(R u109 Z2325 109),Z6210,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3294,Z7029,Z3294,Z3294⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5187 u60 60) u124 124),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1531 93),Z5697,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R Z7231 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z967,Z5329,Z967,Z967⟩,⟨Z1823,(R Z5821 u103 103),Z1823,Z1823⟩,⟨Z2772,Z6654,Z2772,Z2772⟩,⟨Z3882,(R Z7397 u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,Z7533,(R u65 Z22 65)⟩,⟨(R u28 Z994 28),Z5376,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1869 u104 104),Z5848,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2807,(R Z6700 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z232 65),Z4614,(R (R Z7677 u64 64) u88 88),(R u65 Z232 65)⟩,⟨Z1167,(R Z5484 u103 103),Z1167,Z1167⟩,⟨Z2220,Z6080,Z2220,Z2220⟩,⟨Z3015,Z6865,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z471 12),Z5125,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1405,Z5616,Z1405,Z1405⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6270,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5234,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1583 93),Z5733,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2644,(R Z6484 u88 88),Z2644,Z2644⟩,⟨Z3694,Z7285,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4326,Z7552,(R u65 Z63 65)⟩,⟨Z1018,Z5398,Z1018,Z1018⟩,⟨Z1996,Z5958,Z1996,Z1996⟩,⟨Z2840,Z6750,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4709 u60 60) u124 124),Z7778,(R u72 Z277 72)⟩,⟨Z1203,Z5526,Z1203,Z1203⟩,⟨Z2239,(R Z6124 u88 88),Z2239,Z2239⟩,⟨Z3051,(R Z6924 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z512,Z5156,Z512,Z512⟩,⟨(R u29 Z1470 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R Z6370 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,Z7139,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1751 98),(R (R Z5758 u60 60) u124 124),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2677,Z6592,Z2677,Z2677⟩,⟨Z3794,(R Z7336 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4426,(R Z7605 u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z5418,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2054 u8 8),Z6004,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R Z2887 u104 104),(R Z6798 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z314,Z5072,(R Z7803 u104 104),Z314⟩,⟨(R u93 Z1292 93),(R Z5551 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2290 u76 76),Z6178,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3243,(R Z7001 u104 104),Z3243,Z3243⟩⟩,⟨⟨(R Z562 u76 76),Z5174,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6402 u88 88),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3531,(R Z7180 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z929,(R (R Z5311 u60 60) u124 124),Z929,Z929⟩,⟨Z1788,Z5797,Z1788,Z1788⟩,⟨Z2749,(R Z6624 u104 104),Z2749,Z2749⟩,⟨Z3847,Z7377,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4535,(R Z7655 u88 88),(R u12 Z150 12)⟩,⟨Z1139,(R (R Z5451 u60 60) u124 124),Z1139,Z1139⟩,⟨Z2172,Z6036,Z2172,Z2172⟩,⟨Z2965,(R Z6823 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5095,(R Z7829 u64 64),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1356 u92 92),Z5580,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6218,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3304,(R Z7052 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5191 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3618,Z7258,Z3618,Z3618⟩⟩,⟨⟨Z971,Z5336,Z971,Z971⟩,⟨Z1827,(R Z5827 u103 103),Z1827,Z1827⟩,⟨Z2776,Z6662,Z2776,Z2776⟩,⟨Z3886,Z7494,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4254,Z7537,(R u65 Z28 65)⟩,⟨(R u28 Z998 28),Z5380,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5857 u60 60) u124 124),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2817,(R Z6712 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z247,(R (R (R Z4638 u60 60) u103 103) u124 124),(R (R Z7684 u64 64) u88 88),Z247⟩,⟨Z1190,(R (R Z5491 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2224,Z6088,Z2224,Z2224⟩,⟨Z3037,(R Z6873 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z491,Z5133,Z491,Z491⟩,⟨(R Z1409 u92 92),(R Z5628 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R Z2482 u104 104) u110 110),Z6280,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3352,(R Z7099 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z813 80),Z5253,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1593 93),Z5739,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2652 u60 60),(R (R Z6492 u64 64) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3722,Z7311,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4342,(R Z7556 u64 64),(R u65 Z67 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5402,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R Z2003 u37 37) u47 47),Z5968,(R (R Z2003 u37 37) u47 47),(R (R Z2003 u37 37) u47 47)⟩,⟨Z2846,Z6757,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4726 u60 60) u124 124),(R Z7786 u64 64),(R u72 Z284 72)⟩,⟨Z1210,(R Z5534 u103 103),Z1210,Z1210⟩,⟨Z2243,(R Z6140 u104 104),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6947 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),Z5161,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1486 93),Z5652,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),Z6378,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R Z7146 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z904,Z5294,Z904,Z904⟩,⟨(R u98 Z1755 98),(R (R Z5771 u60 60) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2681,(R Z6600 u64 64),Z2681,Z2681⟩,⟨Z3800,(R (R Z7342 u64 64) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4447,Z7612,(R u65 Z115 65)⟩,⟨Z1101,Z5426,Z1101,Z1101⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6802,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z323 u8 8),Z5079,(R Z7810 u104 104),(R Z323 u8 8)⟩,⟨(R u28 Z1321 28),(R Z5559 u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6186 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3255,(R Z7009 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5178,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1503 29),(R Z5682 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2555 113),(R Z6418 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3545,Z7202,Z3545,Z3545⟩⟩,⟨⟨Z934,Z5317,Z934,Z934⟩,⟨Z1800,Z5810,Z1800,Z1800⟩,⟨Z2760,Z6632,Z2760,Z2760⟩,⟨Z3855,Z7384,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4546,(R (R Z7660 u88 88) u104 104),(R u72 Z173 72)⟩,⟨(R Z1144 u88 88),Z5460,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z2182 98),Z6048,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2982,Z6849,Z2982,Z2982⟩⟩,⟨⟨Z406,(R (R Z5099 u60 60) u124 124),Z7835,Z406⟩,⟨Z1360,(R (R Z5585 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6232 u64 64),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨(R Z3311 u124 124),(R Z7060 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),Z5198,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1555 29),(R Z5709 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2603 113),(R Z6460 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3644,(R Z7266 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z981,Z5345,Z981,Z981⟩,⟨Z1837,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1837,Z1837⟩,⟨Z2780,(R Z6672 u64 64),Z2780,Z2780⟩,⟨Z4138,Z7498,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4282 u103 103),(R Z7541 u104 104),Z35⟩,⟨Z1002,(R (R Z5387 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u98 Z1956 98),(R (R Z5863 u60 60) u124 124),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2828,(R Z6730 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z267,(R (R Z4662 u60 60) u124 124),(R Z7770 u104 104),Z267⟩,⟨Z1194,Z5502,Z1194,Z1194⟩,⟨Z2231,(R Z6100 u64 64),Z2231,Z2231⟩,⟨Z3043,(R Z6877 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z503,Z5139,Z503,Z503⟩,⟨(R u28 Z1414 28),Z5632,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2493 49),(R Z6290 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3373,(R (R Z7110 u88 88) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5264,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1606,(R (R Z5744 u60 60) u124 124),Z1606,Z1606⟩,⟨Z2661,Z6576,Z2661,Z2661⟩,⟨Z3758,(R Z7319 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4374,(R Z7571 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5409 u60 60) u124 124),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2035,Z5980,Z2035,Z2035⟩,⟨Z2853,(R Z6767 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z288 72),Z5064,(R Z7795 u64 64),(R u72 Z288 72)⟩,⟨Z1219,Z5538,Z1219,Z1219⟩,⟨(R u12 Z2255 12),Z6150,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3207 u110 110),Z6953,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z554,(R Z5165 u103 103),Z554,Z554⟩,⟨(R u93 Z1490 93),Z5659,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2523 49),Z6386,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7153,Z3498,Z3498⟩⟩,⟨⟨Z920,Z5299,Z920,Z920⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z5780 u60 60) u124 124),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2714 113),(R Z6608 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3823,(R Z7369 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4470,Z7618,(R u65 Z125 65)⟩,⟨Z1112,(R Z5435 u103 103),Z1112,Z1112⟩,⟨(R u109 Z2128 109),Z6020,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),Z6811,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5085 u60 60) u124 124),(R (R Z7817 u64 64) u104 104),(R u72 Z329 72)⟩,⟨Z1341,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1341,Z1341⟩,⟨(R u109 Z2321 109),(R Z6202 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,Z7017,Z3261,Z3261⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5182,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1527 93),Z5693,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2575,Z6426,Z2575,Z2575⟩,⟨Z3575,Z7209,Z3575,Z3575⟩⟩,⟨⟨Z958,Z5323,Z958,Z958⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5817 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2768,Z6640,Z2768,Z2768⟩,⟨Z3868,Z7390,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4574,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u72 Z180 72)⟩,⟨Z1148,Z5468,Z1148,Z1148⟩,⟨Z2198,(R Z6056 u88 88),Z2198,Z2198⟩,⟨Z2992,(R Z6856 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z5110,(R Z7845 u64 64),(R u65 Z441 65)⟩,⟨(R u28 Z1370 28),Z5594,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2409 109),Z6244,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3315 u124 124),Z7082,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z724,Z5209,Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),(R Z6468 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,(R Z7270 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z985,Z5357,Z985,Z985⟩,⟨(R u98 Z1848 98),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2787,Z6680,Z2787,Z2787⟩,⟨Z4163,(R Z7505 u88 88),Z4163,Z4163⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36568 ok36568)
