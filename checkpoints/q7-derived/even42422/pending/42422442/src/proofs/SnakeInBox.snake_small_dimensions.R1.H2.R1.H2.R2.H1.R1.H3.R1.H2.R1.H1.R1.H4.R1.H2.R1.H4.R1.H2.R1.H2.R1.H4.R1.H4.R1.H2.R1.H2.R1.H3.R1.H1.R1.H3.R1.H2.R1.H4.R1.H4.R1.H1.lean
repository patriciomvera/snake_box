import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s30701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 7969786163542802956324) (lf 57349)) (node (lf 25841409253391) (lf 1117024657037197379) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449731087) (lf 963869282075787316) (lf 7449731087) (lf 7449731087)) (node (lf 62129722662957) (lf 16845553686) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 109960357789828) (lf 112161125400604) (lf 130857453863016) (lf 109960357789828)) (node (lf 99517816152213) (lf 112155421147164) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 9372062982216054931510) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 16846323828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 963869287243235380) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 9150449846254446313516) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 9372081006510169096264) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440087) (lf 9076464693983683182604) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745419399) (lf 1080973869248479299) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 8265042160611307880494) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 9372026976508780085344) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 130851414065166) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3440993) (lf 9076843009546522525732) (lf 1597587)) (node (lf 131404458745999) (lf 900814488306286620) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716473472877428808) (lf 9150593965840568942644) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 132507057823917) (lf 1130511270421233712) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217805837) (lf 136352529055772) (lf 42334217805837) (lf 42334217805837)) (node (lf 7986405399) (lf 1008922871206674460) (lf 7986405399) (lf 7986405399)) (node (lf 66526426882133) (lf 9298077853035035983936) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880275) (lf 8781316786604770230280) (lf 16577880275) (lf 16577880275))) (node (node (lf 729109) (lf 900819985864613942) (lf 729109) (lf 729109)) (node (lf 12953575599) (lf 9298077842039919706156) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 9150548943038434689100) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 8707601870102859120652) (lf 2039929) (lf 2039929))) (node (node (lf 15637815433) (lf 1117004865827602499) (lf 15637815433) (lf 15637815433)) (node (lf 48933166948361) (lf 1135002771931119662) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 1130522262853320712) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 96766955749396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3277173) (lf 107763951239216) (lf 11074117765)) (node (lf 7583834161) (lf 963869282075574300) (lf 7583834161) (lf 7583834161)) (node (lf 48933972254741) (lf 7822320307239519846454) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826572574767) (lf 1130537660042870852) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288457229) (lf 1080958479508570156) (lf 3288457229) (lf 3288457229)) (node (lf 8120705079) (lf 1144046255204073500) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930391) (lf 9298239982621621616704) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028069) (lf 96766150443016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1843393) (lf 1144021519950659638) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 123709958095064) (lf 1144030862041055310) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905708437720) (lf 118756651761676) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1417261) (lf 136350381572174) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 7527091336166825705524) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 1130500273023090702) (lf 1908841) (lf 1908841)) (node (lf 3375405) (lf 7305649325995941199894) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 9076843027138708570180) (lf 10134560903)) (node (lf 12282405043) (lf 918839882200645660) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 1008906378532208694) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372026984762366017710) (lf 1130537661385048152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 1080971124630487086) (lf 1220629) (lf 1220629)) (node (lf 1564851) (lf 8855247897879028072492) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 1135017065582280776) (lf 778267) (lf 778267)) (node (lf 2023543) (lf 135249057988616) (lf 2023543) (lf 2023543))) (node (node (lf 15369347237) (lf 1116998268757762112) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 7084369475098456277038) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 9150548947436481200212) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 7969732108252646506510) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 130304007577741) (lf 1135023667417153620) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 7822320306140008218676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136905372803273) (lf 1130531059751780372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 8707836062781040951318) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 7305793448880598712356) (lf 1138821)) (node (lf 61026049777679) (lf 1144046257687216240) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510207049) (lf 1135006070466002996) (lf 6510207049) (lf 6510207049)) (node (lf 68726792429613) (lf 1130531060825522212) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476770955) (lf 13086867484) (lf 135255768875116) (lf 11476770955)) (node (lf 134702859460757) (lf 1080976068271767580) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 7822320312737077985344) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990184) (lf 7231754255613330292744) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429642887) (lf 1008913530995081268) (lf 14429642887) (lf 14429642887)) (node (lf 12685058221) (lf 7896107278036934131756) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1080976068271784012) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421687) (lf 6493929530858903093260) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100617059360903) (lf 1135017065582231619) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 918829986730311726) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 9298276037806919712880) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 7305586274501646270484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 134151425392676) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 1008900880973791260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7718232147) (lf 9298239976024551850036) (lf 7718232147) (lf 7718232147)) (node (lf 139104127590605) (lf 1130533260654116912) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159649513604) (lf 139646432993308) (lf 112159649513604) (lf 112159649513604)) (node (lf 135801968418967) (lf 1144030862041055260) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 1080969471202017344) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 7231799291609604079624) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 963870386754863158) (lf 221203) (lf 221203)) (node (lf 1564855) (lf 1008900880974069804) (lf 1564855) (lf 1564855)) (node (lf 8523604055) (lf 9371954907919625748556) (lf 8523604055) (lf 8523604055)) (node (lf 66528440295513) (lf 7969786150348663422988) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 127554490237064) (lf 1135019269370642508) (lf 127554490237064) (lf 127554490237064)) (node (lf 7047028745) (lf 8265105211006091182126) (lf 7047028745) (lf 7047028745)) (node (lf 6912794663) (lf 1130537656016338952) (lf 6912794663) (lf 6912794663)) (node (lf 3490077) (lf 107762072190996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 118759067680816) (lf 13221798021)) (node (lf 12953460911) (lf 1135006070465789980) (lf 12953460911) (lf 12953460911)) (node (lf 102762089264516544363790356) (lf 9150485880549023481910) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 61030076637231) (lf 16845930564) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 106505) (lf 1144008874291871788) (lf 106505) (lf 106505)) (node (lf 991285) (lf 7379481350381815316524) (lf 991285) (lf 991285)) (node (lf 136903762026697) (lf 918844280381472840) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905641205941) (lf 9002893888271801679880) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 352291) (lf 918839882200670272) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 8855446056262632734764) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1144031961552699470) (lf 942183) (lf 942183)) (node (lf 2056315) (lf 134149814779916) (lf 2056315) (lf 2056315))) (node (node (lf 59926403915789) (lf 138551552344142) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 8855256909476329340980) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282196226605860044872) (lf 1130531059349127182) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359023) (lf 7305658333195195957270) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 118760544075846) (lf 11208351879)) (node (lf 16308953267) (lf 1080969471201902620) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 8265096208204882935862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144045712696983726) (lf 16846094424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5704491029) (lf 1144009973803499566) (lf 5704491029) (lf 5704491029)) (node (lf 2056371) (lf 7527091331768779194412) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 9371900862525073948744) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 6124958620587021942796) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517413499013) (lf 918844280247222339) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8264961095818015064110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 9371954912317672259668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139548160517701820) (lf 9076536752677232869390) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 130304812884109) (lf 1080981565829988419) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 9150485879449511854132) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 1130538756333289492) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 129752439291926) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 7969885242734605287460) (lf 1138823)) (node (lf 91277957943850287122169870) (lf 1135043453861691459) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 925775) (lf 8855392017465150701620) (lf 925775) (lf 925775)) (node (lf 139104396091627) (lf 1130512369261789222) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 117653516083228) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675319574676) (lf 116553870327836) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061571270) (lf 9150485886046581620800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124957360) (lf 6051171642093026263048) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1543675913) (lf 1116991671687995444) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 9298059827641410191404) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 7896161338824648720460) (lf 8389369885) (lf 8389369885)) (node (lf 140204310192311) (lf 8559964867118130970636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11208532105) (lf 112163272900684) (lf 11208532105) (lf 11208532105)) (node (lf 4899528713) (lf 8855355985369596788782) (lf 4899528713) (lf 4899528713)) (node (lf 15369543845) (lf 138005084799003) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 6125057704176870785044) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 8707745999584586399782) (lf 2483200005)) (node (lf 35737416622125) (lf 95662746484764) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 7379562420672666271798) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 1130538758212337712) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 918828887084204067) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 1135024762163740700) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385289) (lf 7896161332227578953792) (lf 5973385289) (lf 5973385289)) (node (lf 66528305913909) (lf 82472499068936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164998020038606868) (lf 1080963973643788342) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2089151) (lf 1144008871808450604) (lf 2089151) (lf 2089151)) (node (lf 1843423) (lf 9298276018015710412876) (lf 1843423) (lf 1843423)) (node (lf 8121131113) (lf 7969876222341210996748) (lf 8121131113) (lf 8121131113))) (node (node (lf 3154485291) (lf 116561319460942) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 9371909855430677545006) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1130494775330652172) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 8560262109091584475156) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 7969885260326791331908) (lf 4764803079)) (node (lf 16174686381) (lf 954863182198259740) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 7822338321638029361206) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735787) (lf 1130534361642156102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 95668451000366) (lf 1204243) (lf 1204243)) (node (lf 1007677) (lf 8264925065921484406828) (lf 1007677) (lf 1007677)) (node (lf 1117012018962530504) (lf 9150503904843137646664) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 139104664330421) (lf 9002902895471056437256) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1400995) (lf 954868685058244672) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 9150666019036560490540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1144037459110920270) (lf 1990885) (lf 1990885)) (node (lf 2089211) (lf 8559955861018387841038) (lf 2089211) (lf 2089211))) (node (node (lf 90673421238059478307651596) (lf 1008922877850550356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 16845488142) (lf 16175145191) (lf 16175145191)) (node (lf 3424565) (lf 96767089967126) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 95668450738204) (lf 134153707094086) (lf 13356032135)) (node (lf 3557187621) (lf 109956397858844) (lf 3557187621) (lf 3557187621)) (node (lf 65426915254343) (lf 9371909859828724056118) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946225) (lf 16846225512) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283269) (lf 864790088998453300) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 8264961094718503436332) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 9371909869724328706120) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 78074720927756) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368103) (lf 954873083104755784) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 7379562416274619760686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 9150666042126304673878) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529086) (lf 91268994875406) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8707709976289488486540) (lf 1135024762163740739) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990904631520952460) (lf 7822338320538517733428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726059) (lf 1130511268676403222) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 7231871364596804927524) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 8560262117887677497380) (lf 1204363)) (node (lf 131403519221927) (lf 1144052854756982908) (lf 131403519221927) (lf 131403519221927)) (node (lf 925773) (lf 9150548929844295155764) (lf 925773) (lf 925773)) (node (lf 139104127639725) (lf 1130534359494672422) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946263557) (lf 131952334995484) (lf 1946263557) (lf 1946263557)) (node (lf 1499191) (lf 136347495546908) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 7822338327135587500096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896947) (lf 6124985639985762959368) (lf 7986896947) (lf 7986896947))) (node (node (lf 5972877321) (lf 1144013269854871604) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 9298113888429124780108) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968232630) (lf 6125057699778824273932) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15637733513) (lf 963882476215304259) (lf 15637733513) (lf 15637733513)) (node (lf 5973286981) (lf 963865983540903982) (lf 5973286981) (lf 5973286981)) (node (lf 7986815079) (lf 1130494775062216712) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 9076536755975767752724) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 108862791794726) (lf 10000343173)) (node (lf 7583703087) (lf 864790088797028380) (lf 7583703087) (lf 7583703087)) (node (lf 8929188018558074372242) (lf 9150449851752004452406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298226494919463764140) (lf 1044942873944719428) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 954857684640227372) (lf 11745222795) (lf 11745222795)) (node (lf 4362526773) (lf 1135030259721961500) (lf 4362526773) (lf 4362526773)) (node (lf 123709622509781) (lf 8855401031261475225664) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641320661) (lf 7305658325498614562824) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1826967) (lf 1135007172595253302) (lf 1826967) (lf 1826967)) (node (lf 12953559217) (lf 9150539918246993887276) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 1008922871206674510) (lf 1843297) (lf 1843297)) (node (lf 136905775456473) (lf 9076689873965052117004) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15772000427) (lf 123156241842254) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 9371954891426951331886) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 16845471756) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 127553281785876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 108864805060676) (lf 2617434119)) (node (lf 1466419) (lf 1116992771199516700) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 9298077847537477845046) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735727) (lf 16845946950) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 1564861) (lf 810742496161595436) (lf 1564861) (lf 1564861)) (node (lf 761939) (lf 963880277192065096) (lf 761939) (lf 761939)) (node (lf 9298276040563618382004) (lf 127552476479496) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 810743595673223214) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1135043453861691470) (lf 1990887) (lf 1990887)) (node (lf 14020088513050675347516) (lf 6125057700878335901710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 130303739125901) (lf 1117009263874179139) (lf 130303739125901) (lf 130303739125901)) (node (lf 7315497029) (lf 9150449850652492824628) (lf 7315497029) (lf 7315497029)) (node (lf 132506789388489) (lf 1130500273425743892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 107762206408726) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73733) (lf 105564055535644) (lf 130856380121176) (lf 73733)) (node (lf 7852171301) (lf 1080973869248479260) (lf 7852171301) (lf 7852171301)) (node (lf 103367511432038939215151174) (lf 9371954895824997842998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584194665) (lf 1130537662861443182) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087049461892) (lf 918841538447507508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094074909) (lf 864785691690139692) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 9298239987019668127816) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 7231790286609372577804) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10847144912193109418018) (lf 963880277192015939) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035945575462789314) (lf 8855301942174068244526) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 9372062999808240975958) (lf 7852564549) (lf 7852564549)) (node (lf 1148555360443678942) (lf 107761669537806) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 61026184060971) (lf 1117015860944044099) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097415308) (lf 9150503893848021368884) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 1130533258909286422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342663) (lf 9002758795676143108132) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548871) (lf 3424597) (lf 8560081973902582349860) (lf 548871)) (node (lf 61026049810471) (lf 1117024662070427760) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 1008905279020580916) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 1130494776941264932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 112163272884252) (lf 134155988795496) (lf 1138699)) (node (lf 134702322573461) (lf 954875276826345500) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 9372080996614564446262) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107185) (lf 16846340214) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 1008905279020367907) (lf 12282159251) (lf 12282159251)) (node (lf 12953559221) (lf 9298023798844391161900) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 954875276826361932) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440055) (lf 81373255860236) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15503581351) (lf 1117002669690388552) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 9150485876150976970798) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 9298276029010826690656) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 135249460641806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 127554355527716) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 918828887084204060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 139104396091597) (lf 1130512369932877872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835723) (lf 138549404860444) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258023) (lf 1080980466318344220) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401685) (lf 9371864829330008408128) (lf 5973401685) (lf 5973401685)) (node (lf 16577880243) (lf 9076464691784659927048) (lf 16577880243) (lf 16577880243))) (node (node (lf 729097) (lf 900827140072210486) (lf 729097) (lf 729097)) (node (lf 1581247) (lf 9371864818334892130348) (lf 1581247) (lf 1581247)) (node (lf 6510338127) (lf 9298122895628379537484) (lf 6510338127) (lf 6510338127)) (node (lf 66528440393833) (lf 90169349013516) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 96768164659336) (lf 1117004870861127756) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259970569) (lf 7896161322331974303790) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1130531058946473992) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3342709) (lf 9002902917461288992816) (lf 13221601413)) (node (lf 11879702701) (lf 1008905279020367900) (lf 11879702701) (lf 11879702701)) (node (lf 51132995510293) (lf 7896107283534492270646) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856700463) (lf 1130538759554515012) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 122893) (lf 1116987276527599660) (lf 122893) (lf 122893)) (node (lf 991287) (lf 1135043453861691420) (lf 991287) (lf 991287)) (node (lf 136903762043081) (lf 9372026958916594040896) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028053) (lf 7305793433487435923464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1835200) (lf 900825489529700416) (lf 1835200) (lf 1835200)) (node (lf 680003) (lf 9150548925446248644652) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1080981565829988430) (lf 843877) (lf 843877)) (node (lf 1121531563521933528) (lf 127552744914956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 26941055082509) (lf 136347495546947) (lf 26941055082509) (lf 26941055082509)) (node (lf 972888033719779464) (lf 819754093462863924) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860044900) (lf 1130511268139532302) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391789) (lf 7969732112650693017622) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 127556503011396) (lf 11208302727)) (node (lf 12148170899) (lf 105558351282204) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 1080963973643878454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1080995317913796782) (lf 1130538760896692312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1946329107) (lf 1116988376039227438) (lf 1946329107) (lf 1946329107)) (node (lf 1564843) (lf 9297969755648862617644) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 1144024264971239496) (lf 680011) (lf 680011)) (node (lf 69827109511271) (lf 5460875833932270125068) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12148056197) (lf 1135012670153392192) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172896167502018) (lf 7379517380278345973806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 9298122900026426048596) (lf 1925283) (lf 1925283)) (node (lf 1139548161054703836) (lf 8560027918612425900046) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 103915460010125) (lf 1144030862041055299) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 7896107282434980642868) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712081641) (lf 1130533258775068692) (lf 16712081641) (lf 16712081641)) (node (lf 3522881) (lf 8781623039076013375510) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 7969876235535350530084) (lf 1204357)) (node (lf 91276186993368266130636814) (lf 1144046255204073539) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 647241) (lf 1144013269854961716) (lf 647241) (lf 647241)) (node (lf 68726792233005) (lf 16845668388) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 116559171977244) (lf 135256305746036) (lf 13624254603)) (node (lf 134702322458773) (lf 1117004865827602460) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 7896107289032050409536) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 7305541231908302716936) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14429905047) (lf 1080962877555081268) (lf 14429905047) (lf 14429905047)) (node (lf 16980091061) (lf 8265042159511796252716) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 1117004865827618892) (lf 6241820701) (lf 6241820701)) (node (lf 135805995245751) (lf 7231799293808627335180) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005875364007) (lf 1144024264971190339) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 7822338317239982850094) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 9372063014101892137072) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 8559964871516177481748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 7305703377987562766374) (lf 1409392645)) (node (lf 8781505959783715618958) (lf 1116987273641295900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 9372026952319524274228) (lf 5839151123) (lf 5839151123)) (node (lf 139104127590573) (lf 1130534360165761072) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 810742501865848876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 1008923970718318620) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 1116998268757852224) (lf 8120901719) (lf 8120901719)) (node (lf 68727329415221) (lf 7305586267904576503816) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221195) (lf 963877534855512118) (lf 221195) (lf 221195)) (node (lf 17114325175) (lf 1080958476085739564) (lf 17114325175) (lf 17114325175)) (node (lf 8523604047) (lf 9150666036628746534988) (lf 8523604047) (lf 8523604047)) (node (lf 8121147497) (lf 9002803818478277361676) (lf 8121147497) (lf 8121147497))) (node (node (lf 127555161342088) (lf 1144026466477916236) (lf 127555161342088) (lf 127555161342088)) (node (lf 57730333745161) (lf 8855401021365870575662) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 1130538755527983112) (lf 16040927463) (lf 16040927463)) (node (lf 3522845) (lf 8560181044298291658772) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3449251) (lf 129754184122416) (lf 1105927)) (node (lf 16174686383) (lf 900819985864507420) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 9298059833138968330294) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438291535) (lf 1130522267014070342) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 401421) (lf 1144008871808360492) (lf 401421) (lf 401421)) (node (lf 991297) (lf 7527055302971760164908) (lf 991297) (lf 991297)) (node (lf 136904298930377) (lf 7822338331533634011208) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641074869) (lf 107761266884616) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 417827) (lf 105564055650368) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 9150593961442522431532) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1080987063388209230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024123) (lf 135249326424076) (lf 1024123) (lf 1024123))) (node (node (lf 90671650296583557193433100) (lf 139646433083459) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 9150404814656219037748) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1130534357884059662) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408175) (lf 7969741119849947774998) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 9076843028238220197958) (lf 13355835527)) (node (lf 16308920467) (lf 1116998268757737500) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 8855401025763917086774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 1130533264412213352) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 1144021519413788718) (lf 5704687637) (lf 5704687637)) (node (lf 2056363) (lf 819749695416352812) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 8855401035659521736776) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 7231763265011608305676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229502117) (lf 918844288233209928) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 8855256906177794457646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 9150666041026793046100) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 90169483231246) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6936768500368374268044) (lf 1117010363385823299) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 9298059832039456702516) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 16845537300) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 130851950936086) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 8560181053094384680996) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 1135043458626453624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 630857) (lf 9150539922645040398388) (lf 630857) (lf 630857)) (node (lf 132507057873101) (lf 1130522264866586662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 909820592747806859) (lf 123156241842204) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1098977826827436180) (lf 117653516173340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8191327264458147414166) (lf 9298059838636526469184) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132506990739632) (lf 78074452492296) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 188437) (lf 1135006073083625524) (lf 188437) (lf 188437)) (node (lf 4362592311) (lf 9371846803936382615596) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 8265096220299510841420) (lf 15101305045) (lf 15101305045)) (node (lf 135805189939383) (lf 8707538819708075819020) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637733541) (lf 954875282128011340) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 9298077843139431333934) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 2056219) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 107763280150566) (lf 4630683653)) (node (lf 3288719405) (lf 963865983540641820) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 7527136373262611120182) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 16845766704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3154239499) (lf 94568939372588) (lf 3154239499) (lf 3154239499)) (node (lf 1107986125593821334) (lf 1144031961552699420) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 8855392024062220468288) (lf 8120901717) (lf 8120901717)) (node (lf 68727329169461) (lf 7231862342004387381256) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606860) (lf 1116992774085738550) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 7896161321232462676012) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 9372062994310682837068) (lf 17114587351) (lf 17114587351)) (node (lf 8121032793) (lf 8707745985290935238668) (lf 8121032793) (lf 8121032793))) (node (node (lf 7181033515) (lf 117653516173347) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906183) (lf 8855446057362144362542) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 1130512367516958732) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 9002983966861419020308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 8560181070686570725444) (lf 1543626759)) (node (lf 132504104607917) (lf 963870381587218460) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470319301) (lf 7896125297933001785398) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192090799) (lf 1130537660177088582) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422724115) (lf 107214061289518) (lf 3422724115) (lf 3422724115)) (node (lf 516139) (lf 6715425585324827770924) (lf 516139) (lf 516139)) (node (lf 1117015867454570696) (lf 9298077857433082495048) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 134705544077493) (lf 108860778528776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1466531) (lf 954868679756505152) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 6715425586424339398702) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1117024657037197390) (lf 1876163) (lf 1876163)) (node (lf 2056435) (lf 81373390077966) (lf 2056435) (lf 2056435))) (node (node (lf 90673421238059478307602444) (lf 1080980466318344259) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 7822284277342989189172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712016103) (lf 1130485979774369812) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 7305793441184017317910) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 98966985670684) (lf 135253218738246) (lf 7305658333200028598407)) (node (lf 7852171315) (lf 954873077803057180) (lf 7852171315) (lf 7852171315)) (node (lf 48934106488855) (lf 8855446061760190873654) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211049) (lf 1130534364192292972) (lf 7584211049) (lf 7584211049))) (node (node (lf 98966046916740) (lf 900818892459933748) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575917) (lf 9297978762848117375020) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 9150593976835685220424) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 6051198665889813790732) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 30239724199943) (lf 954873077803057219) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 9298239994716249522262) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 8781442890692871716878) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8707709974640019669132) (lf 1144031961552699459) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 7896125296833490157620) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943819) (lf 1130512368188047382) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 7305658340891777351716) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 8707836070477622345764) (lf 1335435)) (node (lf 131403519221903) (lf 1144052852273938499) (lf 131403519221903) (lf 131403519221903)) (node (lf 794697) (lf 9298122882434240004148) (lf 794697) (lf 794697)) (node (lf 130307900154029) (lf 1130537658029604902) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3020136461) (lf 131954482479132) (lf 3020136461) (lf 3020136461)) (node (lf 7986405427) (lf 138546787237916) (lf 7986405427) (lf 7986405427)) (node (lf 9076798001593970114710) (lf 7896125303430559924288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 729111) (lf 864791194952532022) (lf 729111) (lf 729111)) (node (lf 8523341879) (lf 8265060173910305767468) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 9371900864724097204300) (lf 16980353237) (lf 16980353237)) (node (lf 9150697582724241866934) (lf 6493992581253686394892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11879620745) (lf 1008918479804039244) (lf 11879620745) (lf 11879620745)) (node (lf 7047028805) (lf 1008901980485697582) (lf 7047028805) (lf 7047028805)) (node (lf 7047274567) (lf 792708304429342728) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8560036929110215540756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 118758396592166) (lf 11074084997)) (node (lf 4362477613) (lf 900818886352863260) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 9371810780636921724982) (lf 1744981) (lf 1744981)) (node (lf 9298240007367613317292) (lf 1130531062973005892) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222791) (lf 963864884028997667) (lf 11745222791) (lf 11745222791)) (node (lf 450613) (lf 1144037459110920220) (lf 450613) (lf 450613)) (node (lf 119311441764553) (lf 9150548936441364922432) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905641320629) (lf 9002758780282980319240) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1564815) (lf 1135007169977540662) (lf 1564815) (lf 1564815)) (node (lf 106115624304816) (lf 9298113870836938735660) (lf 106115624304816) (lf 106115624304816)) (node (lf 1585320401457348696) (lf 1080980466318344270) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905641238745) (lf 108861046964236) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745452171) (lf 131952334995534) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 9150666020136072118318) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1130484879860072462) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 134150351650836) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 8560262135479863541828) (lf 4764917767)) (node (lf 3691421747) (lf 1135007169977434140) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 9371864823832450269238) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773485231) (lf 1130531064315183192) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 1008901980485607470) (lf 12013723795) (lf 12013723795)) (node (lf 1548467) (lf 7822230229749414133804) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 1008916274136858696) (lf 761931) (lf 761931)) (node (lf 9150688575524852891828) (lf 129751499767816) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10773348927598900822020) (lf 1080969474624847936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 7896017207143898185774) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 1144050653250650190) (lf 1892547) (lf 1892547)) (node (lf 14020088513050675216444) (lf 6493992582353198022670) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 97318390243469) (lf 1117009268907638868) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 9298023803242437673012) (lf 5167947789) (lf 5167947789)) (node (lf 16175145189) (lf 1130511268542185492) (lf 16175145189) (lf 16175145189)) (node (lf 3350935) (lf 8560181045397803286550) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598025) (lf 105557613084700) (lf 134154915053656) (lf 598025)) (node (lf 7852171285) (lf 1117002666804314140) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038939215151126) (lf 9150666024534118629430) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722695729) (lf 1130538762373087342) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 116560313360516) (lf 98961281540148) (lf 116560313360516) (lf 116560313360516)) (node (lf 8389107765) (lf 7822284272944942678060) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967398977738) (lf 9372026963314640552008) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204444672231) (lf 7305577262904345001996) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10847144907794593103878) (lf 963880284506996808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963880284776317062) (lf 9371810776238875213870) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 9372081014206750490710) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678910) (lf 8560181040999756775438) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 26941189316623) (lf 1117015865977405536) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731147) (lf 9298077846437966217268) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 1130534358420930582) (lf 1941613) (lf 1941613)) (node (lf 3457357) (lf 91270471270436) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 9002803831672416895012) (lf 77978150488493595035746308)) (node (lf 34637770711055) (lf 1135039058432458864) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510207053) (lf 1080962874132250676) (lf 6510207053) (lf 6510207053)) (node (lf 68727060930605) (lf 792723697592205339) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 80396297311661228071944203) (lf 10939383836) (lf 135255500439656) (lf 80396297311661228071944203)) (node (lf 103915996881045) (lf 963882476215304220) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881991) (lf 7527172407557188288576) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074417) (lf 5239505895649074839560) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429642899) (lf 1008905283517022260) (lf 14429642899) (lf 14429642899)) (node (lf 12953559213) (lf 7527172396562072010796) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 963882476215320652) (lf 6510321693) (lf 6510321693)) (node (lf 136905775308983) (lf 6051207673089068548108) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12282290311) (lf 1117002666804314179) (lf 12282290311) (lf 12282290311)) (node (lf 4899528773) (lf 9298059828740921819182) (lf 4899528773) (lf 4899528773)) (node (lf 15638241445) (lf 9372063005305799114848) (lf 15638241445) (lf 15638241445)) (node (lf 3187075) (lf 6493929535256949604372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3514795) (lf 9076861023945032040484) (lf 1089541)) (node (lf 8781505959783715651750) (lf 94563234840604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 9371954894725486215220) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 1130522265537675312) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835717) (lf 138551552344092) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424633159703) (lf 1117009263874179100) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 954868679756595264) (lf 66526963769431) (lf 66526963769431)) (node (lf 16309182643) (lf 81372987424776) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056275651919880) (lf 918834384642531382) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114341567) (lf 954857684640317484) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 9371909871923351961676) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393817) (lf 7231871351402665394188) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 127555161342116) (lf 1135019267223158860) (lf 127555161342116) (lf 127555161342116)) (node (lf 7047159881) (lf 8265096203806836424750) (lf 7047159881) (lf 7047159881)) (node (lf 7986798663) (lf 1130533257969762312) (lf 7986798663) (lf 7986798663)) (node (lf 3440925) (lf 8560172037099036901396) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 108863462883376) (lf 11074183301)) (node (lf 106114751783085) (lf 1080962874132037660) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327135043605) (lf 8265042165009354391606) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438324303) (lf 13153894427) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 122889) (lf 1135001675037114412) (lf 122889) (lf 122889)) (node (lf 532533) (lf 1144050653250650140) (lf 532533) (lf 532533)) (node (lf 123709622493385) (lf 9298276011418640646208) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104933028021) (lf 7969876220142187741192) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 303139) (lf 900825483422752832) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9298122878036193493036) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1117010363385823310) (lf 942181) (lf 942181)) (node (lf 136905708339416) (lf 129751768203276) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 59926672416805) (lf 136352529055822) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044945627757707400) (lf 7896026217641687826484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 1130512367651176462) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457325) (lf 8560027923010472411158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3441023) (lf 129755526299716) (lf 13355786375)) (node (lf 16308936883) (lf 954868679756480540) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 1116992771199713334) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144046262788374702) (lf 14496235547) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5704425491) (lf 1116988373153112110) (lf 5704425491) (lf 5704425491)) (node (lf 2056383) (lf 7084369473998944649260) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 9150539933640156676168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511255) (lf 5534662810227242549260) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15369412773) (lf 1135012667535679552) (lf 15369412773) (lf 15369412773)) (node (lf 7822338331541218279556) (lf 7527091332868290822190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 9371909876321398472788) (lf 1990851) (lf 1990851)) (node (lf 1139548161054703804) (lf 8781388847497343172622) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 130304812884133) (lf 1008923977362178134) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 8265042163909842763828) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145161) (lf 1130534358286712852) (lf 16175145161) (lf 16175145161)) (node (lf 3547567) (lf 118757322850326) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 8560172045895129923620) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 1144046259834699888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7584096335) (lf 7896161325630509187124) (lf 7584096335) (lf 7584096335)) (node (lf 110016824881924623630630988) (lf 1130500274633703462) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 116553870237724) (lf 11476787339) (lf 11476787339)) (node (lf 846776247694688404) (lf 1135019264605519900) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804116164759) (lf 8265042170506912530496) (lf 135804116164759) (lf 135804116164759)) (node (lf 1085498367919587504) (lf 76974940848136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145159) (lf 1080962874132160564) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 8855337969871575646252) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1135019264605536332) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 7305586270103599759372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 7896125293534955274286) (lf 5973286983) (lf 5973286983)) (node (lf 16443547845) (lf 9372081032898448162936) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 9076473705580984451092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3228003) (lf 96768163708966) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 900815587817930780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430150867) (lf 9298276004821570879540) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 1098975073886666779) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112161729912970) (lf 864785697394393132) (lf 112161729912970) (lf 112161729912970)) (node (lf 855784546461073558) (lf 1080981565829988380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769429) (lf 1135012667535769664) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867093) (lf 8559964864919107715080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478020865789331144716) (lf 1008906378532118582) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 1116987273641574444) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 9298239989218691383372) (lf 15101321431) (lf 15101321431)) (node (lf 8121147481) (lf 96766418878476) (lf 8121147481) (lf 8121147481))) (node (node (lf 127555161325704) (lf 1144026463994478659) (lf 127555161325704) (lf 127555161325704)) (node (lf 119310502125765) (lf 9150548926545760272430) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 16845438984) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 8781541973183208931348) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 130853695766576) (lf 1543577607)) (node (lf 132504104607919) (lf 918834384642424860) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726246480931749908) (lf 9371846809433940754486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438291503) (lf 1130531063107223622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 401417) (lf 864786796906020910) (lf 401417) (lf 401417)) (node (lf 516157) (lf 7822203208151649861676) (lf 516157) (lf 516157)) (node (lf 1008925627905638600) (lf 7896125307828606435400) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664461525) (lf 7969885227341442498568) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 105558351306816) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1117015860944044110) (lf 1892581) (lf 1892581)) (node (lf 1040507) (lf 5534689832924518449166) (lf 1040507) (lf 1040507))) (node (node (lf 90673421238059478307651620) (lf 139651063988302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 7379562419573154644020) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1130537656418992142) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 91269531746326) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 94568939094044) (lf 127556637229126) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 1135012667535654940) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834291348) (lf 9150548930943806783542) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856946281) (lf 1130534363923857512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065187498) (lf 7822239236948668891180) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056413) (lf 9150548940839411433544) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 7305550241306580729868) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 125906229436549) (lf 109956397858883) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 9150404811357684154414) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 9298276022413756923988) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 7231871352502177021966) (lf 2089087) (lf 2089087))) (node (node (lf 8707709976289488486564) (lf 1117010368419266646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 9371846808334429126708) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1130494776001740822) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 134150485868566) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 8707755005684329529380) (lf 1335431)) (node (lf 97318524510375) (lf 1144050655733727352) (lf 97318524510375) (lf 97318524510375)) (node (lf 7584096333) (lf 8265105214304626065460) (lf 7584096333) (lf 7584096333)) (node (lf 132507057873069) (lf 1130531060959739942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1155085) (lf 123151745310748) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 123151745400860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 9371846814931498893376) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986913395) (lf 5534689829625983565832) (lf 7986913395) (lf 7986913395))) (node (node (lf 5972877333) (lf 1135006070465912884) (lf 5972877333) (lf 5972877333)) (node (lf 4362592303) (lf 918828887218683948) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 8855392030659290234956) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968363734) (lf 9076473701182937939980) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11879637129) (lf 954875276826345539) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964745) (lf 9371864819434403758126) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130484879457419272) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 8707755006783841157158) (lf 4630814725)) (node (lf 4362477615) (lf 1008901980485435420) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 864791189248278582) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 1130512371275055172) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3154239495) (lf 107213927071788) (lf 3154239495) (lf 3154239495)) (node (lf 1107989974220062870) (lf 1080987063388209180) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288969) (lf 9150539929242110165056) (lf 6510288969) (lf 6510288969)) (node (lf 112434528969722038816768052) (lf 7305649318299359805448) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237135) (lf 1116992771199623222) (lf 1237135) (lf 1237135)) (node (lf 1441187619047702576) (lf 8265096202707324796972) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827031) (lf 9372081008709192351820) (lf 1827031) (lf 1827031)) (node (lf 136905775554793) (lf 107761535320076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745468587) (lf 117653516173379) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 9150593962542034059310) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 1130522263121756172) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 118757188632596) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 9002902928456405270596) (lf 2617368583)) (node (lf 16174817457) (lf 1008906378532012060) (lf 16174817457) (lf 16174817457)) (node (lf 117112149942421) (lf 8855355989767643299894) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203907735783) (lf 1130538759688732742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 954858784151855150) (lf 10134659219) (lf 10134659219)) (node (lf 417835) (lf 7379508371979579588652) (lf 417835) (lf 417835)) (node (lf 1117015867454554312) (lf 9371864833728054919240) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 9298276040563618513108) (lf 8560262102494514708488) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351717) (lf 963875884313002048) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 7379508373079091216430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1135039055815114830) (lf 1876131) (lf 1876131)) (node (lf 2056427) (lf 6051207674188580175886) (lf 2056427) (lf 2056427))) (node (node (lf 97318390292621) (lf 1080980471888609364) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 7896071253637961613364) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1130494775867523092) (lf 15638257865) (lf 15638257865)) (node (lf 3391803) (lf 7969876227838769135638) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 100066497314844) (lf 127557845188696) (lf 1122313)) (node (lf 64324987412517) (lf 963880277192015900) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 9150593966940080570422) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856913457) (lf 1130537662727225452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 116558232961156) (lf 918833285130780707) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575901) (lf 7379562415175108132908) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 9371954905720602493000) (lf 1728715) (lf 1728715)) (node (lf 140204444672243) (lf 6124985642184786214924) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 56628540203047) (lf 954873085252239432) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 864786791201767470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 9372026971011221946454) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 96766553096206) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8707709976289488437388) (lf 1080987068958376032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097464460) (lf 8265060178308352278580) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943787) (lf 1130522263792844822) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 7969741127546529169444) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597579) (lf 3375457) (lf 118758262374436) (lf 1597579)) (node (lf 131403384971407) (lf 819749693805658140) (lf 131403384971407) (lf 131403384971407)) (node (lf 925769) (lf 9371909858729212428340) (lf 925769) (lf 925769)) (node (lf 139104396091621) (lf 1130538757541249062) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167620109) (lf 136350381572124) (lf 5167620109) (lf 5167620109)) (node (lf 3691307031) (lf 139646433083420) (lf 3691307031) (lf 3691307031)) (node (lf 1777753) (lf 8855355995265201438784) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 7305577260705321746440) (lf 16443662547) (lf 16443662547))) (node (node (lf 172041) (lf 864791188510081078) (lf 172041) (lf 172041)) (node (lf 8523341871) (lf 8855355984270085161004) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 8265105227498765598796) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957162926262) (lf 7305649320498383061004) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15637815461) (lf 1080976068271767619) (lf 15637815461) (lf 15637815461)) (node (lf 4899512329) (lf 1080959575597367342) (lf 4899512329) (lf 4899512329)) (node (lf 7047274535) (lf 1130511267736879112) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 8707610881700160389140) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 130853024677926) (lf 13221568645)) (node (lf 62126769446957) (lf 918833285130780700) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 7527172402059630149686) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 1130533261996294212) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 1008900885470511148) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120623157) (lf 1117024657037197340) (lf 8120623157) (lf 8120623157)) (node (lf 136903762043093) (lf 9298122889031309770816) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664576213) (lf 91268592222216) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14966513807) (lf 1144014371850010678) (lf 14966513807) (lf 14966513807)) (node (lf 565315) (lf 9371900847131911159852) (lf 565315) (lf 565315)) (node (lf 15101321433) (lf 1117009263874179150) (lf 15101321433) (lf 15101321433)) (node (lf 1121531563521933528) (lf 8707836057283482812428) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15772016811) (lf 131948912164931) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 7084369478396991160372) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1130485979371716622) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 6125057705276382412822) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 8707836088069808390212) (lf 4765048839)) (node (lf 3691405331) (lf 1144014369366392860) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206597) (lf 954863182198456374) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773452463) (lf 1130533263338471512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 1008913530592428078) (lf 14161207443) (lf 14161207443)) (node (lf 1548459) (lf 7896017206044386557996) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 1080973869248528456) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 130851011411976) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12148121765) (lf 1080969471201927232) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 8264952088618760306734) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 1144052852273938510) (lf 1892515) (lf 1892515)) (node (lf 14020088513050138345532) (lf 7231862345302922264590) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 130304007577765) (lf 1135023665269669972) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315496973) (lf 7527172400960118521908) (lf 7315496973) (lf 7315496973)) (node (lf 16712016101) (lf 1130512368053829652) (lf 16712016101) (lf 16712016101)) (node (lf 3375425) (lf 108861718052886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490004103) (lf 109962102112284) (lf 135254426697816) (lf 13490004103)) (node (lf 64324987297813) (lf 1135017065582231580) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511405016791359471638) (lf 9372026953419035902006) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584194609) (lf 16846274670) (lf 7584194609) (lf 7584194609))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 7896071249239915102252) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 9298276015816687157320) (lf 1810525) (lf 1810525)) (node (lf 140204444672215) (lf 8559955859918876213260) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10847144912192639614982) (lf 1008916280780783688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035937878814244998) (lf 900815588220796974) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 9150666047623862812768) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 108861181181966) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 61026184060967) (lf 1144037461594194016) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449731143) (lf 9371864822732938641460) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930667) (lf 1130537656955863062) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178833) (lf 7231916400593078714404) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 1106053) (lf 3359063) (lf 96768029491236) (lf 1106053)) (node (lf 61027123585063) (lf 1135039060579942512) (lf 61027123585063) (lf 61027123585063)) (node (lf 647245) (lf 1116991671688085556) (lf 647245) (lf 647245)) (node (lf 62129722466349) (lf 1130512369127571492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 5235040284) (lf 130857722298476) (lf 9597722763)) (node (lf 134702859460773) (lf 1008918473160097820) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 900825483825446976) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856689) (lf 5460866824533992112136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 1008905279020490804) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 900814488709169196) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 1008918473160114252) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421719) (lf 6124994649384040972300) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15503646887) (lf 1117002671837872200) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964805) (lf 9371846805035894243374) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 9372081019704308629600) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 7231799298206673846292) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 129753378816036) (lf 2483101701)) (node (lf 8781442908838841073806) (lf 963864884028997660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933395) (lf 9150666023434607001652) (lf 5704933395) (lf 5704933395)) (node (lf 132507057627309) (lf 1130531061630828592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 94567463469188) (lf 139648916504604) (lf 94567463469188) (lf 94567463469188)) (node (lf 135801968418983) (lf 1135023662652096540) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 963875879145553984) (lf 6510288983) (lf 6510288983)) (node (lf 9224480056519836713138) (lf 6124994647185017716744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 954863182198366262) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 963864884029276204) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 8855446073854818779212) (lf 6376054863) (lf 6376054863)) (node (lf 8121147509) (lf 7305658327697637818380) (lf 8121147509) (lf 8121147509))) (node (node (lf 1044931881714614408) (lf 1135019264605519939) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5973286921) (lf 9150539919346505515054) (lf 5973286921) (lf 5973286921)) (node (lf 7986798631) (lf 1130534357481406472) (lf 7986798631) (lf 7986798631)) (node (lf 3473693) (lf 9076680871163843870740) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 8707836077074692112432) (lf 13221666949)) (node (lf 132503030849709) (lf 1116991671687872540) (lf 132503030849709) (lf 132503030849709)) (node (lf 102762974726248130400632900) (lf 8855337975369133785142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438324271) (lf 13154345028) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 401423) (lf 1135014320024813612) (lf 401423) (lf 401423)) (node (lf 8120705077) (lf 1144052852273938460) (lf 8120705077) (lf 8120705077)) (node (lf 136904298930389) (lf 9372062987713613070400) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641205973) (lf 8560172030501967134728) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 319523) (lf 918839888039215168) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9371909854331165917228) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1135024762163740750) (lf 876647) (lf 876647)) (node (lf 136905574121688) (lf 130851279847436) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 59926672416781) (lf 138546787237955) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874296258696) (lf 8264961099116549947444) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13282196222757368004680) (lf 1130522263255973902) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506477) (lf 90170020102166) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3473791) (lf 8560262136579375169606) (lf 10134610055)) (node (lf 12282388627) (lf 963875879145439260) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 1135007169977630774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788341934) (lf 14496522328) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3557007381) (lf 1135002774548742190) (lf 3557007381) (lf 3557007381)) (node (lf 1466539) (lf 7379517379178834346028) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 9298113886230101524552) (lf 1827037) (lf 1827037)) (node (lf 69827109511223) (lf 6051171644292049518604) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15369281669) (lf 1144019866924638272) (lf 15369281669) (lf 15369281669)) (node (lf 8412634141899923931268) (lf 7896026214343152943150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 8855446078252865290324) (lf 1990819) (lf 1990819)) (node (lf 1139548161054572732) (lf 9002749776382260445198) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 130303739076749) (lf 1080981565829988387) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 8855337974269622157364) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016073) (lf 1130537656821645332) (lf 16712016073) (lf 16712016073)) (node (lf 3178821) (lf 127553416003606) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 107763145932836) (lf 1597573)) (node (lf 91277957880799342247591950) (lf 1135043456478969976) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 794703) (lf 8265096207105371308084) (lf 794703) (lf 794703)) (node (lf 110016382146554406048989228) (lf 1130511269750145062) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624270987) (lf 116561319460892) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675319574692) (lf 1144026463994478620) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116066455) (lf 8855337980866691924032) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990128) (lf 5460875831733246869512) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963870385950048390) (lf 1116991674574110772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898681516) (lf 9150485875051465343020) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241755165) (lf 1144026463994495052) (lf 6241755165) (lf 6241755165)) (node (lf 140204310323383) (lf 7969669056758351577100) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11879637157) (lf 112155421147203) (lf 11879637157) (lf 11879637157)) (node (lf 7047028807) (lf 8265060175009817395246) (lf 7047028807) (lf 7047028807)) (node (lf 16443547813) (lf 137998641618964) (lf 16443547813) (lf 16443547813)) (node (lf 3416479) (lf 82473304375316) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3260771) (lf 7305793449980110340134) (lf 4630618117)) (node (lf 1450033) (lf 918829986595848220) (lf 1450033) (lf 1450033)) (node (lf 16309199059) (lf 9372080995515052818484) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 1130537658700693552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112161729912964) (lf 864785690951942188) (lf 112161729912964) (lf 112161729912964)) (node (lf 1107989974220161190) (lf 1117010363385823260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 1144019866924728384) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 9002686722688942260232) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164980977407000588) (lf 1080963977066709046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 1135001672419491884) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 9372026965513663807564) (lf 17114603743) (lf 17114603743)) (node (lf 66528306077785) (lf 7305793435686459179020) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1400875) (lf 116553870327875) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 9298122879135705120814) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 666609718919331852) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 108861583835156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 135251742343216) (lf 2617319431)) (node (lf 12953460909) (lf 100060793061404) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400518164) (lf 918834384776822838) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69826438094895) (lf 1130533262130511942) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1225005487863463944) (lf 900827139535339566) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 499755) (lf 7895990184446622285868) (lf 499755) (lf 499755)) (node (lf 1117015867454570708) (lf 8265060189303468556360) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104664461493) (lf 8560181037701221892104) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 107215269249088) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 9371954890327439704108) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1135030259721961550) (lf 1925349) (lf 1925349)) (node (lf 2072827) (lf 6051198666989325418510) (lf 2072827) (lf 2072827))) (node (node (lf 90673421184014633310388236) (lf 963886874261880899) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 1130538755930636302) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391797) (lf 7305703369191469744150) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 107213926793244) (lf 129755660517446) (lf 13355901063)) (node (lf 1482805) (lf 918844280247222300) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9298122883533751631926) (lf 1761367) (lf 1761367)) (node (lf 7584211053) (lf 1130538761970434152) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136283283) (lf 864790095440904244) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 7896026213243641315372) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 9298122893429356281928) (lf 1827027) (lf 1827027)) (node (lf 69826975162455) (lf 7969633027961332547596) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8412526040113556504708) (lf 109964249645128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 9371765740242601426990) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 8855446079352376918102) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 8707610878401625505806) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8707655931444491223180) (lf 1135024764781297750) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464516) (lf 918833285265195060) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 1130500273559961622) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 135249997512726) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 108862657576996) (lf 1597575)) (node (lf 97318524477583) (lf 1144050653250650179) (lf 97318524477583) (lf 97318524477583)) (node (lf 794701) (lf 8855401024664405458996) (lf 794701) (lf 794701)) (node (lf 139104127639757) (lf 1130533259983028262) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946263563) (lf 123158389325852) (lf 1946263563) (lf 1946263563)) (node (lf 1098981675319459988) (lf 131948912164892) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076770979996205891734) (lf 918839882334961728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852679219) (lf 6051198663690790535176) (lf 7852679219) (lf 7852679219))) (node (node (lf 188425) (lf 1144013272338382900) (lf 188425) (lf 188425)) (node (lf 8523358271) (lf 7822338316140471222316) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 9150539935839179931724) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957968363702) (lf 82472767504396) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637815463) (lf 954875284275494988) (lf 15637815463) (lf 15637815463)) (node (lf 57729259986953) (lf 954858784151945262) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1130485978969063432) (lf 7449944167) (lf 7449944167)) (node (lf 3358987) (lf 8560027921910960783380) (lf 3358987) (lf 3358987)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 8781541983078813581350) (lf 9463472261)) (node (lf 62126769446959) (lf 819754091852234780) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309182611) (lf 8855301946572114755638) (lf 16309182611) (lf 16309182611)) (node (lf 9298240007368015970476) (lf 1130522266879852612) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5301985295) (lf 954857689941966892) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 1117015860944044060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 9298113881832055013440) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028083) (lf 90169080578056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1564823) (lf 1116999922186387510) (lf 1564823) (lf 1564823)) (node (lf 12953575601) (lf 8855392013067104190508) (lf 12953575601) (lf 12953575601)) (node (lf 2089183) (lf 963886874261880910) (lf 2089183) (lf 2089183)) (node (lf 136905775554777) (lf 7969885229540465754124) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11611234443) (lf 117660831105102) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 9298167915131978907694) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1130537656284774412) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 9003056024455457079316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 9076689904751377694788) (lf 4764852231)) (node (lf 1080969475564880044) (lf 1080963973643681820) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704738771141) (lf 9150503894947532996662) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192058031) (lf 13288562758) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1008901980485435427) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558540946620442) (lf 7527082324569524437036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 954873077803106376) (lf 778333) (lf 778333)) (node (lf 9298276040563618513076) (lf 118756383326216) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10773348927599370608674) (lf 963875879145463872) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747322053) (lf 7527082325669036064814) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1144046255204073550) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 82472901722126) (lf 2072701) (lf 2072701))) (node (node (lf 130303739125925) (lf 1117009266760155220) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996997) (lf 8855301945472603127860) (lf 5167996997) (lf 5167996997)) (node (lf 136905372803301) (lf 792714901499109396) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440955) (lf 8560172038198548529174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 73735) (lf 100060054863900) (lf 129756868477016) (lf 73735)) (node (lf 3557072917) (lf 1008916274136809500) (lf 3557072917) (lf 3557072917)) (node (lf 65426780905495) (lf 9298167919530025418806) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584210993) (lf 16846258284) (lf 7584210993) (lf 7584210993))) (node (node (lf 116560313360530) (lf 918833285130903604) (lf 116560313360530) (lf 116560313360530)) (node (lf 8389140541) (lf 7527136367765052981292) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 9150666034429723279432) (lf 2056403) (lf 2056403)) (node (lf 136905775538391) (lf 6493920523659648335884) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10846928735012479320070) (lf 963880282359513160) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 7896071250339426730030) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 9298276023513268551766) (lf 7315693605) (lf 7315693605)) (node (lf 115457101795695841518534718) (lf 7305793436785970806798) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1433647) (lf 1117015860944044067) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8855355988668131672116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 1130531059885998102) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 8560036937906308562980) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 8781695104366632828964) (lf 1335443)) (node (lf 131403384938639) (lf 864785690750451740) (lf 131403384938639) (lf 131403384938639)) (node (lf 925793) (lf 8855446060660679245876) (lf 925793) (lf 925793)) (node (lf 132507057823949) (lf 16845684774) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167751181) (lf 136347495456796) (lf 5167751181) (lf 5167751181)) (node (lf 7986405415) (lf 963886874261880860) (lf 7986405415) (lf 7986405415)) (node (lf 53332287348821) (lf 9150503900445091135552) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662515) (lf 8559955857719852957704) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972860937) (lf 900819991971561526) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 9150503889449974857772) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 8855401037858544992332) (lf 1826911) (lf 1826911)) (node (lf 9372058511608756486326) (lf 7969732107153134878732) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15637717129) (lf 1080976073842098252) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745221) (lf 1116988373153202222) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 1130512367248523272) (lf 7986864231) (lf 7986864231)) (node (lf 3522841) (lf 9002803822876323872788) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 135251071254566) (lf 10000375941)) (node (lf 7583703085) (lf 98961281417244) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610181) (lf 900819986267308086) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574799) (lf 1130534361507938372) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1006739465) (lf 1008913530458210348) (lf 1006739465) (lf 1006739465)) (node (lf 532535) (lf 1135039055815114780) (lf 532535) (lf 532535)) (node (lf 123709622509769) (lf 9150666030031676768320) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664576181) (lf 7305703361494888349704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 122058542596238) (lf 1144014369366499382) (lf 122058542596238) (lf 122058542596238)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 1135023662652096590) (lf 15101305049) (lf 15101305049)) (node (lf 136905708437736) (lf 9076770938758344933388) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8633859947400709554314) (lf 131954482479182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 7379517383576880857140) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 1130494775464869902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 6493992586751244533782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 118760409858116) (lf 9597689991)) (node (lf 7717969971) (lf 900825483422728220) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 963870381587415094) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144046262788374758) (lf 1130534362850115672) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 945853788350218387) (lf 1080959579020197934) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 1117002666804363336) (lf 778323) (lf 778323)) (node (lf 9298276040562678857908) (lf 134149546344456) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11611185285) (lf 1116998271643877440) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 8855247898978539700270) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 8855401042256591503444) (lf 1990891) (lf 1990891)) (node (lf 114852565098911132447113276) (lf 7305649321597894688782) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103915728511117) (lf 1135023662652096579) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 900818886755680308) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 1130522263658627092) (lf 15638241481) (lf 15638241481)) (node (lf 3408193) (lf 8560262110191096102934) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 109955995164700) (lf 129757942218856) (lf 13490004101)) (node (lf 93091568025196665124454420) (lf 1144024264971190300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215052822) (lf 9298276005921082507318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584161841) (lf 1130538762775740532) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838659591) (lf 954862082686738484) (lf 5838659591) (lf 5838659591)) (node (lf 8389107757) (lf 8855301941074556616748) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 9372062992111659581512) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672183) (lf 8707529812508821061644) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282355879) (lf 1080973872671359048) (lf 12282355879) (lf 12282355879)) (node (lf 8486466154191170060422) (lf 7896107279136445759534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 9298240000213807661152) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 118756785979406) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 61026184060943) (lf 1117024659922944112) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181903) (lf 954862082686828596) (lf 5302181903) (lf 5302181903)) (node (lf 68726792478765) (lf 1130538756467507222) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211601) (lf 7305703376888051138596) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p30701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a4236520580ba48121b4c34506d148362a78662a41713d42788490a41300dc0405207853a05f28fec345008647f2902c5a5239a461e0a39186a40717ac3075201867e0a948d791dd239b47343fb51ff8032002c05351fd87da0d9a1f5c3eb07ca13ea8fdc1f7017947e601f80a8a3ef1bd42b451f580a21692424c7db109120ae427882b0a9547ce04380bca3e300fc04481d5014d47be0a3804f230f169c8c351ed867a00a41a951eb8bda198a8f4c6810b56198a8f3c46f23cb0a6408751db868a476a8f1d1bd0c6147860148498a3bf051c2d382a502f9476e02391daa3bb051c2d4817ca3b70ee41b451d98fee47340bd51d7807e45522d2c33f0b4a11c41b94837906e1efa8eac007002e163422b8368a3a7001c009845901e947460ef81d505d9473e87a87f4a39b206c3de51cb83c20fb405551c98ada171a8e3c5b30e3e47162af8668a387171c8c191c1a2c620ca8dfc1fd02f546f62af86d489330cf42bc843f06a5125e24b84ef0931443e038910ea37710b424a51b98d3616342b451b788820d4a8dac58d08ae45c23f1c3450fc546ce01f9188a3630a948d448378fb620dc2e151af8b4a11dc1b942b58b7201941bf42b385660b8415a515b828a456a8d4c147235146b60a3829f02fa45e42e451ab8efa19a28d4c59d00b205f21bcc34706f10a5e035837c82c7058c0788293852e0b6c14951a7890e0de28d2c4ed09ce0cac3be46df8dfe117236cc0d501e518ee36f85510db118de31d854f0c6d468e3a5850d013e452430581d110b321643e2c83f0f8932de35786b1196d46862cd85c6a33f06c4108519d8b2205ba8cdc45509f5466604380a6a32f1a6c36b5195864e0ab2683c411083e106468350a384221d348515193813e2a1a8c8c0d501f11c762f686388e331c642ac871ca31f053c0c6c5bb031946361a285130a2a0daa8c5c7170e2a0aac2495189810e02a2217c42f0d4d461e14f817ca30b16a48c1c33f06e1460619f805d06e5210641e8840a2ff0984176517d808e03d28bdc14f0b6e15a2241c0dd090610e28bcc66710651ff68b187fca2ef06d41115175881e33728b9c44710ae200e4258802a2e30d141dd803d06d145be2b487530d4213ea8b6c2c3059630c2429c0050f5a21343c1478f90a61e3c8b5c81f0a7545a617b8758a2cf0cf41a85165805a00d477c5163909a1fca0acc14502b11d663a58758a2c30184040515d8ea645728afc33d0ae20e6c1a8515d8d3a13ea8adc2770ae600c40ad51598ae20e7c2e351578da21d9a8aac0d501e902be29b83310efd02b60568009015d1f863f0853aa2a714641ab83f0a2a31d4429987110ef9453e2f08692a29b0c943a886f50ef944be18a912e8d9b1b3435e8568a2971d34372876ea2930bfc305875c8fc30cd441188250fc11da63a883250a5e1df42d983070a2e1da42f6913ea28f14bc8a151458e9e146c361876aa2871d44192877ea28314743b4513f8e9e1d9c3b4869b0b0e15a207dc24d0d1503de07b800b01f51e2602383648f0f00143c48786a27b17cc1e9438180de0e0289dc7510dea1df427786a6a273217c40e479d90961e721c0c347091e16e41c051198b060d8a3bdc6750b2e172222ec32b0ef5114e229845d09f5000e0018001223144de13482eca26b14641fa51338d961d0a898c261055d44be17b8334a25b0c2c186816ea25721344195091a1222a2c04f8a2aa253035408747818ea21e02893c42d09f544961d7911aa24716241f4836aa243372c27d511f8f5e20d23f7c81b0fdd1ebe42787aea23b1a6c38d511b8b5e445a3dac0d5008a0a2c07c478d8f1a1ed288cc5710b8e439c1a9437b868e0dea88bc34706f9443e1a3910ea22b057c01151138b1618d2888c5ed0cbd443e2de837ca21b053c0c6510b8a321192884c5b9220f0d1c1c05105868e16f41c05103829e16f40c651018c4e0fca422c305067520ee422883aa1ff1a6c36a50fd8a2a0fc287dc51721f30c2c87bc74f0ed143d642787e8900f218440350f38f46207a3e1c8550f8543c684f881e901b209440647918f22202a877c249067543b63f7881b0f6543ae28e83f6a1d30c14865477b8ea21dea873c7e9109e20d2872c317063a2dc2871c6af05f61d6a870c5ed0c65437e0da8224a1bb16b42f450db8a9a1c5a86cc5590abe197a86bc54d0a9e197a86ac79310b5434e04a85fb219543462d98716a1670bf485950cf8e9a14ac31f876ea18b0be486250cd82a2054c17650cb836a07c284cc74d0c7e4262864c3d109f5431e3a7830d0c5e1daa853c74b214d43163a585110d5e1d6a861c7df0f4721543d150c182ba42fe18481eaa17b0bdc1798b108f9f21543e750bb86920d2c27d50b98942109422550b7884a11ea85ac60503a142ce28886050eb942c613090aca15f0bdc17a8a7ca15b06d418482eca157049c2888130a153427c3ef50a78a221d6a3f1c58d06d1199e42687b68ccb19942ab86668f2b1e543f148298e9a14ac3ba47858f0a20a42a550a3a1461dd2852c2112147219c3e6c83f0f991f2643087c8a14310b4233509f90aa214a42fc86110bd427604a81f0a1370c240f65099862e14ac3ba9097866a425642f88610fb9424e18a82f5024e08c419a809b0fc204cc3c9c7930f511e663d188550f31424604d809d163d423e093850505ea04c2846c3cf07dd) (ReplayFast.packedGroup 6 0x14c41b83ff20263fcc2ce92070cce20cc0618411202a3c7241bc2b51e3233640808c3f06520ab409f82610a622f7c66d841f19ba09541628c868b9707ec0bd42b59ec20ad47ac80632296066492642b59e323d847aa85cb056a499c92f91db02263d3a15ad24d1ec6492403282b5249e16748da8f691eca3d9c15287230ce615bc41b91a8a31700f48abc58306cd3d867b081a11fff031c8034fc18b3a16a48094f61a4d2172c908803d1e3202047e0921123a6044c8c54f5f84c20a3a2e5c5cb248e3d84933838d1ebd172e2e591570342031c7ff45cb8b96480601e806501013ef602b8fbd24023efa935c29d24893ffe800838d1ffd49662d68735242d466e8e78372a017119427a83f08b97466c032914924b2402c1cd90188b93172c2a185c8a4d301941bd50b58e5642d2933c0652291499613580dea4c71c6c38a83291f8b14dc09f4fc19f8a0e3c7e0525b85ce0ada78cc06122c2496c8a4803703423c6493183ff1dce032c7ad52639ebe49860638ffe9e33496c0cc916100c2002c087829924c6452401b9261248a3c647ac5261a4c23d7a931c06124b645248b0803d202e0e14807525f9ebe0e147ae525ba2c200dc01e802500160184087829924b6497c9318f631ebe3b9c7ae859b247e1f9c87a8667106a47749288f590cfe06547ad5263a4be01848b0803d006e002c087829924b649841ff92451e33031c0618f1b032a3c62930c0c31e39497e030837aa4bb439c928525b86f6484690890130736402292cc3a50732403292bc08b07ca44f280ac5c524a215b480487e9202949562cd9182a4a701540fd859d02f549462b885c4a49f16d41bf524d9ec60e3c7af524b8e46170a924cf6307363d72923cf61074a3d8a922d165248747348ee523f87b6457a90fc7470d361d12908c38f070a4032900c5a903f6468e8d19164a3b315bc39885caa37316241b351b78bba1ce439d86a70ad146be92085a903f6468a8d6d0d90e29455e8ab9011071e40628d1c7f90f7e05ea8cdd19b20220e14805519b87320e34804518b9f2e0e3c7ca5157874a0e34809514b8b7a0dfa8a4c5af06fd451e85d919aa1c716ec8c550b58b3a46b2859c03f236d21862b6921e90ab167491f484d8b424762425c2ff2345212617f90b48fb701b43ed4847853e212241fc345237120f602e920090630cfc8d7482f80ba4842416c74b229120963a791568ed31da48a348238a52452a098c12702611d7e3a5875e82af05140ab415b828a056a099c127026504b6093812c825f049c097434f867a0d3a1aac33d06a905de0a3817686e70cfc1b9417b828e05ea0bcc14702f11dc63a687708eef1d343bb47738e9a1dca3b7c74d0edd206e3a590b28fcb1d2c871475b8e961d6a1bac33f06e91d763a5875c8eeb1d343ba47ab8fca1eaa3cfc7e50f3d1f5641287d490332094411478b90361e2a3fbc81b0fed1fee41f87fa8f3720fc3cd47d190961f423cbc8550f2d1e0e42a87828faf21843eb408590c2021240bc83d108d001642680048a9720c42a54815905e152a409c82d0a95139640c84e49023205427247d7902213923eac81709c91e5e40984e485af1f5c16b47838faa0b5a042c797010900163c180048f171e2c00252418b5201741ff9182a42b16d41bc51f580ae48528eec05d23b90ad61a382b4a33b0e548fa4297868e0a5a8c2c14d233910be3a9842e89070d2c241516580ba4612018c03122c944f61a4913ca2831d3c8a04789868a1e22896c14d2259448e1a29122a2330d1488c46a78ea61a9a0dfc151037d1de63a887788efb1d443be477f8ea21dfa1e9c34907a505be0a6816e86cb0d141b2436b868a0daa2fcc7550bf11d9e3a787668ecb1d3c3b247638e9e1d8a1bfc34706fd09b60a9826c88730d2c21c476b8e9e1daa853c301214d0d9e1a2836686c70d141b1521d8b7248728a8c32b22a102be3a880aea20701c488150c78a3a431a91ec2e705c60aba8fec66b0cbd0d4e1cf835283eb1a6c38f417d8b3a051c91e817c83df07bc16e81f4a3cf019488b51b781e60064053512b8b6a445a427c3b5068e121c15a47f38bda18c23dbc59b0f6e44ac8d047e98b1247f23ecc32721611ea63d482d7104a1f623edc0d50fd11efe3ed87be8f6f051c19f87b70fe605f48f38372901711bc08747e98556043a221c3d107e910f602f808086e316cc2f6856886a700cc8ac90e7236d0d46019833f0f721efc42787db0fd21fe41a8835306e60dc4221843d0a4e0f34272880b08f548fe3959187247b45e42e3523ba382171288ec737223948e61508477188548de1e49116a34f16e48d3480190aa20028dbc33d0ae246da91ad1d1014d48ae19f922aa337457427d80dd0871117e22f919aa4670cf41a95231828e05f2903c1470b3a481a917c30b05d947660a39215041247620c6c06d029e0aac0c6522d8a261502915c47306e546fe0a391bea4531164268480b9016212c40a522780d6441a912c5710b2e19d42e252238bde13ea910c0712209487e33d85c4a43b0d1c037848f06fd486e28c84669093013c2d38727109148661c18080a3b7160c8ed48438f7e1ad43ed8842a3b711648ed47d390c21f4c16b52178d361c5290ac5a10806460a909c55f0cc5484614e91dca41f00e4040437d868e16bc1db837c9093461c34a846d8de621243df446988d2)) (q (ReplayFast.packedGroup 6 0xcbc3bf52c790ca1dca962c64f04214b0e84a8772a583145c87b52bf8c9e42943bb4435886a037a95ec30721ed4aee2748494a54b4a9442b527981c249e295cc50d0eb94ade3508438a56b1bfc3be52b38c821dc2958c7c9042149162929244a55f182c286875e905b143441652ad8bc606b2955c3cb069a0fba954c6c50ecd4a9e26f844aa54b200c22552a381fa11ea3c5c1892329152e3c5854aa5431c24387929f8c4218542b452818a524a0294ec3170ee54a0e2959282a5372174927529985f61acc3ad5297901a11ea93ac30d24e94a560ae828ca52719043ba529184c20a42947c4f107e906160c282aca51b42a43ae528b8a2e1d9a93ac51724e94a262c68366a50f217c3ba52858f562012941c63f0ee94a063728772a4ff0c0428885fb0eb949f60ae828ea4f710b424952798d520a4293bc2e1052149d631290f6a4e716cc38a52718b720de2937c64f0ee949b637386f11ae1499e0738130a4c30b9c0f6525f8a121ab43ad525d8a56491a927c6ad214d49363ea8868888f200c22352498de21dca923c31b248b1b9c3b9425b84b61f4a406c80d10d148fe2dc91e6a4771b843b9523587a613ea7e4c463008e46e275cc45b0c753aae0bf82229d4f01bc1bd404d809a3aac02e805b1d4d3aae0268eb900b23aaa026c04d009e01447e4522f876e499a915c5a902f5484e36d86d504c248ba7f9c0691fe54846198877ca39f104420c91cea40f14bc3be512b80d644aa2bcc4450af10d4614c8351246147ee2ce873322b147c63e987c103a147962ac9212a39f459c8e79164890b164424251d38912441a34fc69f04d9336e1d68cdaa3971644024836aa27b022c89e51c38bea06fa8dfc55f0a9e1b6a242c04906d11206242848109f546be22c8788a033165c33983fd203146b62d191bea24b00fc053511d80e24492812c27920494416037911aa04f15f48b350258af6056a811c3cf0bf1408613082b09ffb0e0c7fe501f8cfe0e3c2e25019a476460a80ad16721ce1712809c02d03860562808c03304ee056a807c059053a48c2806c48924d140264018810a00b00d41c4815b223e46823f8c30921951e3601a857d200a09dc3f8878d02b540162209232a007017c9044fff807602027fec57d02b243b4919437d80ca0df27fdc06522353fe610d80bc87f3086c8f943f387e613ac1fc4ff58cce3fd48ee801923c93fde2d4805d03fa0ff48d14ff58b52017433391fb02f53fce10f8f998b6e44327b5d25d005d3da619482b09ecf166c41a883321ea458c8af840723053d6e02d922a81a316ec155911c80a73dac029819901a107660ec85f11ecd1e1e18f833a856b14ec3cb881e81a3034415a83831ed23e641dd902300ae0ffc2cd918322c620cc7ad867f0f0d3fc633f85c881a33e647b4805707fe0ad41c180c720064004399859b2306458c41980d10b913f06130828c9f7f09a42174f699f323da49304fbd837a15a27ccc19500a51e1e8018ffd0b36460c06891630f0d3e56230836a9f23166c2b891c29ed3014c03191049ecf02240df4f658b6646b27b1c46301f13d861ec915e9eb314c42a04f1d8a623c6628a85409dcf0cac1764e098a2e1d8a703c5b5220d380e02c92068f7f1f5c3d04053856a0e0c02983b703423fec7b590070f7e405a3fcc51308c91efe02a91ae80a7014c0d2478790664942068c67f200d014e15a838301a2014c7b18ff70f7e1e1c80947bf87fe49aa3c3c3b502364062029cf6b01a20ad47fd80530706481c3de87f72482046c80e83b5202d03467b58fc7056a01f403f83831dce380c7048e0720263fdc806833f07fe015c92081471f8249143fa87f905321efc087817b01a203547cb803301661e1a703cffb1f820154703810f05323d62703c0550032036c06a8f1d2462461c14c8f191c0e49048b188330b8e15c48074e079c0e40247ca85710066171c41a813721ea47448b383d501553c6680b924122c620cc78c8f5ba4a2403a78cc7210cf23c6438c87511eb53c6681281e1014d38267018ee7056a01f403f838307763c6470490131fee40641ff8057240a49044268fc1248a40843fc901f05321efc087817b0032036c0fb91c71eb70cc491a4f199ff60eec03e807f07063f0478c901107fe49049229163053220cc08780192396406c2b686790b893c6603e83831eb60a6478c810e9eb701547acd2311e3b1ef43fb9241202d3c66399807f0706006406d91cb1e3249048b188332392409a78cce07026e48d2701cee7056a01f403f8383076a0ec4701901902423e5c06a80f3021e04dc1308381055d380e78c8e031fea3fc439981210ae23e4406a91d701e647c40878137087609bc13082ed23a20a240568ff907aa0d3c3f690f5108220d435a854922b13c6680e80550242403c2b88f19106d3c6e28a83ee9e33215414c810f01aa0e047cc4ee781863c8a41bc5710e6605f215ac837056a018c0ca8f5b2412032c77342b5906e066478c82b5106e3c7402980632296065480b83ff018e046c78d4f5581de037a78dd0032002166c90491831e361fd48b190f5106600bc7fe91b5200a3d3e2b787310b8d00be017923e9e3b06540638fbe906f3dac41b82b51e323c747a745798af248ca7a7cf4f07fe3ef49358ffa9e9f499c80b4f1d834220de41b8f6a99b711641b448379ffe49a415a8f191f8e) (ReplayFast.packedGroup 6 0x4ce6057865126714ff62088d4ea7f7101c6a553f98b160a5268ec4191a3934a60e885fb0c0e450469453f7a7864cea951c6e125454fd685d913ea7e702540f953f196924d346b353ef8c4645029f6c2f526754fae5db8b4d1a9e4fa60d89374a4df14ac93753e782fe0aba9f2cc7326d229529eac7a304764f529f1c5e30d154f860aa8292a7bf1d749eed0d5255d4f6e3aa81b905d94f66184816b0d920a3a151c2a304191a3631e868ca7af2b449b48a34a7ab1f7c19a53d38d5249f29e3cad126da28d29dbd3c715e11d6635487588c9309643e9460984c642b21fdc51106024f3c098425f81764eda12ec0b7063206c411982ff0e96049c04d936d0f421e9c3e487d30f361f14105821104ba097c06781d10396168c0b9864907f6182401380850a954f4603480bca79f435485353cd81364db49e5d2d327931f143d353c7a6da29520b4c16923114ac60d892b126d94f1636a8292a787430c19a53c18a324e2a9dfc35707e51d662fd8758a69310949a4520d8a9a48329dec06d027d4eee0ae82929f7b0b9c16e8fbca7730b9c16e828ea76f02e401153b584ca1a9a9d9c309215a43341328568a76314641ab937308c54ac695887a0a6270bfc288931326d94ebe3548294a7031c3c9c053ada722001c01e9107078d4eae1e783d1037d3ef68668fbd05d94ea658d84071651212e11d884aa74f1a0c05753a58bc21a429d1c26505d94e861a2834707814e7e1ae86d30b25344e550933b1a254e762a8854d0e354e6e9b28294a7330bb486681b90ad14e5e021836aa72b006408753938d4215a29c8c3c907820194883538f80be3f129c6c0c31e594e2e1ab83eea71302340df5387a4224c9405753858a6e1de29c1c6b51082205232ec65d0ad144be11a912ea7031c242b4535d8c164d729bfc1b920454df685380e10d5211a29bdc65b20454de637f921090970bdc416884b10ba0b4c3ca8334a6ef0ca41765375816e08429b9c4f507dd4ae630192b8a6e305940d6536f84a24d129b6c51125b94dae1ac8592a6d3206c28890d525b94d9e2b4935f03160aba9b2c2e703e54d8e14081f2a6c309849a9535f8df21c0c2b4535d813e07427b4c2611ed14d6e9998688a6b30c24123816b268f06d40f653338ca6195c2b451cf883a473a7b3c3851ecd466e1c4919a9eb716a47ad5319871e4cca26dc59d26310f5e26d83d6a0330e3c80c50058afa401280fc59b203d20de1cf88369f230e247c85293863a4a4a24fc521093d4c860289320a14714ac851526785f2499a93ec30924f9172e02a85ca810b04ac04252fb85fa4bea924c31b24914d061859346a55f0c049a05027806a409a915c05d24554a662849298a3c30e848f04579806615e28d3c2ff255d034624580d099b7011c66d4831868e469a141c05b1061035e14180d69f2b16347ca52c1860e4b028c5c3bd2315452e038914aa30b01248c24371864a450c1b8877ca5f7143c97d53578a0a0be425b853b21e64bc293cc3010a221e8c84f813124f2429a9aac50901d20c04098535382fe4652924c52924914d4637c87030c254d3e297832b0ef94d3628592dca677143c99d534b8a4a14ea0c1c1830ad21d4c13290ac8307060c32b90dea52b1484282853a8cb319640574db59b6a13ea270c26106124a52151c85f0eea1dc427082a30fa544e629d91390ee5127e24f90b69d570c9c75552118a6e48429a4c3cd0a0e13929a3c6c50ec949861849260a68b0c240ae9261a4c249f29a1c2f724bd4d062888132a67f297c04e8c84a67b18bc8a0533b813a04ca8fbc6fb23ed4ce61988537015e1df432a91f69f8b0cc47e243e987c60fa427d53378b0e4c228cdc59b005215c499b91a1096612ac8cd9232a66f00a441a883321ea458c91984a32615035e06b869e9f2b011c7ca4ffb877a3fea8e6c06122513d6e7ad91cd201d4cd62da865ea3c7161c8f1533380ba4062998d0f526514cbe0039116a65b0a740be51a380ba468a426c05d1099056601a857d02b14cae31380a8a34716a48d150118afa4042994c57122cd08663418218a64f1c4415b42198b6e08648f553258b66198a991c03901e94c861c59182a63f115c36d531d806e02a298dc5a30ce63dae1cd8f6aa63315b42e253178a220c043ae53158a221d72989c7ab10ba1d72988c3b1225547a62f691e8a61f1adc35352eb808a4baa986c55f0c711b6602386d8a61701441b953098bda45ea983c6c30ecd4c1614f88eca607155c31c53019442027458252ff962e03a451152fd83621d340e891f10f82217c3e4877705460832412c51b0616209297dc0a10265184e309861f0ad14be61a5834709254bde2c4858708c54bd629a870502161252979c7550be613ea978c50524cd4bbe082810900454bb6292874d024e14143cb52eb85164b5a974c34506920fba973c61d0c2215a2972c6bf0d9e15a2922c525248a44e429d50a3836202dc85152e38ab2153436d50a384660c7432790a2a5c3141496e52458636491296fc50525ba43cc29d41d38b9e0ddc1e041cf83a60b3c0e752dd85fa026c09952db8bde0f4a96cc4250946112a969c2f304624b4a96bc58f02dd0f5e27183d708914b56197822b8dfa14cc3be422784560b8c11352d383620742968c17f05654b3e32c92c8a59b1b8415752cba5962fa41608bbea5970b1c15c8c48a593))) (q (q (ReplayFast.packedGroup 6 0x359e17e828f052205540708d669a7331a4181812700ee1d2c1808d39013608cc0d8936d0f421e9c3e281cb02aa0a3c12c82610fa65034a414d3998d20c0c03b94331a7209841488d69281a2d3a6b4c30101c242ac3d0885f28660c74a434d39a8662d2c1618af089c731a418180772866113ca3f84e304c20a3c148815501c234e45a6947505fa35a269cc31f28fe0c0485587a10f4e217c3e293791a72026c0d881ca9a732d245a7831d0c8250843b88d39167d138e634844f060601dc85284e30c9306c404d82fd286651fc093874b26da1e843d387c5039621240aa8c73051e0c6432450a5a866113c8528b48a42712f485050a9a5062ca2852d433292135a60d88d67a8f204b26a8c0e127c1353ea0b8b289a731b84a0d4c69a866113c44b49f58a6a04fa496c32326b9236e5db8ad126d22eca44bcbb727ae2eca3b0c5e10e8d01de03b81428c0342a419a43718bc61a22059c31d016e4b1203bc3030c021d3c35f86cf01660c9405792110a6e43342d98077112e0dc497291410ca22a1c167c419156901de0598601015e484431e8303064a0cec117874f219a14dc36786bf0da21b14354943304de0b3c46b9493036252043e48761016e4c94108820f0bea0c640a39213125a31cc63a807718d11d8604d874f06060c9486686cf0d7e1b443b083711a96450468347618e9e007400789f528be42ec4e880a70a3a1d84074899b0c0e3bfa46bc30328190b3e36786bf060623741b88b9b2282101c5c740b38c021b14a198323016628a451a8abb156e08cc0d8831d059e113ca2e8ab504221f3443392b328421dc452a8aab0dc2214e130941a889f0c8c181935c859f512451a40b585862952059c60106461b4436283030d5250cc13788d7016602d411981b126ba0b3c9a692dd27e235a426b84278c820c748529292859f026c17e81b104661e843d387a50f921e6c3e28803019e07440e5802700f615dc0ad87b30fde113c42982cf1ace109c6b442cf8a160b3a429c3d9204d113e6c28d7d084f0c743208210859f03a4259844e816b2d3c5a58b35063a142c07484b326ba51fc5a4864111b651a416782110f961f3440088670896137c94940b3860650cc13780b1016a02dc0599485046606c42138d4b1aa2353469c8641063a519c28580e911b64d32213c09b05fa0c8c9f78d130f4e1e943e2879d100607440e585fb0aee43dc27384fd027e03f46a68d39028a03a42598125089601e41a1842710a5236e3d087a510be200c953877491af180419186cf0d7e1b44362874f06061aa4a19826f11ae236c5688bb5174a2ee428580e9269a12cc3d087a510be200ca31844b0a6a137c6a7813f01624d745d9823f00ee06bc1699213281e1dca9aec2550675353e08582c316d118066a786011aff2ad42088a948c03353c9ae84e3a7fa35fa042c51907dd01de04d82fd0a1603a49a684b30f4e1e943cd87c51006033c0e881cb0896009c03b860102b6138c21387ad010a0012a4bc26118ed52563d2879d02494d766a7935d2866524e5a4949188222ca2585c07b1615523e074929a9a9f0c0c6a7940d84aa51f29e3c0c310914d7635493ce90a7214c0ad4d4fa78e353c55d94332819469e26b877490b30bfc8d3885926b9522e29a810b027d353e9e3948b0d524f3c6c390a31a9d52362dc8716a91750cc5a68b4f063a50cc35490a710a2522642f9487a4de2ca2a42c0b71651520e18c831d18f152063e087a105fa026c68981d10bf64502689c2fd269a344a434c79310d1082e0b8820aa8ff08e41198b48a79f4f3c9b6547d864a0ceaa3dc5e30d2551e69e481caa78f1aa4a1993c6a7cb4f94578544f8f56513a9e3cbb7146a4f3c9e354778b0e16043445475969a026c55c547389ee13b423254718b761cfaa37c1b5048607b2a34c50b28d151b60279230a8d7142c17a946981d204c2a33c4b31a714fd63a79211015e14dc2d993f4a8cb093ca1452b386324acaa31cba5146a2ea4a30c0e925b1156e2ad85610cbd517e007802101e9517655a86411469516e04e812ea8b30c0499d5457860242aaa19c143064650ca219c4330dee1aec9da54558b761d12a29c26105594e3e030938ea75f0c049d7543d812a50f29efc3010a224f7a08ac1151d4951469e792aea89f21743af5407a80e3b02a26d32b03d5512e428885f249150ce0a1943306120ceaa24c0b71529511e2d68716a5370c0485587ab2535511621c84faa8874a1496c5441863a4a02140c28105d950fe0d78210a87b1e4c957543b9fca50e608b8ed6a86f0984a1ac6ff055d50ce1278142a8630184087542f855e1b843bb542d86420cea930c16b24c150ae127830928530c8c19d54278706171a8c7c1ad034a018c8c75425835a06947ccc0631f3106160838184a84718f43b854218a524a4aa0fc32d21594d663109358a16f128c85b54178c9e505aa0ec7052837042c15854198a1a0f743ae5417816e084aa01c26127b21f643a99402a82b0c9c0da830902ba05fc0f690df28271a040d253afa156429c07093aea8230bdc3ad47818e221e02a07c6e716d15036514940ba1462a52a04c6252681501e79680bf1ee94ace37392b2a80b14ac3b9540384c21f64193875526cd50060aa807503594d96184936505194ffe0ae825103dd4f0e17a8235062a142c9e18130a7d71f24057863d27d5) (ReplayFast.packedGroup 6 0x61605a937903f20bfc3a5832300ee0af41678a3514860a8c55d82330362095418e833b05b606140e6827f04f6047413b854b0f961e0c7168e051b36137601d92d684ff178c0e6831d036208cc03b8a4305fe1d2c13f86a90d661d1c55084c914ee01ec2a587cb1d821e0c9078dd684ff0c742f181b1046601dc52182ff0e96152c3e587c30f9e427c3c187cd04fe13740e4875e839b06c4119807714860bfc138854b0f961f0c0e685fb229e29dc2058a94857b0c8c15e42cf816a07e49b687a70f8a026c9bc82ff06460b3c12a85e306760b6c6b387cd17722ea4294936d0f42217c98993cf0bf61aa4610868a85ab0b5413881ca8f9b08cc0d8949103a10b3e05a81f926da1e9c3e287a10f92026c9bc8897046606c442482ce83f328a40fc807715be2d2c3bbd47928cd09ce0bf923d04e64b420fcc32303f22b4415ec24906760b6c16e935304e704d475541f9a6f22d3c03b8adf14520be428881270e960c8c18e82bd04aa178c19d82db28ce359c07387a10f4a1eac59f885f0f3a1f44401885d0a521ddc3e6827303f11dde29492d90ebe2cd42fd868b0c7a1ddc37082b10e8a03f424e84c9161604920fcc85f063a1f4c0fc87770dc20ac439f874501fa1aa424e8125280209fa3e6c07715be28a4a3387a10f92240c16a87cc920701dc56f8a2928ce1e943e887a10f92217c07385e3063a240c354873f0dc21ddc31e869092070c7403b8adf14520be413f8155034a05c46a742bd969e0c7403b8c6115bd02d605a8c1484bb0aec57840b593f201dc48180b513f20aec17f8b6914aa4edc11981b101361e9c3e2884903a2072c63985fb02aa178c12a94250d1502d64fb89f9016a0af412e4c7585fe1d2c09387a926d927e64fc8c15982a2bc2630d4670f42217c8544c1580ee0aec56f49f980ee27e46308bc700ee305432c942c982b092403b8a4326da1e943ce87a110be3094a43831b0bc6300c29586910c7a1ddc37086f105421d1460a849d097a130c6078be501d201ec0924c6198c2196463a4c7989921d1a630cc6105762952630c9f918c231d615d93e498c3178c9b687a110be0aec63c8c610a564c4c9e785fb0d5203ec610c73f0c7a1b843b749f980ee27e45218c21178e4db4a4387a110be497432c8c2493f30aec4fbc2c918e9097663a89f713f2353412e8bb4842b085491e54918bf61a4a109c5290eed083e10982d3041d521e03b8a4315be4da460f54858bf60fcaa40c78b09ea454aa3cc7ab10ba4312a38c35f0b25519e2889266a8bb0be428580ed0261434e18085110f46427c869544f807203ca95cd45921aa4ae292ed25d1805434e95790d30eb950b660f84111805241e126942c9207308c481890714862f1c5ae8adf04ba300aa24c5810dad50ce42d879324cd50863638568a83b1444180944f255d506e00d800d015142a68548b48a82f28a4a348b348cbb0c5c941465b8cb61972a07c57302b5502e00380f4a7f70a44022828e9a0f341c9fd8d26a793007400780a6a58b0c2c368851b0ed50fde28c83f709ea11aa813c383204d01de0a192c5049201da959c55f0aae1c6a6becab71afa4acc9b693c910914ff625d842d0f170d5c8854107820e1e2a0b6c16d05254fc62e69470a7d705440a78224a7c3162c31953d78c7a1dba9e3c42d097614641ab8462a757041c0818022a58b4b140a153a986424e8e181833aa6ef042c59f52c5860650b403b40b5816a2ada95fc75327454ad601f804105254ace5a5809b156d4a9e18592a8a24f14648935193a32628a404e8b1aa38702348e1529b8a3a450430b93f4a327026c8c950db8d36436c36a480d901a11e28d3d09521570bcc19a50a58bce02026bfc14d02a60a3a6b4c6a901c24b626b3c3292839354629486f12492128c2128101252d352e5a68233176d34e619592b496531aa43a341398272451a55ac329055d0616194818490cf09849bb47cd81662ca2167cd810166352a0d6c52b257d05d60d281ad00c6443203bc1430f9a05d403b830b0ece147454382cf04aa05d418594288f9b50cc3e6886702ea0c2c03b88250eca1d9c2fd851d156a2d24689c41916352e6e2fd86070ed614745c748678f9a2ecc0ba830b00ee1d9c28e8419171d1f360ba830b00ee20943b293ef0bf61f344338ab585fa026c11981b11a262aae9e481d090cf05d418593ef28664ea23e6c17506164fbc5c78407173505d60a181751a7235fa151ca2915722ad430282ff036208cc55d831d0c820c8c15182110f961f3484f8867234e1d72151c6410e960bfc0d882330162354442f82a328422954a458aaa9aa31f049e342a3863a1f241514d39860650340ba94330c9228a2634c10b28a5192651a940b1575152e0598a9489c70c5c19a4175828601dca19830318d2138c69c947f02ea2d34a3a8d830362359c13082c318ed05d6a198c6909c634e4a3f830300ee05d404d81b10c9209846b341758a220c042718d3918d20c0c03b943316922d2c0ba8261063e0a3c148804501c235a4855929b169e1eac59a875110ba35420bad43309c62d2c69c82c327c905ce0ba81730a95354629b92b90eba0bb458d85fb2756146422f83f70112029a69ccc690606049c03b94331a722d34a3a82fd046606c46b382591aa2525c5a681b104660c643e9874d27d6361a6a8c2fd0f421f040968d510395)) (q (ReplayFast.packedGroup 6 0x9ac49647b780ba1eda7fac0671fe946de2e991b696c30c6c5b052618b024982943c525250e14ea9cac4892729508618b831506262dbaa0bcec507363b52a06c2ff0eb5500600c80f4a7ef0bf4099530785fa4c1a9fac5b90e3d4f963d19354a76f16341b5482da1aa20b284ed279255e0b9c84e5399818e501a9cbc0cd01963a129cac06f06fd4e4e0088007014d4dde2de85689e530fb479445938d9205ac2c9533d89ea13ac233476b86161daa943d28710394c56292929ca61b0b8416c828e81b3036407a52fd829a4bf20b4c30903da05a40f84359878a0d141ac8568a60f0c045814f5588623d52981c2f502654bf60a881eca5730bdc271529b8b1618e28dec587237a18e292ec5810b0a0a3a91ec58306d147c637386f11975470e18b8600a37743c43ad51938a0a140427f8a82a2df1b9c52951398a4a44e2132c26304c945062a8930c84cb0ba41329444a1df05340a781a89ee705347b94f5584c63d52876c54d26054386369828ea153140c28285011519429625b84a7096a33b2816c30927314006281850509fe2a9a7b9c14f03453cae2c483629e5316249cb4ee786561c244fc4ec18ea209847734e2d8b1a1b52702c59d1ed5375e29c81429b37027450f4d8784662dda6c2c5590a9a1b52300c2f70c0250426c1cf29039240026c0c4b7095e32d26b0c4a7096e12bc6b04d7d80224e526a7c6b92841353697d90c3215530861988c20841b146c1064c7398e604fa550c3010f46427c9579315012a2a826a5c6431ee534a62bf90e09a2743b48084d078b1e1b5a63bc17f247a3aaa63ac58b02dd31ce60a82ec98c30cc49bc822b021d09b655d826c982b0aa460a4c25806e46220fcc00903f1308e85d939309f530863a890cd2535305606d826d8d4609b2601c5870db91f4607387d097eb14d48dd4bc78be24e225dcc3070f8d2ede104902c976b099c9a94bb385ee1d725d4c6e10e792e9637b87010c252e6e245871e971f12f436e4b818b7245ba5b4c03b22c12d7607592d88f9715343e54b4f8a9a162c0ba4b4d8ab247125a5d2d703512cfe0cc8744966b0c3499e4b0b861a0bb2578c16103dd1b6e2c686da95bf05840d24ad1811e0f4a55cc3310ea2433455c90f69577006400980bc957318649fa4ab78a3213ec1f2846a954317ec0f7425b8632096a54ac305049e51f252ac301257128d601f80f293f309a415749f7848605fc19390de925b10dc35341f58e8a07d43a34903a14a068a46ec2412131236e2ae85630cbd22fe00c800b0151225e00c80a8909308d4422c2f527ed1f460758aa08f9f517486a92988f9b05340a781a48f97153c33440b5816a050a3e3c51b260d1f060af80a503dd02d605a824f0f370c8c42247818c461d8a3afd1f705ab147416a46498bca1a4a26ec1a509ba06aa05ac0b50285061634d8716816b02d40c283070c530c84877454b860e1d9a16ac629059f1b043b1425d86561e02109c5af0ad10836361876283f3001c05e4185830a050a0e7c3292915061605a8185039e0c1ca0641cf816a061419183070e9e433494d8d06830b02d41838323039e4d745a78ad100ee2b7c12e8307063a06148c9851d0ece522403b8adf14520be43d094170d8608320c2c07715be28a419180e716921904a3f82f9024e04b43d0818503f208361648b4a83f31d3c1918307035e0bb4134807715be28a407382f9025a1e944018b491a260c8c18388bf0e9e433428e91410ece185c31486a90d8615a49af8b35030e142c96c9377056506163e4885f063a1d343e98211041a0964058817129160abc0c28b3e839f02d4183892d0c9202d40e7821303f20c1ca144213a9062da418d8bb883f307e410942bd8f5204b2109c22f060e01dc60f8c2516ba2f1c32082bd0362026c17e812703a24bf43e384d70f264b720fcc1f905762da20fcc1b1045e026c183821303f1073e05a830706460cec04d8077039e0b3c612831d16b90b3e11782d305fa0c1c0fc831d1766039c09687a70f8a07442fd860722822e3a0fcc2fd03f236020e7c22f01360bf40938307064601dc0e78c1f184a2d74320874d03620af40e891f10f821f1c12c885f0f921e4c10692dd02e2135ca1742bd8bf6181c8a08bf4839f0c1c04d82fd039e2ee46c081b103f3039c09687a70f8a34a20e7c323060e026c17e81270e9e43343a682131766039c09687a70f4a07e43cd87c5100606bc1768269057a02c4a4581cf059e0b245da41cf8ece2e6c27e851b039e09e4a3142cf8d521b0c5d2850b28c50af646e80cf0832107403a8b8f170245042fd86170c52073c2b481550baa061c0d442138e9a026c17e81270362084a151ceab05ce4d4a05ac0b5028509fe10d8256843b08748e140b5816a09fc6c180770592308a13fc27f18ee01dc15d8c2284ff2ae4a3a93791b0e1d3403b8c2305f2049c5a682bd176e352c0d8831d0427039c09681f98f421e9c3e987c505a906163708212816b02d40c281f900ee290c1648ab683f307e403b82bd04fe09541518bb505922d72151d36d0f4e1f1404d82ff00ee1f342f285db05462f942058c02854706c49b687a70f8a0bfc04d8233039601dc15192110e121b5c13c82771e5642cc7cf42a3836208cc9b687a70f8a026c17f82c905aa361418e8c7484ff4db43d5885d11b608cc0d88d7d218a521a0e6c24904e5) (q (ReplayFast.packedGroup 6 0x384a710c061239a0ddc0404e0d85d20b940c88dcd055e0d1c01d87550ea613b427b814d0cf615a4707858f02ca386c2bc8dd5239a03542448f629b9b0d1c3aa84f909e613b40a685b9109e2e0433d8e130b16163c7078e17069e386a24cc19103363fc400185a3106a43d4333875509f213cc276814d0002383471083470b72213c5c0867b0b1e37347098e0f0932386a6e6d253026a371c6e184991b9938860c8819b1fe2000c3338e25026a3882712c1911c22015c6dfc1351b7d38360c8819b1fe2000c3338e0d026a388470880571b7d3886929805d1b89383609a8e210322066c7f880030cce3834929829f1b9d3886172819103363fc400186670eaa0bac3a8813504463884712925303fa37046e54e258eaa1d446df81ff1b823862710c1791c1b031c6df4dc18b6a19a2001c66705ca0ba4706859d1c0637bc8d1883521ea47ec1578e31053e461c8ee817900aa388c6e080031bb30ed480640039c621cac3a88e25000638841d89311189a38ac3278c3e8007000401d8353000612646ec843b1c5e0a2c8c851fb8cce468c41a90f51c0637bc8b1875509f213cc276814d23f638948fe8e23068e16e45c0867b0b16163c7108e29069e38ba8fece031bde1d4491591dd230207dc14c846f238e38ac42681351b8147ee3338751109e122c711922b23ba07dc14c91c71c5621347fa8dc0a347380c6f7859d0ea205348d18f4f1c6238bc8fd8e25109e1cdc2458e2329421c627f8c19b0322067c3a7814d0fce20cc7f88e271c1a16747a78e2f0b1e468c71891fb1c4a46d439b8e2121fe15c421d923308b600cc6ec51fb8b3a3d3c717875523f61ccc71085c9107e16cc8ecc6731c55468e2ce8f4f1c5e1cac2e485c70ae2388433d91b51c4a48143398e230b6a38aa7fbc13504453fc60cf81911066168c738477b8b6619a233dc7550ea605341a285910ad10d3e2ba843f07b20d3a33ac1f70cd1168e3aa84f90ea613cc276814d0b460d1c33a8591170215a42ca8f4f1fe21ccc3958e63236a39fa33ac3470eaa13e43a984f309da053433a8b810ad216542da867b1c7e390c395877a8cf715c491285c70e5639ea33ac58b0b1e19842ce8e171c3619ec8ec466190c23d3c73a45a38eaa1d442d18675223a19840fb91a31c1e3fdc92885b323f9468e72c922b0f7a1fdc8c0846f1c9201743a8857124a23fec42a866b0e423d9474146618cc244762cd859d1c2119863aa8751223a16cc330866b24a2392288ece830ea21cac2e4866b0cc93fde7088e0f1c3a1cac7fd46758eaa1d4c0a683450b2215a42ca85b30cea38743958ff08ceb19d43998ff08ceb19d402e8f4f223a3fdc731511da36a39fc7fbc67f216919d67258f4f236a394a2d1c6751c2239442d1877b244a3d3c3998e351ca646d472546759cfa166c3bd8675244a17142b78e491fee386c39991b51c2541de0fe91a2a067458c33392531c3247d4708501d9c9a38ec1c58da29e3f071478f50138b1a42827fdc571071246826bfc5ab0b6e069a5a4c59d0b8d0dd602d847706e920be18b850328cd1ec6313868e88ab0c2c28b92a887cb0c943be413d8e721cd409e83e4881304d47bf43e587065264a49819f0342066490e83e50812417c83d901d20923f9401a829d00b240943d68667235a05dc83c81fb22563dfa204c399290d0f968198399207504f639c813d08120f9481d4409871a1024a4f8199207110267fd83a7223a3af21f2c199223a527a09ec739245e527c8c585dd070600f41b485190342067c6bf8735027a41ec834901d209209e42bd84090f5a199c8ee882f05323f941f28467242610c4a1843e587ca4732204c157202607147a087e920ed0f9639c819f0342178c2ee85ad0dee14d422a918b068a117c1f483e5079e41dc7a081ef0ad25214a4488c0827b1ce4917949f231617740d0819f1afe178c39a8721071a522c1c69071027a04847d7413d8706405c13c857b0f62527c01e8369087604f420447b182ae404c0e28f3b0fd241ba09ec7ad0f62199c42086b50a92403c2e58fdd027a3df2204c383293e00f41b48455202e146422f854107d20f9483781ef0cfa07145958409169148be39c8383243a48bc7fd811b287148be7f283a71ff63ac26bfc3450706177439a85ad0e720b7c3a987551cd23a042b483a7071a05340a78d7f1b5a39647058e1f245e487413c87051c020a7447654a185324772a4fd49f074e0e44834549f9dae0e34769549da93a3b5c0908ea4a93b048c08e8fb4a927524c82c839920d1526e13b82791f755266a4c8ecb07323b5aa4cc3a7073a417aa4bc11b1d61524e1c6838520bd522e7fd9044a91307240cf901ca30316a48c0548782363f62a42c67d2091310e62187050dfe33c2621cc430dfa3132961c3170a524b0c95c54838f46515aa3fc51308c551f627a84eb08c551e62778540a8171464231539b8026502a850c5130972428297bc30902ba4e6a911c81f0f46427c9579317012a5212318d2f70c621d549115475847a42aaa33d34b2272207c84f87272821518e17b823d0c0a4a34855545b8c4608323afc20d2422185c3af5445860e4fbaa17c3331bad50b62d78378894b1484252853aa54b4a6435992a4a84b0c7489c450f8a1e516aa0ac2472829466e028919aa60f0bd4983537b837a4dea937c31d24dd4bc617c92f0925b) (ReplayFast.packedGroup 6 0x24ac38f8487074124ae6ff8e7f0e624cb21d0c59d009e1d4c279875109ee125438b8721265a171c6f88dfd1bea0e8441a4843822e37da1d0d0f523c106b63a98751035a39bc71d871f0742121c72d41ad8ea61d441d583a31c8638dc0c8c4870e3d013602d819d05d20b941568003035a19ec026901d0322210c1cb83a31c69210e00182071b3d013602687530ea2210c4958da31b3236ac6ce829d0e2e15c4390817c9257045c421c7530ea237dc6ff8df31be2447438f871708de1c841b991c11ff506b600181ad1b32126608b8dec835b000c0d685b31b560dd608b8dfe835b000c026805b033a0ba417282ad0b7e06b414e8e0086a7048c08e8df508b2374a0d6c595033a000c27984f724621ef43fb81ad08de124c1a98df3022e367a1a9c00306e60e0c10383971bee4074089848508b23782103c3830006368c6cb8389022636746ca8459090906b62ca92310cce20cc2a6819d00061d543a787510e321c8472c8e01035a090c1258633022e368c6d38da5040715b433685c2835b1d4438c87210b2a48c43338833033a08bc0018e01035a19ac1018117071e368a101c0030b92045c6d141ad8ea206b41c1926b04062dac5b7863f1cf9080e3a8820718fa190c10142078c9e080a0d6c375035a080e08b8da6835b1d441048203040e06b41a98c4c835b19040d68c6286eb2d8c1a9ce71072e36b202dc2e905ca0ab400184f309ee05340d5858500b60d4c2ca85d30ba217542d585af09363a0c02682eb05ca089417482ad0d560dd41cf8499247237b224cc751053e20f46268c47093219046fd46ab85d60b9411287511c463844728829f03fa12621bac2eb05ca08943a883751bda38641508477093231c43208c6a86eb1d448c3829f0f7a1fdc1ba8dfb093207f46f7449996da2d9c3728b6e86eb0a7c3a8847706ea31b46388c6b02261cb431f8de523b6397a1cfce59072b39241c58dac86a7053417482e5055a000c0d5858500b61d543a984f309ee19ec2b4834709360e541cf873b0bce0d4c24c86ab1cb2210c1c58df11c8211dc42348439b2e0a7c23b892a8d5736ac72a838b1c8512666cc8e110716383a1cfc2e905ca0ab470f84f309ee0d1c24d87511d060a7c4a0892b0dca24da1cac34705d20b94156819106a6179c27984f7068e126c1ca8ded1c22384c70e8471054224aa1cac347032213cc27b849b072a37fc6fa92051be50e563a8829d128224ac49b86e51b560464731435389e613dc1a3849b05d20b941568751124625ec4c686f11c3a0a746ff419183223684725838b1c6d06460c88d9d072a38d20c8c3870742367a02dc7550ea613cc3a885ad0e3e1c5c2b4873925f1000e001838306a6016c0c8923f073e0e3c1d28e4a873f0e0c4278499090a11641c78cdb1be50d3e22d86d48323016c1a98003070606440cf834f073e126427984f7093612148da843b08b21aac6ff81131bd11aae16f82e905220b94156911d0d5637b47088dd51c360a8423b827b17891aae395829f0d5637f46e98df30ade09ec34a884323b91aae3958e030f76205c355847719b7044c6ee46ab853e1d3c0898c6f178a1bcc3558de6873f13cc27b849b05d20b941568383073e0e3c72584851c2237cc72a8733053a11d40898c6d1bba11843a14b698b22336a33ac2bf197d16963958e828b4712247534499871e0e6c71a439f873e0e241c98e36873f392c1cf8e3486a7067c738434f800601941c18ffe81571d543a88dc080b7000c1c18b688007067c001805b0156393202dc003033e3fc433381911c2a066c713805b1bee458c3a8805d0b5248ac8ee9181235a172c0fb829906a611bc8e38e6c8157000c0cf8ff10cce064470a819b1c4e016c6fb87530ea202ac6e481fb00aa172c0bb91870b2a0a646df8e6e8157067c0c8819b0006389c7f886671c2a016c09a8df680b71d543a88059201e0a748d6859502ee19d473640039fe2458c333819b03220b9417480030b4620d487a80ab055a016c2ce92530932403c3a984f30ea213dc6de8df500be16946ff834f1be6124c02e871f235a16cc6fd434f8eaa13e427984ed029a0d1c2dc8b810cf6162c2c78df11bf20d3c6fe45a59bea13cc27b86e1053e481424a81791be607f47038dfa8933494c2ce8e031b7a12646ff829f23ba05e46f981fd076a44ac6fd44998ea2213c6f9805d245646048d681f708de471c6fd405b83220ba417280ab055a3fc48b187530ea237b424c911d1c22016c141837323063874237871f0b660ff470c4499815606446f6803b093201941da80808933046c70940ab8322066c7f880030b4620d487a80ab0b2a1674706911c815706440cd8ff10006199c3a98751093202ac929923105320d4c2d285b91b7f123c38f45a5a2c6199c8d692310532494c27c875309e613b43a884f70b4a1c7c2d98135224116962378373026a37121a9cff10cce461c09a8dce815712640c8819b1fe2000c8b182e505d20d4c708837308de16946d882af015536c63aa82eb05ca1d442d98ff70cd116968198dbe815706448e68dd51c22066c7f880030b4620d487a9163007638742d28e131afa2da41dd8e0f006600bc7b093291b62385c1ea81e701550d4e0c8819b1fe2000c2d1883521ea00ec17282e91b9a0abc70e872b1c1a38846ea83531c1e0ec475384890242384a1a9c3531bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c3a8948c835b15c41d191ec82f7079c31c404f819a389a026c7530ea21c5438b846f053205ea022c0451ce2081c00182df05ca0ba40ce804d0ba616b42ea85ab055e013c19d805ba2da312415f8c90809f0ba417282af029a161402784f309ee0e7c24283911c223954355846f0922211c141404d829a1614027819d040e01343aa87530cf615a472c82e505d239241c581ad055e016c0ee85e712460a7c70f41dd85d20b9415787511c3e0a7c4a089370dca05ea02dc2eb05ca1d447188e1d03ba080c2f2805b044a39ec0fe907711d618fc4704203930e0b0c49141dd9c3a38c417582e50bc6179c02d82251cf607f446741ad9c920e2c27684f7035a1cd439c85e708c625d4734843f1d0106b6724838b0ea61d4438a871708de122c14c83a102f7490c8c040bf89161c52027c7550ea60d1c1094045840e02fc00185c1035601340d6804500a20e5c02780290ae23fec7c8883521ea101c8b3404f872e01442cd8e0f009e390c0bd81dd0b9105ee1cb80510b361d44419866722c605ec918837303ee0a6423791c71c7e213409a8dc2809f47bc8bc8350808b06b405f80030b8206ac026814d008a383c027820323de199c41983a906a3167485a81dda39219ac0ee8e3c840738d43a987511c860d4424785b9243a15ac38f8383053205f2022c1ad009a15c41d1820306a6011487a88350b8e2d2488e83811c39011602681ad04060d4c1d1804507da0dd470d85791ba90dd61d185710ea61d44027817d053204741d58ddd09164fd2022c571074647b421d804d008a45521a9c3a30ae20b9417486e10b320abc2e38835106643d433391ef1c22386c03791e10af2384c6ea84892251080e1d185710ea61d3c2c782030b32171c41a883321ea199c8f691ef08761b7414583528407163c1d185710eaa13e43a984f309da1d3c0a68203068e15a45c085950b8e20d487a91ed07da10ec14586dc84070e8c2b887530e9e384472a8b49106a43d48f6812308760dd472541ad817e01343a9874f0ea20534390872b0e623a042c786d51a0e10ec1459473040606b41a883a323da1f9c33383ed09161c6438a82990b2a16e4a368e1087db04746f443518eaa13e427984ed1c8638d41a38b80840715c472441ad809a02fc39087311d021d4c3a78d070516163c36a8353072e0144a39872b0e66166c39080fd0e921d442d28e491bd6364c24583510e3102fe10381ad08c202fc39987311cc102fe1018207035a118402683ab01aa0e841f680bf0ade048c73040bf872e048c3db80bf00ce371a230c3ab08c212621f6c0030b8206ac1018207035a0eac1d0804d01aa0e5c02484f909e613b427b83ed02461edc6da801103b6029a1f6c67b0e9e15b42b78db71cea076c1f690ec893316443a9874f0dba0a2c1d5c123023a377a0d6c1ad1c3d0d4e08e8dd4835b081c101867b0b2201343a9874f035a16cc245835308ae0dd639b86d486a719ec2ca837506a60e5c42683ab1e9e20cc7fa811d1b750eae08e8de686eb19ec2ca85910092035422c836b072e0dd44198f4f1cf219cc06484db1b6e0fb473a43758cce458c8ee916524820a641fe810f00ce372a0d6c203040e0db433d80030b8206ac2df8e83072e01443a88855216a15b42b7866b03ba199473a824325d606b2103c0031b59080e33d85950b220d1400185c103561d5427c84f305ca13b43a882e9029a081c6cc8d9f028e2e042da82af1b56369c395829f06ea0eac6d084990a8a077463e8da5040620cc33381790c9e318a2a2c00304a24bac0908d94893336ac2e087511b521d0c2b7869518f624d464085c3049620d45b6864710550eae00182df05d22da41d68d95090a115c6d4829104f646141288bc8840f396400185c10356081c2c883450eaa13e427984ed029a2e0470f85451d050e860918e128507115c72942078cf60d3433581dd05063844727804f0ada19b472885b31caa21541c183ab090a081c22c811d1bb90a0e33d8591068a1d5427c84f309da05345c085b5050639ec3369088850719ec2da834d050639cc70c856d009e21541d5820716d20d4e08e8de4850719b40918e5d16d206b608e8de280b71d442ad404d80b6067402681ad1086016c02681ad050612641a981dd0e5616640d691ef0cce20cc10183a086a71cac0d6866b107a17241c183a31c92121408b8352907b20cc33391ef09310a0e026805b035a387c1418545809e0ea485a43a1822e37e2141c72b0b3219ac0ee85451c2e37b470c856d107a171c419916305060e8241ec39707430e8470845458cd607743958599009e461c3338833022e37ec6fc91c9072e0e846f941dd8eaa1d3c0ee43a18eaa1d4499a42079c9638dc72f85b50cf506b60ce80031b4636646cb872b035a0e841ba8da70b6a367c41e8207072636821d0d1b10cce20cc3dd881700b20a7c395859d000642d42e183830a8a15c42b786f31b3a36a423a848508ae36821bac7550e9e19ac3368da503bb07749f041ada362199c419859d00061d543a98751029a19ec6ce85711ff6170c6cf866b068e15a42c58da50cda197c6d3404d80b6067417482e5055a000c3a98751009a06b46d18d991b2e36ac2ce8e030b72199c33d871f0e2e20cc6ce84870e4245646d041ad893206b42dc8374835b013c1a387550ea61d440a6867b0ad215ac2c781ad1086) (ReplayFast.packedGroup 6 0x152424e83010a22523c4f6856d884a51a4074855b8f4a200c2244549897e12ec4fd948f13a1151e010849d0a2215241ea84050af2207c2a384c3097615b4a4789b08a93008424e85110b22207c2ad85470986152226dc3ed0042151426d8489087e14442ad881f0b23427c98b83450f464abc04a85fb07e6159620789908ab7127429d85470a4612ec4d84489804213142448996887f27444cd8519087d136e2a283ed0042127428887cf09b6207c23085490986151c1a5454988c2008424e8511291e27ec29d85231389151e2c8853a88c300842658489291e268a042c00f003a12240548345132e02742a28f3480430d141a383c10bca02141a2834707820f0c3ab85530042003c2b28549033e118403b834b0dae03cc3e7846913a111863ab85530042003c2b2846101ea1b5414984890a8e265c3e788f88a930d141a385e70781151e52a8407137d0d2e03b8908810b0d140428547103e1e8c84f855b0af24abc98b80950bf60fcc9aa8996810b0d141a383c10bca147c1a583470b22124429283450782105c20f899f0a920214501948f13a916462918521136d15e618087a3213e506495745498bc21bf450645478a2214ec1a283470782151c2a480850af2178425b856c8af315e44c88415137d15e6202840d133d15b64d184051389156e3d1909f26fa515a2a4c345068e0f0425b89db0bc2275420689b08a8f1444257853a8883103c4b743ed87da25f422085110a8e207c4b78523080a14ec4b58085095e25d22a3c301068a1e8c84f92af262e0254a0c85fb07e625aa2a2c3db07b24f7a2a1d0d5262d136e3d1909f28ae11148534461868a0d2c2898461093211921f6c3ed091225aa24cc6a901c20fea244c515087d0fb62208301001e0d1400e83d5013a4cec05487ab10ba429c354846112ea3cd41f68f4088c30d141a5947e88830c04007801d093a11044b580a9013a4cec3d5885d262e0d141ec8f348883110421f851512fa148c4b744418a220d1421f851512fa488c29d443f86920d1497483f10bf6100e04a93de87db10fc22083fa810b0d241a2834b0a32118c04283f10d5217ec04a941c879b16cc34191ea87570a7c0fe8178874715cc2e243a185fe1814281875c873f11949448466871700d491943758a2e152a1b9c5b9107d0d4e380849086a31ccc738428b898a1502141c6cb0e8d09ce2078d0a840f21a49374203896e20ba055c1f70155079e0918e68832316dc334417b87fe37420b3c05707fe4952095cf6121ce166c33c9250825317849d040d1825204ac002404f826a3742024c05d10a901163a987510b720642001c04500920e0c887804901a201140c980031b3e0ea47264049829a0114024858f04e603440c78e23019a081a024c207008a063c0c98003029a079c02481670b7a09cc33d856b0406013c33c85c5106a43d40bd81171be1080e03885bd23a616f4038923682cf01242fd81e7040e0344022818f032639347118661106a43d408b8df3024604747258ddd02ce38d40bdc0291ec1059e27c84ed08b2472c8eb83f48093081c0688045029a059c024859104e6045c6f98123023a392c6ee845922a9059e10181e7040e01140c7817b0b16059c0b28e3d1c5239d4330883521ea06b42bc81170876378c8c88df882f7080c0f3820701a201140c787550e9e05341398e231ca638d433f8f4f00523dac41a8db321ea457c1ea817b1c9d09ce3aa8753068e4dda101c0d1008a064c3aa8753029a393473583470b7a09ca0f3c20701a201140c7819300061d543a9814d0b2a19ec0f382031c9a39ac1a382738b1615a2101c0450326063c06882070b2a19ec001814d03ce0a0c13987550ea61664101858b0ad20d1c72c4203a11239d439885c9106a43d48f081171cba080c6fc428381a201140c7875509f213cc276814d050619fc2cc8e231c6238a41a3858b17010a0e0688045031e064c3a98e271c9a39ac33b83470b164c2473641e783ce19f433c8e2683cf13e427685fb07de16543aa875304e60f640f393710ad20d1c1e2896a84e738ec71a85991c86045c6f8848f0425079e27c84ed0bf60fbc2ca85430a8e00a41ec91670fd61fb487a883b108220d430682830b32172439082731ca639fc0f38733090e3982139c6ad0d5e09ca141ce4d00e2048c08b8e5b23a637da139c5490a8613b43a884f70d6a2ff45f88bdd0e421b8c23184bb03ce1cc473742038916084a068c0031b5a034402281931ce10346022818f0eaa1d4c1cb80d1068a164433d917b0b76080c2d285c90cfe4762101c04501a21d543a98591068a45ec1cb859b00a220cc8b1918307fa0ffc08b8dcb026a37ea068c203072e166c02880450e9209cc014919b01a23644730811d022e37f41a887210e5639fc24581e681a30114141828b233600a41cb859b00a21d2408e81171bbe363c6e980d11bd21cac1a8cffb1f2220d441990f522c606b4994930b0a0e109422583cd0a4e4022141c58f0ea61d3c68386dd0e4210ec7fd90e7035909ce1018e410246047408b8e371bb637c422d87b484271d4c3a885bb05561c7a101c3970b360144022818f04063d3c41991632616460c23787550ea2047408b8ddb1be21f6c03680d5021e04d413981871b8619a42018e3e84070e5c02880291ece080a0f3c7530ea2079a101c59b1e9d079e2dd871483bb)) (q (ReplayFast.packedGroup 6 0x124719874f027a05e48da8e49006a0e240ad87b30f5e1fbc41a838b22ce1714430843b07aa19ac8f18e7682f339c402780ab109e396400182df05d23a041478731071e2fa209ec00f1ce2013c055884f1cb2000c70580491c660b7c17487210e6e40141478e490cfe0e3c01e8be711e61a4c9a891b8815739c402780031c16012416f82e506760ba474185a501561cfc8da8e49027a05e41588213200a39642de93948427000c705826f04ee37ac01c845b232105e68da8e490006382c71982eb0ea60b7c3a782131bd600e422d817904de1b7407c858701aa39dc0f68e01038a0a841628ae482f3000c0bc8e0a8427000c705827702f340140b8d10f1cb104f60018049034902ae0018049034a003c73885a505be0b94024833b1c661d4c8878e59015619fc1c78b8319ee324411886930d222c3c31093088157003c73880031c660b7c172833b0ea60ba433f838f19ee3244349869102fe4b2c99b828e809f013c70f910f001e053c73480031c16012471982df05ca0cec3aa82eb0ea613cc3a884f71cb202ac09e8171092216ec87182ab0ad2066439087470b0e16347388e7703da39240e2900515ce0ae457a41719cd23964055813d04263a0c3968471167e33b209ece6902363802055c00f029e1d543a98393070e39c472485b10b0615a2027ce690092013c70080ab1cb20e347ad40ab801e380414e82e505d205c415687550ea602ac0ee85b902f204f42ee891f0ad105e60b88003034902ae0b8800309e613dc24a91490349013e0b88e690006012471982df05ca0cec17480ab0f76205c027921d1d060abc39685a7053e069400787550ea645242d7846f0de61a5474085810ad224cc48d85e3048224ba027c0491c6639a405587bd0fee39641d581791cfa0e348fa804e87db000c3a9875116c6463c09e9446875705c473484f305ca0ba427b82af092247340908dea82f305c46d840ab815639642d485cb009d02ae90e8e830b4e0a7c1d58179015639f20bec54d0e2901260018e0b05ca0ba41f681a11ce215cc0be8e830b4a16642e388330cce065470f82af00920a7c8d88e59189238046ec874482fb05f40ca8e1e82fb000c70585730b3a013473487330b8e20d441987af0cce456c7018deb1c020354030921d0f6e3962026c0031c1615cc3a98751109e396402e93191cfa16cc026872102fa4cb414c8b9b1c010fb60ca81a11c3e000c70582df05ca0ba4738838f074a0e6c72c8e691c92213c8da8e830e7e16941578e81051e0a7c13c8bca87b710b425c8462869303a40974345801e07c40f68087222904a617382dd0519008601083dd07b23cc2010cf3d07b6417200ec23b2155005e372929c801f04a405a83ed001e0d241a2801d105e1044203801721fa0084053862711351d0e2f08742909b0c5c2928503109904a629c8129028523e6327928691d71c1496848e18a5e1de2463c32b0efd19b629b9142825304a40a0866c914b0c7c810486f8a4a4a4a3f5cf75176e413233dc321048a437a094c1290acb094c3cd455384aa1e1a220c25525590d1e2f08744825311042b28141016a0d241a293c907e20fcc8a9855309fa14742fd87eb118e19ec094853b103e1e8c84f886f068e22922a9c349068a0fc42a983f2918f1494463486f8eba4c5c17f886e888311040a0841b016911060a08441016915960a085650169234e3c7875c911f0bac44748838a12109407592a4802f220c00b89a887af109407483d70fad233e1828906869f0d3c14648c78a46273245ac3030f0d21560e28f228edf14943b7456180f63b2c2b08ed2907b1dd484a92b8825312742568129107915861c48ed88aa715842a988550c69226e44d8017140d228618a8334911f000c0f6450f81d2143a444c2fd038e04ca434c00305d60b7c12281ec8cdb19b405a4579848a15e242ac51d0c65213617b87e08cdb107c33648478e724842421c6a90fb51faea1787ea907b228400b8a12905f222400b89c8905b0cc411547f18bca02023f6d0f325e11fae3f587ed0fe11fae3f5882b864a0c14129833a8fe3103c44447ed8aca1fb43f5800f06920d1400e8255014e0fc42738519259e517c20789b111a6026c07482331ded1fb620788b48fd7103c4a74565882e15923edc30d0c4a1d923dad45d250a112a3c9c6e120411e0e31293468e930c0c94847358a3a4a9a37ec6c50dc70c2c14846aba18604c233ec5e30e7d19ee4f08017111d19de18b91388cdb103c4df4661865650da1f6c5170e9e0fb22f3c5171eb1175617a90988b87145c2dfc52f0a81165612290e88b2314b42494579864245da2b6c5170a5a15020acc1c502b1152623b8f0e8a8f10ec1aa41c383863cf226dc53309f50d1e0748349068a51a409782fd012a440446340218a2a4ba200bc021068e005c1ce838509b63b4a00bc347068a41640108383068a0e4400b8eca8a87150ca2b44db8706005a244c82d25f5005e00b800f010105260a4814b0f05118612387f0887f0c0c48343ed8a6242ea1a5c26124f102169f2881e80430fb418085110042136c2a3834b010a10fc2308488887f144418080210a8e0d2c0428549087d0d2e24e84c3099613244f2856d13a102162a38549069602144e8434b8042151c2a48579060213141a5885b0f264cea1a5c5110fca0d2a2bcc9fb098a276a2a4c0210a8e) (ReplayFast.packedGroup 6 0x15540068369002a15741bf808101d625c44bb8425093a21f44c380ed029a032413c8ef292e325c41c8839d1f4525c674e83851d3522de2f384c7003e003407c84cb002a23f44b8808100f6222c4c380e71d0e026c04e88b7166a264a4c3c00d0036029c59a941a92fb145c78c8623251d25ee43c945d12a125d6361921292df0aec15f88ee92d7003400f8153029a0a3c14686cb01e91e0e1238782929f092c2f287cc9283230c49bc8ab0d5e2312497c8ab01ce21b2495c913058a258a3b4c2cb113a026c46145f98c221da43bf84e709e243dc16e85f88ed30b6417190f709d617e222ec3ed08b91c3638687688b5f16bc913492382fe44c248fd40727324e5a484c503157d234e0b886dd0b560f0244dc22927d6097a430c011000e02a2427c51306ae43f426284f508c920de3d1946a905f047408b8f8e902f129c29d480b832e1df23fec6b108951c1e386870702e11fde25392948f7b50c400591608f77026c55592e08f6f0bdc94683348f6b0bd404d93d527ed1e6629284ff0f1e4a6236cc0e12905118e23386d908c51da629987788ebf0c2c3b347438a5e145c3be81970efd03b628580ed0f69075e0eb81e505d91cb63b384e70efa43341d14727871e10843fe9254832f16cc87b85ed032d1c7e37f934e8de701ac1bd46dd8bda16d40b840cf819e1e6409946cd89961d0a32dc4ff0a75184e2f18690850f01040f1828725ad172e38d8ec10e29171e2f7808b07a5003e007875e8b77003c81645ad801e353a2d2c00f275516660078ba48ad3003c32d425f801e097a27cc00f276513de0078fbc89e7003c99c445b801e500a1f6c00f27010eae00792a08307003c0c143a3801e47da1cbc00f26a10e5600793088727003c94f438b801e4d9a1c4c00f26650e1e007935a86a3003c9af434f801e4bba172c00f25cd0aae0078612853f003c9724213801e46da0f3c00f22f5077600786cc835b003c3b44197801e44fa0b8c00f0ad1008e0078022827b445c2ab83d2821b16642b7924a817f16a402e91cf1ece0e8a055c5030a4a44e429d82cd2375019e281852511a5018e28492a4809f00f41b2404d809a013c56b860315c1013e305860517ed01365fd8ae30c0e30a2024c52326ad01162db821f0cd1009e0248dad009a018c0558e71008a009c72c921d009d009e0018e0b0ae6009c1cb91a1024620d473487af00cd01160018e0b015639c42b9804d00c601140248dad1d06166405f910f1cb20e5c8d08117023a20cc7008deb22c60354405930a817f02ac0018049035102ae0248dad03ce01340558e830e7204f2055c00f0006382c0248dad004e1d5417484f701561cec74090250f5a199c8f78e1f029e46da055c00f07120134031804900061d543a982df05d20d3c1478be91796243c14f82a11c3e38042d893950ad239642c1839480c71c84031813d1d061c9c3968e81069e39a2031c72100061d4c16f874f0ea20ba473883510e6216947348e810e2e436c2a68386809b01340b8800f009a053c02480031c161d54175875305be0ba40318e710b6215a42c085830afe49740cb8e81072a39dc71981ed04f2071456a4063809236b4031804e80cf084c0ad40638006382c2b980491b5a0e5c0268027055616948d08123023a20d47348deb0f5e40940ad8e8104de116c07b404d8532000c70580491b5a009c172875105d2387c15782ad243a39648ee87b90f5e40940918e811cd2084c245815b24b215cc73840458006382c0248dad004e0b943a882e9008a0a6402680631c3e0ab4086806f1cb247743dc87af204a048c7408e6924b2084ca078e7080c713cc17280692779013617282e9055e01b41584045809236b4022806d009d0116007804b002a1d5427c84f309da387c0268e8300c63964037804503ba2e047008e690bba1d1c2c6829d1ce220dc7244063809a3a0c70f87550ea216a403187bd2456403c0fb8e0100ce3744104877b1cf9018e70f85a9009a3a0c0018e0b009236b401387530ea21fbc0918e6900c63a0481287ad0cce48ac8078e0100ce122c6e8871f041216cc73e40638e9e1d4439b90db23aa04f421d8e49035a39c2026ce1f0096000c70580491b5a009c8c387b90f7a1ebc3fb90251d02018c033806f1ba23964026924080c701246d6804f822e3802026cdad233a0e548ea8e6880930bac27982e505d213dc0248e33009a017c031806500c237441118e1f1cb2380415681fb053a0fb4741849b08ee2d9a026c2e505d2013c0268389015602fc39c8199055d02fe027804d071202ac0cc875305ca1d4417482af055a16b405f434f80061d4c16f874f05d20d3a1c4c0031c161d4c3a7826f04f23a0439d944881570134027800305be1d4c3a782e901560e241a7c581069e51221c4c13d1d06000c16f82e91d020a3c0cc8e1f02f31c9c14f8bca827b1d4c3a8944681570134027800305be0ba439d828f001e1ce4741875505d213dc0cc91b7260a387a026c00f009e000c70580491c661d4c16f875105d239c4055884f1cb2084c09e81790e421cdc802828f1c9219fc1c7804d007a2f9c4798e1f27e21a4c38f8ba5237105e602780ab042604f4001875305be1d3c3a882e90e2e05e42a68d85070f465c22d828c8427000c705874f04de09e413b8e811bd61cdc75c413d9ce2013c055884f1cb2166c0018e0b0ae6))) (q (q (ReplayFast.packedGroup 6 0xbb4194889c8ed30c34185801f001a03cc0a6876905963c8c7818277121d07fe006801b045e07fc42a862f0151241604d892e9203115443941ff82a2053411781ff10aa0c340f541ff82a2053418381eb03fd23263a789969187107c20789ba9117140c3db46338c6623ba442c30912d51e0616286328db31e8c40f87f68c6709fc330814f02a6241436c86330f02207442f8971120214841948885286a245a442c14f02a625fa3c0c6330fee25c44804633866618ca36cc2cb121d09fe006801f04fe1b6425c80f50f02222c26084b9135215542b386d51f751e0613f86d90972130449e46d984fe19843c088851192230c36c889d8596227236cc14f02a6053449482d928a60abc388893311021b6249ec555001a007c2b3814d01ea4f12474c32918d1230e442878104fe19842aa800d003e159c46148c9910a1e0413f86610aaa003400f8567118622143e68660910b22143c0c27f0cc221cc4b58309119223143c088811a9a26942968f189193198413f887312d60b6418488730a5a053411588e91e32232249cc10b17e924ce1898317021624f2485c52b25391e0618b831314321e0449c49038d52240a471d2bb0a8123264d584891191230e36b80f32142242a36cc51105ea0cd436c860090eb142c3da47cd861224a213fc7cd0cc221d413f88ab0a220b14165890f0612230c471936913fd238e42c80af11c6270431e8315036208c496e87a10f924dd2485c99f11160fea13fc7cd04fe14bc69c8015003e242c0878fc484ff1f341988567066621cc3a885550aba054c2dd80af002a007c6308fc504fe21f2489c42501d921d643a887312260b1c50748758f9a21d418488aa90eb21d4442c2cb141d21d63e689ef002a007c38f810f127221d408088c50cc2003400d80a70476026c7844875866602bc7e2821b1216095a3e6c87510e625ac18487cd126627bc4628529057e24e444286e1062e21f43b9822f234d24ce3e6887510e625ac1848661029a23a6440851123864ae436cc6a90fbe1b6414947cd90ea21cc4b583090cc22864464853101364abc3d5885d0f9a206c50447cd801a00542f190ef0f9a092c4748081279a132c3058f19135524a60a9814d114f0a3c24c828c90eb15742b3871510ea22160a78977056521d63308875110a227615f8932910b0534160893912521b949618991110308bc43e4875927a0b0450a46618cc20b2c44e486d8a5e3c6242cc52f259d198633089431125198645188591132090417b814f10e6221484c88a70cc20afc43a48599146178c1998143001a00548778081129e21c43e6825110da06c411784cb0e8e1aa429888591e3222024a1c40f1109129687884a49283140ca08492b896e4912088ced71fca04447da47818652053c0a9810b264d196e28e8780895b12b432d491b8a5a12e42a0490381c2428247ec5250ee923b60a7800d002a05342f181a701024e2c264835728f9230604d812c916f12bc32d48ab8ea20cc4866488b916e222c47e487d90fa1f340ff814f02a2054c45588c112be250c2f282c3123623b47558135232923b60ff8902918322ac43e87cd0596260c2f289ff08222702455cf73001a005490c48559256256c11f88ac8c6725bc47682c5123507fe191863283fb18f43f581ff03fa3dc2319c63305be0cea319c15102a618cc18382ec8c67433431988ab10aa230249bc66f0ee921561818855118621cc45e840d1165215646283030aaa159c39089370dae2152455c7cd060623142aa85670bc61b5c4a08855860622ac436814d07f640a4070949a8c6718cc4d8814d136e215479689b7829a07240e390069363003400d80a69353267c50789130d6227724cfc99f11fa1ab448749a3873640524cfc6af0d66275a3c6c51128664c5a319d0cd1ee61f344cf83030196003400d80a70ac6155400a801f029a020407983830bca0efc1de86331e663c8479e878d1dfd267e8258f730ac61554319800d002a1fc63f887cc933705440a9830505d918be317830d25f9265e191830721990436086917923612636182800d02a2053400d8253289a4bf2445c0e7111525de0a78015003e054c55a810e925708ec12088c09207256c46682390ac6157400a801b017a198c4a580b71a9521ce0a0887290fb053c0068015029a240c3e6487390e625dc4b8898c90e721f4495887312ef25dc1628951098e264e2898f589217005400d8659017921ce00f8015003621cc47789011326043c4768101132e245c7e280af1ff202f432c890b04823f424cbc3130a22053437887b5132222aa4c9c511029e054c0a6832926f2245c18b87b511564b344c8c52925864a74117897b9542218a4bbc87d029e054c45b897712f60ca49bc8971058a21cc480891728d614a43d0885f12ff4b3494e497b90fa22dc4bb897b12fe1acc4c6c96f11d925fe43e88b712ee0b14489497b92f6244c15c893892f70b141fd887292ef10ec477887912c625ec28586b30f4a200c96c895512e225bc48d4971829e054c194810b0e0a0ada479c513098e150245bc0e901d621ca43ec5e70996003400a8081116e1574260837f098e15541b4801f01f221f4479897101d221ca43ec4cb001a0054040855d09820dfc263855506d2053c0a680eb12e221f474e8e9b1d2e3a6401a857d239e25fc05f85e31d3d21f626584c1098e) (ReplayFast.packedGroup 6 0x48b44a948ab8d521d742fd93b09147226425984a312c208ac4ab48998a220cf41a180e90ab64d52408c7bf028221ec19e8343093a132c262896112a6142c0748449100a1eac161935528d224744b282ef1021213e94294688f7f05043df896512ce253443d852b109e101c4a4484f8a220d0c1a0874b024e1f5c3d083d5060214449578131012a0384074884e8f7f05044a6814112ce1d3429587bf082225723dfc53106860d0493a828b115e254c43d850b269a049c3df4897a88a282a223c74b06860d043eb87a126aa227c25984469117101c4e3484f92a6213c4a4487d8e9224fa286c2410a1921e6926928290e7180c98b483f867a0d0c356850922e64d0a408c32b09e5111e19e834306821d2c356844710212066181917e842b05fc1938c77042a08b23e6c1cf24c51e6e12f813e8f0306d416d826703da236c02080228dc7098437147438a320fec85380e110b650f480547078bc20f22031c4af2532018c42d84df103222da36ec2bb057e2f6236bc03f112e03d2346c2431d55198610f808727a118ce18f824926a64b440bf82e70dc24f5c112455d864a0c1c28e855c8c5f06ec04945ad8fba217c18b8525126e222a2d2c85f0cb91436301850c83f707ec07380eb14e507ee51d80e917c102ee0fd805502ed003600680ba885f0034217455d801a15722ccc00d0c6515a6006878088bb003422e4567801a1b722b1c00d0e0d155600688d2832f00340cb44f3801a1d0a1a2c00d06890dce0068372801f00340074359801a0d6222dc00d18450fb600685ac875700342d243a3801a16621cbc00d0ad1097e006825e87270034279438b801a116a1c4c00d07d90e1e00683aa830700340c14351801a0e8a1a7c00d072d0cde006839285cb00341c542ab801a0e2214fc00d070d09fe0068350842700341a741dd801a0b920d6c00d055505c6006829e82a700341094151801a20fa0a7c00d03b9053600681ac80b300340b84023801a008a00fc05923bd00562fd868c801b003400a879b10f900360a18015029a054443e800d061a07ac317941a803714b4883400d802a21f40a9898d0aaa159c00d88730dae053c13f896311de0cdc00a800d003e198407980e71f3d006e0a9801510fa00340a8814d0036426c99590c082a709fc0a08152866f257c35788ee82a7054c43c833702a6258c00a8151029a1f34860909b0bf6158a19bc96310e60cdc477489381424f2c97d46618cc221e2286c50d0f6d0ce629684c11e31005600a824b11860ce2442cc611f890ce605a83390486005219cc15306721f3613f8879115a256c9b489628673092400ac015049e050c19c801502a6050413f887912c6257c3e6877711dd0ce600a888510e50cde3bb895e8517144c1454015801a005400d88ab11320cdc45688cd10f2029c04d80bd129602dc7784337801a006c19b8339028243340538893116622f244cc8ab1132054c006801b12c6231419b8339219a029c45188b3813636e244cc8b31192107c12a8898919322ac46448b38a72003400d80a7003e050c19b8339125243340798db9120a37aa455c15311a219844558505081e424c45948d19156103c46848ab82a609fc46c88bd00ee0ccc4dc90a313fa0c3c455493386123b02497c6030a1a0c5c3db491b885a12e424a4917a6764b84590490f8d2217b434940bb817602e401185a5176924062f1824b11db06ac01d81a491cf15341b3442f8a361b0c106861d0c221d9c39e82db0b9a10bc0b848df885a4bd246dc2472195223e0058007021d1b6636c92f083af000c0eb43498a160d2200bc525002d2206289891a90e31a04694480b8a3625d23f8c31f22610f6e28983da82cf0e3c0b342eb85c60baa2e3c3e70b8d0b7e16f888e8c37186c9bf4173828e05ca0c1d35903050e2e193838a8f1b15fc5a747838afe498227bc30d15710bae17584f68f0314cc383877c8c670c1c192855d9016450a0ffc3250455053e44081ff029e054c2ae41fd845e07f47c081fb207915762ae88e7131a08e4502455d845e05440a6830503d6025497e85fb27be21c44c682391131053e0ff8881001a05440a6801b045e053c97e81ef21360c3404a86330f02258c43c8511255e1f3c3d5895110ba429c3f286a912be02a4480851911da256a0a7c1ff0aba1e0c117814d029e003400a87f103451e0e11a890111bd19ee3a78b0a8cbf02749ef455d8bf6197c04a81530aba258a32fc5fb110205440a6822f03d60c34184896310f21e344774563812a15769ef887883ff1e0c440800d02a2007c0a6801b045e15740ff856312c62a8440f865f0f56217498b90a70bf61aa40f7909b015223bc07987cf0eee25444af851910e6484c4ac87f712a9197e2888151029a4abc9338095217e23ba2b1c14f0cf6243c4c6875111b507fe3a7890f03fd157644085630aba053c48b867b121e1d444c6865e922f21e43c1c783110107fe0a681fe8f070ccc0a6891703ff0c343c181fe922f0ccc13f8142921f0c844cd4901848208e446648c9881e252a0a9c1531192050a3b4c5170a81054e0a0876902a6256c208894a82a705043b4898702a6240448b894682a7054c0a6830b104a243c1464917880e252a487c00d003e03d2480c9010a2e15542b3862312fa0fcc98f8762913b0c2c4334855887248d23b4c98712021d3c3b4815102a6)) (q (ReplayFast.packedGroup 6 0x1eac1668133063614941a18341024e1d343ea885b1276506449246b192e625e446f8920882b2254247850506860d043a681270a4a0ad425a84af115a4bb43ea885b10c61dd443d841512e626045dc866f262e262220ac87b082a0d0c1a08895091e4bb443185250eea14143a68127056a12bc27287ab24ce207c3fb88ad0faa216c465866f262e1ac44628bb913e11ac624788950a0a049c1a1834125da207c3fb84e50f56499c3a68525056a12bc20a887b11961ac425a88a3135e1b2c47d48cb93d224344ce89d311931b2c9e3487b882a0d0c1a08895091e4bb443185250ee61b84282874d024e0ad425a88ad066612743ea885b0cd6232435490a7068e21ea20ac3430682225424792ed10c614943b986e10a0a1d3409382b5096a12bc45687d510b6105446486a9214e232c4b98bb91311232e1a18341112a123c97688630a4a1dcc37085050e9a049c15a849d068d105644a8405082a26f2464c895091e14141a183410e9a049c29282b5093a1d02456c8950a4a123c282834306824bb440f874d024e0ad427287ab119623243fb84b724ce12d44ab896111e2251436593c71159232e44a8525091e14141a183410e9a049c15a84e50f5604848474779912a148429289f287c3123c44a8505067a0d042fd862507c117662ec86928e5b146c0a787628dff1b2c3a444e5891e2254282812706860d043a6852509c91b7e883838100d63f12277c6ff1a7213bc39691a50dbe195432881dd059e0162396c269261d1a9e3a792a726820c2c36284e909ce1874308872d06a20b8435387790caa07721f0c8cb01424bec1f087a691ab083425e842f0c3a184437bc7010dee0162469c1bb0755225612e80b48bf319442fc449ba70a10b429b849b1f89212618a8848891f0974247889491a314d4109813e919b17843a283a3229d23262578952918b12bc25389ce918712bc25b89d8917b12bc25389e303fe273a45cc9c3094e07fc4da48b386ae222a457c33d068613fc22448ad882e2522386c6550e1912ee2b18533085a0cc41099385027e126e5fa849b097644aa454c523138d214e198871110a5228e4c789af278e25b244fc9f103fe2592448c5231395223620a8a0a910f09740a1448f881e221a245d2110916123c83444a58a0612943f2488b867a0d0c1a08e471c8a0ad243fc41f081e26f22ccc51b0b3121ee4a2898112d251144c44879848a22d23a1c4c71e3909760a0874304ba2514205894c90ef0f3c02c4837a13e1e8ca2b8903214d1d0e16587428f7f14b448d47978da2431a3a1c743093a20dc263825d0f7e21dc3cb840b110d21de20589ae906f09744c2840b13851d0e3a18531106e3c644d048378a621d0c12e8f1912d221dc4cc88370962265421692f5057e249241bc74304ba25a403d883690ef1d0c2988f1904ba25a403d84a9106f0cf419f8836907f0de41bd854d000e0d9a408c36707b520361bc927110211d0e40685130e863d6241bced720be4804834480d901a1d0c12e883f106e12c425189791eb213a497a82bf124120fe12e841312e520de25884b31309204632a88e08e87204426382cb0e85204624e880d84ba104c3dfc9730f2e21fa3a1c25d08262612358c74d06860d04295887888f309044224447865e13ca12ec531088e1da4298844704ba150428a888b134d111e12e87bf093a132c25f84c50e861ac423c8317088e1e5c4e746b18f2e2762076c6b101d911e63df82f506860cfc3cb89df13c6273c28b852f066213cc3be84f706161b8445c88ff0136039c09687a1100e204423c4797867a0d0c2adc50b01d2156ca3547438996228a223c343067e14a4372880d2501097612e849d0996131422387bf111a20fc44f4447898a132c24e87bf113222b212ec7bf04ba111c4c98743062e1e5c2f08f1d106e26540748b2907f520de04e884527be08bca4847978f7e1e5c17b89d3048242644d747978f9e1e5c48688b3057e27a422689308f2f090495c88370fbd1d0e12e844713261d0c3cb89ad080e272a3fdc5fb0d111e5e41687971166265420389ae8f2f266420389b48e8714542df87bf13c61f3c48c8899094627cc15f893f089b09846b34447932609743df887b111a1134296854109d24bd4223444d9122113445485290f7e128c3a5833d06860cfc1a0906920be39941d887971dae1f7c06692b8889b1efc38f8447857e21da12ec7bf0e86097444f88810ff6223212ec25d11021d0a12ec7bf0a221d0c2968447067a0d0c1658a1713b203a4a3587a50f46200c3ef844d0d662444198912f057e239449a871104ba09840e7810b043e0ada3a1c5310e86227c91688ae8e8714c43a189eb245a523c4e747438f7e264c2988f1d0e86212c9f684070f461eac2a087df10ba13b489789c305824d0c8628927117223543ec88fe9167128c44c48118a4e26ba3a1c99510222682201c3570e861aa49d8947d0bf6100c8a948af8f7e22444468811894220fa223c7bf115e14a4408887b114622b40938446902322bc3df88110a521d2c1a18341024e144416587d70f424fb4a2b92af1342038404a9480915f1efc45782cb13d522be3df888110f6228c09388ad088e523c29589c2915b0b2c4ec48a390221efa43dc5110a122232408c2cb113d1fee259883e87c31fec1f047bf8f7e14bc0a0833110f620442e189651146) (q (ReplayFast.packedGroup 6 0x22ce54288af880e2a4a456cd1f10962d02455c2cb1a4122a65568419150918264458608914f2d0ca478b3291474e4c904489fa6da4d545994899964e49bc5a3476189961d8215ac3050569225e9b48c6a912b35d452a8d24912331ac52a8c52911b06c411981d09117050400a46098c120052443c32d027d182653387d3110e32eca478cb1194e102c43e8c8a85bf0cb43138309036a091c9ac8461257e0b7c05282ab0c12226a443c7d31e3a132c645840b194d1f4e3e98c9a90ff102c64545bf8a2a132c2df487d898a100a43dccb90822329a3e9c407194d1d662f086cd0eb21a223c7c0cb1de11d061e085b927211c1e1ab84c90e0d1bfe89792b917611b7e1628c168c170b1460e45ad862a2ec214ac0030529005600a814285070b146004245848e3004184818302ba1854a374015816a005412286590b59091600a860b05061d0436f82450dfd1d0636f88050fa50a0e00a860b049a0a0c37fc5030e82103c6a48d450f1e149425b83050dfd1e3e6a48d45164e149442d4741956614949d4878e850710fc126840f082e106c5498c011a0a33643e785e11a6e13241ab86910cae4e4200ac60b0506005237dcd710eee305a141c2830b591ac65a193691ae1134e1ab84d326790a0e14188d70df61ac43bb840f18011bee55782c91481172e95f85ca8d63103c6a242838b5a14dc1f286fb229a0e4c2eb840f082e34140d682550d2500563058283002a16b620785ac802b1d04207841708360054358478f8a062abc19f84b70f1d00565498b990602094c18e887b1a42333425b85e5002921ee43d849d1ac2100c852487b825e0c7418081c10a4a19ac28194250a764a1c033881f0c9a191c84f875b0aea1a54901883913661e12358c52515261ac458c8d2110b712dc96f46b18a4a2c9c9e7931325be1aa42fd849d1ac24ec4852433f8d622aba141c283067e1f4a3fdc41f082e347a3e9c41f082e106c60b8aad1a3e33ac3e78d5f0992100a19fc565067e1b7e36f841f16811b7e36f852515664da46ba433f8e421d2c3a08525081e105c20d8a93024e0c0419f936d279e4c4c04d92df0f421e9c35485750bf617fc24e84af0f8a09d45c68b7f27622e8a13ac12f10be08cc18e81b10fa61dd43b981cb02961a64326827527050cfe567831d067d1d062078d4885070c8c207841f05061f546a14283883e0a0c6ba8b410a4a1b7a141c41b082e103c1418bb114662b3c5bf8525279e178496f86a9093a1d1a141c2831a92149418e833f26da4f3c96f87a10d52127442f923b0e810cfe29283010a062c6458485e10ff622dc29d833f16650a0e2818ab314ea289c292831d0bc20bfc3fd88b70a762a7c24e82828ff7207440f885f213e1dd43ae863d0ff5201612293a88fab094c9d1478191561d6a3bcc23b1b0d1bfe869916a8dbf107c55693cf2626122496f841b0d5217ec68f849d095e33ac9d88d5e8d631f94520460b881e351a2d6c41f1a8516362f08ccc8a3f12dc281834089cb0cdc3c044d58df62382247c60b1125122e2f1845502fe069426e89011c1218740b7433b8d9649dc19d4415801610e2202c30902ba09844534237862e08dc84b929287c3131c78c4343862e0bcc9378231212d00562818067002a4a1a1a0c78f0fc901b6036810e867f1274201433d8a221e844288889262d0b462d692b8856b094c3c3425d8b721b7a097c887080a2254247812f0b1a0ad424e84e505a2129c25a89f3131610b412e89ad278e12643c542d1912a103c15a8895096e22e215ac33d05a22254247850506860d04097858d0e96049c15a85230a4226bc4da948f03fe270a19ec2d1091e04bc2c684051132278a168c895091e14141a18341025e16343a58127056a148c20289cb025e163444a848f0a0a0d0c1a0874b024e0ad4291825d0a42147c4c789b510fe14643a8842d09f60f441e78325067a0cfc967848b0ad204fc1af80bd00d6416212ec417112904be24788950a0a049c1a183410d6204bc12e84150b32147c15a425d825e0b4409786b1091e2254282812704ba0d0c19f8341056a222c7338e57075a13540ff84cc85a3147c2ae88950a46105c4c7412f8d62101424788950a0a0b444f180e9115e20143d5812f013a107c44b89ac85a3101444a8bb9142e1bfc29a842d1122146c202874f091e2254282812706860d0429d82b526ae207c16889190f4604c496286d101c20f8423583e913591bfe2028bb9142e123c44a8505024e0d0c1a087790a760ad49ab881f05a224643d181310da20b0c070887c8d63101444a84e517721ac425b8a168d63139429b85988b1b0ccc202889514361ac425b84a70b191ac644a88a9091e2254282853b103e1e8c1a18341024e0ad4168946913be4cec20d89a7116626222c6c89f14210f86202889507c222322a5c58d06c513962028895117a230a20ac51b067a152c72384571ccd101645688950a4a123c282834306821d3409382b5093a12dc25a8415118626144e18405081a26845008403288a284220ac895091e14141a183410e9a049c29282b5096a12bc27287ab24ce4bb440f87f7115a127420a831b0d621bfc46288ff124e042c38288a48dff123c44a850509ca1eac1668133012a04c407088ad0a4a0d0c1a0874d024e0ad424e87d510b62ee4a40887b0dfe2454a0c88f690f7123c44a850509ca) (ReplayFast.packedGroup 6 0x54025820f02d609146b98223175e050465e823b168a0b7c1628c1a844708d411142458482088e0a08cbc82d7012c4458cbd002a088c14a8d7310b235ec18b820f048a0cd43ef87a302d614c41f08d6328d62ac214ac04b111632f46a38245213235ec0b5804b111632f400a871f057e31ba122c2f51561088e00a853100962ebc111831515620bd419a87df0f4651ac6b1828b19de102c6a342238096222c65e420f8096222c65e820f047608d45a28baf05960b1415f8d7718360e2c637420f8096222c65e8d23002a2ac44228317062635ec637871f02d70b2c6bb40e38c0e3d12036c3090b95012e00a80e300da012c304816b041e0a543ee87df10be1e8c84f936d15660c5c122822315260cfc37082830c7a0bdc3ac840b14e90a5611d92b915660b2c98993691af217ec6ba85e304961a4a107c32d07aa22ec5a38317144e083c3ee87df10be427c98b90a7164e15d429592830eea4a74322864b24061a540d9420f858a2b7415f92b905962bbc117824116862d0449185e3069e1a4a0b5c85902d60afc165820f0e3e1ac4557420f912e294a0b5c16b0e3e0b2c5a1416b857e2bba071c06d0096182400a80e302d60c5c46185110f6a2c642038b2682d734944258b4681c7216445688c326d2295458c409985960b1460c406d802a1824025809902d601b40da89f70c7a083c071822f04820a54313868d0f82003214acd431aea0c5c29582c50eea305c43183090695038e16280e305be300460e83170a5620f2107c20f0505038e1628295062e35d460e80e30716523c6bc42958a220b1417b83350c021f7c35487a328d6515c07080e3182e0c243ec82610529038e17b88f710fa009c3ec8c0121323072036c60900960264036824101c60b7c14fc2c5057e2f12036c01500960264036863d0c1205ac14f82f7066a1f7442f82c105be0b14600882918390cfe559882915250b063048015009602640b5829f05ee0cd43ef87a30fba217c122946b01c60bdc4774245848a2ab2036c609013201b411782410f62038a036c01500960264304816b053e01b431382470d1d0a7e18b831318e101b600a804b013218240b581b511720bdc19a87df213e1e8c3ee885f0e4201b44f38d7518d6350c556852b253a1dd432582c528d6429c98b86ed0c8a09962ba822d8d6a210440a406d8fbe427c3d187dd10be0cb429882f7048a4abca359457214e4c5c07086a9012a23dc2fd83f7098e0d8490d843104be04fc036822c848b2acc32e8a9284472acc4858a9283e71d4c89b416b90b206d40b588b912660a0c16286fb1832523c20e8c0d10fa2f8a0b5c32f10b214bc3a88515036a1c7c90392c90dea0e5c2ee862d0446091418982c5178a0c24a0f816b0b2607cc92b835f04c9091619792070dea14bc964839704860bdc19a87df02c22a8445940998096182404c832d053e0b14122840717e63484a0a82c0853f0cb412381b5058a09142038bf306124d640c192bf0bc6185414f420f857e0b14529838b148104be1658d7881330054025832d0c12083c0da8099045e09040978d1f155a027416293df182e17ec0b440998132225418b92b9108a1f7468f85a51a09083e107833e8c1f0b2c6b8433f8ea20b1416588b90fb23062141c2cb155d083e38f820f04470904071420f865a481c37a853125920e5c38f81b511520b1410783131121083e28882f7066a21143db87df17e617ec3d1830902d64fcc981412f845e0904111817f01c70afc6354099950a2ab44978ab28097182400a812f00960264567823b01c61bfc3ef87a326da28ca071ca330a221ed418982cb16ce1c7c5d6409981c644bc3ee87df10be1e8c44c936d0131038e057863d046a0c5489787dd0f92038c10785112126229c593887d08162c22107ca9327d2289a071c7df0f4614bc1f085bf113e29d42058a92809704bc3048015118a14c40258a33058a2d6c07188d8836720ec40940e38c4e0f845d180e907f61aa49b7404b809614c489787dd0fbe217c3d1809928d6038c1f0887d11be49bc2058cf0828f00143d640e39aca49bc69b4099956649bc549404b815e18f4908825d046a0c54313866b038214541ea912f0fba1f7c3e487a3213e0cfc288930328ae429c98b8095012e0264071857507ea0f4414180b7041e084420581470366183c41c9163000a460402580bd1ef90a0e31393ff05050cfe2988a93081629d42df828b067e142454f48c5825e1824462801491bf0b2c6a248c585ee237c5d58b99048242645d888c511b1237e46f88e5046a0bdc89787dd0fbe217c3d1946b11e223be477887d11ef34dc84c8d6491e335d49378d4291df10742088cd891cb237c89787df0f4614449818095046a0c543db85fb0a2a0fd41e7938691c30e249084415882a0da246fca9308222ab2459c71f057e294a097c60911660052068c12f01a105ce0978172800b04bc0024813825e204a40ac12f10291e16097878491872a144258a26916722cc29888c311be3484682948f1a220a2c2058ccc91bf212446cc2cb1759230e4618b8d1a0a08d446c8d252572425493748d98e3e232e15f8c5291874fb43d187df1186101c5cc48c58e3e0afc5b348c3846a101c95c82bf1a921c7c62f48bd836e0eaa160c2c118a50cfe1989211015e18f432a8a93067e02dc184943f0b9522e616582bf18d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15520c1c24b03051806196889a8b270bf43dd412b870a04aa11bc2370b250d0e2fc830b0e7a05c427487650c3a07742b193b4846f105c11b834309860bc42078b891a1a0c5411a8503225e1b7c30087dd0bc220b4354885f1a1e2ea498a435385ee0bd45464237882e0bc411b841706870bc420788ba846f20b4261834317122a0468782f5058a149411b8bef1a1217843804343905a23bc261840d068623542f0870123260b145f88b5717fa12bc47c4343905a14d46978b9115120c5c32783430a0a0b149438b1d17ee12bc15f8353089a3142477c315062e2e52472d2fb15f11cf618581710ecd1c06362843326821cf438081dc91bf30bc2268c8291b70c241604231862a08c485546cf86161b3c3b248d981d22f4a462c2cb163d230e3208ca891770b2c68546c988661b2402c4711834a3ffc0d54189836a062224dc10b0e22126a160d09f05811fae01e836a858349fc16041fd83fa1faa45cc6270c9122ce03f835b86b60f12457c4b7158922b6282892a9153176c02c478fa1a216cc8e246ed896e12bc68b44e58dda1e3c7ba418983120bb4134818b09c915e60c4857889b71d4426d48a7811e4b6a450c42d114e228404048a7807a00e423248a180c2019493d45a581f2483a249c18d092505860b085a4913f069c6bf910c9123375c18288912851002e00c800b1576234244cc747112f0f041e38895807a4eda448c24f1bad222e17d8a4480d301a402f81aa90ff05749dc90c090fb2184904487b8d22243c33442458bb609120b4c2ab02d1021604288b68dfb103c20f8ca88d171b1443d86fc8c8b0f0401e83c68a6714cc9674169848e06d418481ed02d21914345487ba7f64552420c4e926e516960dc80588a371b4ca384353897a10cc21692c50a3616941bb8352907b03a468d483b8d5a1802414d095225d205611a88a090274f1c24c93fc901710b425e92f48a3712f4216851b061a1b0c4059145218e3f223fdc4bd17ea16b625e87010b59125e38884968ef32f4c0748a388c97192c7f244978ef2125a3e9c41f083645d23bcd38522563f1237fc5f315a11b763bc86dd0dfe30e23e0d3250efd1ec6120823517751de636e87788f370574128909a8ef30b2c1628bca8eb30afc632420f8596083a37fc2c917791bee37d8bd9198a1acc65a46fb996e2f6c3568bd28ad30cc430a86210ad11b7616186dc8def0b9c9b141eb836a07aa376c0c727191b9e65780b716f51b7e20f840f082e3422140c00305011ad618b831d16c11ac620d840f19c5192e0898fb48c370cb43cd406381d6018a30cc41f081e355a307c4170ba9182e09e84fa8bab103c68741eb848607aa1a8c40f06a116fe979861a8b5b10b41f686f706be502a2c9c41b081e105c664448b84ce0ab2218c2c5180d105631288da86a312dc2578d3c867f0afc63342f1881e105c64b4283881e3562107c40f082e342a0cbc40f181503e6009800701f105ae0b587fb1add0266155868e801f012c0a1800f032e0a0c9f7830b0132083a141c5170a62150493a86230ec64fbc16c874f05aa516c26586b70e761a24155828327260a1c90491f3035204fc0f383cf228d0a0e1fa83f3079e12148da825783ce06a2107c5170a6215049f7830b194e2f5410784cb10fd083e1648cba832f012c0a1800f032e49d42d6822f0fa608ec1658b4308aa122c56e82b915dd065e0a18531032e003c3e9804b24ea145c2a0825705160a0c6928317041d0a0e1418317108a22ba141c4071a91095e12b8ccd0816341212bc25709a2209404c425788aa104c1628be2841f2c6468888751509065e00787d30096050c28b9211015e065c2e1830b013248441c987370c3a382205fc0350afa02fa097c61704fd003e097887b041e012c6a1800f1aea0c5c2958b350b262d0415f90ab068631ac3ee8bab0652217c94e82c50dc2248c60b412f90f6083c0a1804b001e095c178828305ea09040979099058a209460042f18096050c107887b001e095c14fc517098e3d6212bc24104ae0a0c17a829f2132237a14fc12f04af090422a8b3505e223dc12b850b053e10c43da429f968e4264593425795264264559400f8096050c107800f18420c2c04c887a801f484405785b30a2e13dc29882d50b7e003c1cb86f506a247ac1e792f3082a10e48ff90ea841f1f4c12b860f04ae1f4c120820f053e2a1468285d51a490a7e14182f5025e0c5c14f420f8fa6095c455804b02861db43e98257041e111c185809884af1f4c025814308aa1b7c025814308aa1f4c12082f104ae186422a833f08630c5c305433f85e20a7c30542578286012c12b87d2853f090484c84791525095e38f8455053d083e3e9804b0286145c10784f7067e11e4559420f8862095c10742cf83ba0b3a322c193044d0bc617a82f114810e5e057921105aa0e5a315c3170a0a1ed230ccd25213234121cbc6f5072d037635080dd08711406282850115091696315861900b1164e2d285928b5b1de42d6462d9aea49b463541b38aea06ca2d6cacf046a2bf22d2c23b047e32e22c9cafd04822d02218c43116ee09045d54431846a08e465c438b89f61a9421c433f862e16b20d9c1b32405083e056820f1e590b063d1909c852b2abc8b78ab2848b094456f42239a4a34843738c52841f083c04f809d144d083e58c809b150905ae20f8d1c8097) (ReplayFast.packedGroup 6 0x427c2538521062e0b2c33b87e1250e1bac377822f046e0ad41328c5912422412132d09f062e4a1c11b833b04ca2c8411888d31725099618b928700ce041c3ad85eb1162099219dc8bd06121b2c1a58d18856b34c462b81070eb609849e98b1e846f23d45fd80670eb617ac13241939a4a348c46582cb1a420b145f98525010a34443658317117a2c6411b885f262a1b84083849d096a16348994107862e14943f0934b00ce207c3d188888157105c05585052152464c5308bb9104a255454540ef91ca1e82055c0ab129e105c40b881f0f4603bc0839409104a252413a410792922432077c94f102e207c84f87a3103a217c0558417020e064c6518a61194249248538c330d5222f40774193902e207c84f881d10be129c1918303087e1f5415a8a8f151a28bc5119249284a503452686e10d5209843f8873f03260a3a15ac303102e207c3d1881d10be08f41a592af0502492419d428181362ba211ed2dd1641041e4a78817103e427c3d1881d10be02ac2538417121a041c5478a8d147a0bec033875b0bf61aa433e86e1284a1dbc517863d1235041e9338bfd17f649245e082b5047902ae20b894f082a02ac3a78817103a207c42f87a3020e328c5308c9f120651041308b73283e4b7457b4107902e207442f8417020e2a3c545924928822934517824d1169041e4128817103e20043d1881d10be129c2908417020e346c41e92df25b2210c5914107904a0c2c20b8107250251041669469120e2e2a083c4a70a42105c2b292df163d02ae20a8817103a207c42f87a3213e02ac6518a61193e3284a2092af262e2dcc04a85fb08c203be9b68af68157205c40e885f094e0c8c1818917151e2a2c54692490dca51040558a4d145e1aa435682610e922a0c147810727f603bc14081bb0045245e40b881f213e1e8c40e885f094e245c6998d3528ae429c07086a90e920b0c62d4917a13e1e8c924894d2502510416681310266038404a895118b22e4c43c891692a3019c85385fb0d521d245b2846126da2ba24a6c3031a620d2c62b441592a2205c40f87a305fe10544a6490d921a298220ac817103a217c94082cd2882207c3d184a70a4210544aac2c914791056933813325be2d5c04a841515ad254640b881d103e217c3d1909f05fe254c9338bfd17f651041808951179d254e54684a514792546933813317f62d5c04a93170bf6165411ed36d0479253e20b820f1936083c29c894900290cee19d825326da2c8a4a6ca8f24ce2ff249dc101216d239640390b687af1e841eb87a48fb7239453141bf815e194432c921106621d4434d86a30fb60bb40df93891275252e08086f1216d0f5e401812707ad2526191830726b91b1636293410c3a184413f867c928f09fc39f46b38d662d7245ec3090652098494893fb051e4f6c9ec828104fe22f24a2c6cb18f1250e1d5861a902f148440b4927861a09849ed8926927f1b2c9dd493d847e2c0249dcd7d1f8924de99286630b6e1fc249ac2c3186924ce182815d1f8124c6182815d1ebd24be9dc8866924f098419589269253427c3d193ae924f49f40b8870f124b061c89849238b66172a33dc26102ba0a346b4927c885f0984194867b036e0c249ed842e83d705740f548bd917a3da2490d09f05ee25043ae86a90bf64d12480c3ab26a5234e125817f1202003475588d305451b8e36286e2923b1bc494b491b849a1a3a48cc6d10dc50ac60f881ef05ce06dc0af83ab056110be36293d927f609fc1d59020867b47c43728c3885e30b245e8420d841a10bc30e861104fd08de3ee833d2155083e20b82f1041e0afc48a420f846e23ac1074915881e313a299c2c517f1083e10782f18a660bc2488c2c9179d24369338bce9217207c3d1946b057e314213aca6119462bdc64c852504e9241618b881f104e1e8c3ca908f066a0afc0908c5915d222240334903993e24ac61945338a661b7a47fd2dd163923ee5448d2b10b62c72299c2370a6609343c3843f11f3103c20b8bef0576313a299c2370a66183c4488525082e181e2078b151a16216c54042ff9516499c5fc423d85fe288a050c607047a0282475c10b11d523de15d8a5a8f0f1e1c16d8d668bdf17bc31a40a185e6353416980a091e3027c50e45cf8cae173a3d4c17f24b63aaa0c4c00303111c1625b8a9886774bc49aa945717fa346c070833a81434bec0508aaa868f130c1a345ff824e1ea496e4237882e08dc2078b888bab23c48544237882e08dc282840f15010bfe9338ad684eb22dc879934c84e71b8408588a4846f1b7c20b823704e609d40ff85d484eb105c139840f1a1e342c8a882c3189d09ce448841704ea09cc47b84af081e340c46a8d0c84eb105c38285250e9a2244139872111ee12bc17f840f1502049c96e93cf2626026c3d087a70aea17fc3e282748e0b22442078b14868f1c141a348f7863a149447b427391f212dc13948f9863a149444888f7a50e193c58a92df150123c65dc91929173342c4958c4e913712d4671488b8602222a2fbc5f707a505b636980f102d9124e24984908b9f173c348481990f616dc34845f78bee0bb2101ca8d151e080c545449784a222e2142c10b092d0a0614282808def0c2437b46098eae182218fc31f1031220e2518882882b0c3420a47bb87624802346c1b50d191d9619389228e0315c44d145558bda)) (q (ReplayFast.packedGroup 6 0x8a192c6b722750b4619387a8829f17e4396814f0c3a0b440ee42ff8e1a0d0a168c3891f7d03b621284a101d90ad67a48f03088a3cd2158c30b09e50a3e96083750d6e07742e686110c3a115412a84dd03ce184a13ac32702fe09fc4fc42658a26119a127c6210d2508f6195934f0efe0e1c384870f0ca222a4349423782ba430443f8499025108c61c4934e844f1afc0ee417382e60de20f5c5170e7906fe32a84d482e3061c0b841738de605ca0c7c5d328a905ce2da910f044d05ae18481ea82c3175c02c4097a42206fc38d404d9bae00ae0f8802b002e2094185804d082e464c90886e1012e058429084a7102e040440e8807216e05cc96f9465162d0586107802b0a7225240b54097882e013448a402b9bae14e41078015002e105c8548817103e1e8c0158a8d152a08f2015c417002e07c4181832500564d74118402b8a72083c00a8417002e01340f889150202148425390a9102e2074403853707ca1b8423d842b08520c949d1881f213e1e8c18192af28ae4c5c853802b01c215d43548293023a08dc54a86290336063c47f833b1d7a025c0b04237889e07c2118c41f151107c602688f882e7293449d8a8282c317f40b940ab8a9a02aa083c0350e01013600b8417041e01349bc810702c207c454582cb14c107c69bc81f10fee207c3d18231211e51ac07082cb046d08c640f87a30a0a080c0b087510616219c130823115ee0bf49a681311932038496286d10be24fe431a42318656249a101c5f9015e484432a87090712077436741f1801e05863a8830b10ce19b490885f50e1e0e240b886cf0b164ee2083c04d002e4de429b8417041e041c10193790a0a058440b881f0f46243416582fe82c32fcc69093570a463412083c017082e083c29c85990dda133c07b8fb501e228f40758a8281e3039c0748bf08157195422e404d9bae42a400b832b0ea2105c107804b0a42205c40f8801213e4de4026830304c2219c0558107151a2a2c1d08a23126224cc9ed81b70d52038485c8a8301e21b4c1d583891149041e181826126f220043d18299129a49e411e830304c20cac498893327b61aa407090b91a321b4c47040ab84c24de485480ab151220ac30340ab86061e8c93c8d2d105608f2026c01726f242a410784170096205c40f909f0f460cac17f895324ce2fec9579317012a17ec055804d060a093c15881f115421c24387816081571e8c415936d15ad005e30780ab056a005c20b820f001e041c62a8417020e10346274107894e149418d86f104ca136489c401785a2005c25382b5020e1d3c0558417065208c4185826110ce10bc147827523261a2c3c986768463105c11885050407080c5304231902e207440f885f0f462434162831717ee4a0c5f74017856a041c0558417041e0d4c11888252326205c40e881f10be1e8c20a86e5002e433c64b4415993e2a2ca358d16846308c42828a6115160b1c51e4231902e08c4879890c86a732741a0c2cb1a550b460558417041e347c2068d04856b083c20b80ab020e0ad41688341177217541a98817103a207c42f87a3249221bc5268c5116ca499c9a68bc1100a2ba21a9c4a70a4a31545448d1502021bc407490b71012203c3d1879f069203240924341841e105c0558107056a0b44253852506820d4c26c850504ca29321a9c417102e207442f924918ae1b9486788b88683315469588ad15110b4668f8c53063614044958d211772344425792870c7e341215ac2b5020e02ac20b841f05a10cee51792df15950a3e96286d10be20a3c0eb911285a32a2428287f7103e1e8c9338bf705a210bc47f42d195121fdc40e885f0a4a23ec695887928822e4215ac20f0156105c68f81070a4a2a141688d2117723444257889105690b4654285010a4a12dc9ab853b17e6207442f886f171a21e415ad2df1631041e854820f082e02ac0258817103a217c92488270f2a207c84f87a3094e0b4419d810718660ad462a433b951a34b4650946b24ce423c165831728ea34645fd80e11a6224fc5904107a13e1e8c083886f07420ad4530890d16e62bdc13087d90612000c4944107993a2a241a982cb058a041c4a08d2b17ee2c7435488bc85a3083c20b80ab0096205c40e885f2492207c84f87a305a2293462c8c55255e206c98b886f012a2ba42fd859516c90b4620b80ab041e012c40b881f0f46207442f82d1151a34b4933823d10de2fec43c8b9285a3205c40f8417083e1e8c54488ff24ce0c141a58bf6856b0c5c1688bb30ce24a1a132d24902022472118c8ab094e19dc3728532832712dc1a040ab882e02ac0c985052152464c4128203858a28f20c9c0ab082e083c0c98203150a2a3c25386770dca1bc45458a4d058a1b1451e4203841e105c05581930406129c40b881f0f46423c93382bf01c208c45fe883d1232316a118c81f0f46423c07082bf24ce51ac16586770dc208c418582650dc61f1c485426598ae08de48c8d1684632fc417f86c30cf9080e692852505960b146908bf3104a1b14688890b116d064e1a98193150a080c5478a8d094e205c33b8067109a207c41386f10bf608bc84f8795058a29343ad8a3d0d52234c9a28a2f0462288a0c9c3530326205c40f88270f461e54a359267057e08dc5fe8c5b059634cc19d8b230462234c5ca423786a6205c4138795057e207c3d1926728d6) (ReplayFast.packedGroup 6 0xada2fac6b516f60c6461d433d88de0cf22f5c50b28c1176630f85d884eb154413a428fa4ea0a3a2eac5090d65167e284883a8b33100c36f41c791e229320e1c1c31b06071c78f41c3a036070c8234593980e4a6469e4147806605140a390108a3b296c94c8a50825f147439b82d5025e1d8a2c6c7db192d0b1e1638a988aef103c6a04565883e2afa105c6f10415148620f8d528503027414044ff85fa2aac9fb44db9da611dc77044d387ce1a22175c2eb035a0aac8114183836a1e6c30a8182899b0e4483344c38e760a4a25dd08520da11dc7f34175905e05d224fd323052502662e781ad0bb20262114c1bd0451124e0b2947080e7060403e807288d710b428c84db079e12ea181cdd704de0054181862888c30b2c3ac444f8c3e1a4a222c81319bd1106119919e887f408c02c43e5a206124a1e6c50309fe34fa131d4450099052618593ee802b052400a84d883e3103c5cb41498292113c00a843e82df103c5184149802a50bc01dc40f16e900560a481fd007600544158149285e098a00ac03b009a14dc0a481f11bae00542ae82c1081e301c604948f02de106c4098bde83e3052401d85370a7220b40a180158a7207c42ae80150a42129c16092df081e2b62160c40f147d00ee448803b0292065c292840f05810c7e52492df15c50b0651f8ad910b6301a01dc149007607f620f8460831f06ac476916082df103c5ff403ba85e05241318565285e0524131803b288a005a084c1a511da31d2034c41b021100eea17814904c60c8c29c803b002a14842538069088a140c29d881f213e111428180170a724d7412a85e305de23b4910816f007201fc01b803d0eb61d7435485fb0e8e0fdc266416f8bc611048c28561078a0422034c03b029250bc131816f04aa178c034818f0102453c43d869118ea16dc0d2416f829250bc13182550bc620640d281fd0f9605ba0c7c5e304aa11040d5918518ea48842b0914f021105d675881131d4904262078bde807704240fc81cf000e50bc0a4826304aa178c160807f00761c440ba85590a9a4fc45c7818e858309542208041123d0426084820f285e0524131832326ba09542f1806905b6359c160831f01010426107942f0292098c19188d107a214d409f8109039e4d7412a82dd01260b04904831f89862332160c5e304aa11040d592d727e24432131c40f17a1058e27a826281df03bca3441498292058c6eb42638a32134c2354163809a484429b855d02c61d44057844f05824c942f992b3224e058c20f8262858324dc2fa831e84c7103c26a8d531a76523c6aa4163a85601340ff853707ca02bc19893a3079a4d043708d3906061d4446b93250bea17cc176826305821b2c89a81632726466444242c18a7200548008521094e127c08082c125be1634579449f8a42129c40b881d100e127c2078a9125be2c92256c935195510362078c348583295c2068a4e84a7193c461422da4de094a105c6e514b105260a4942f045a082c139c04d288a1352105c20b04e50ade3218cae841701341168735104a3604105800f063a103c6558ca50dca13fc89c420b904a22446c0840f063a14946558af9194a06c411984ff095a5094495881d0dc230d43e4832904c2073c08580b104160ada116c22d081e298a139c40f195d08b613984a10582103c026830306464d7411684af096a15d44648a708583103c250830306464d7402584a7045b1494160822c84e712841398577009509ce207870515362a64281892b284a09cc5274577881e0c742bb88170a062a6a2bbc81d10be4a0454c42c1903a217c129c86f152d08b620f89090a7506ce20f8ac082971ba46414149881e005ca17859904a614940a48623288a1cd49628d8125be224457c414984a60f5429c8149094e224400a81b303620bf418e85250e9a19ac28292e1013608cc2ff87a10f4e1e8c2c9814b10be1f1440f877311fa072c2cf86990c8e15dc3c288390c1a4f3c392822c83672cbc25784b50bfa2c920a4c31d0cd6141494394250c8e193444885250a0a14ec40f909f0f464b7c26783010eb61a5429285050a76207c84f92870e9a049c18080670eb605240d94253995e51146ae82c1094e094a160d4451aba14e4448801516624f3c354841b19c6204c6a0948f1ab61784261874684a70c0c29087f725be207c5988253058116662ea85990bd612bc412860e8bd70c7428292870bf217aa2ccc5d50a7216642fc84af094e12d400a86070c1f107c69d4607883e35544098cdc8bf3149496f45998baa14e42fc84af094e12d444880150b322cbc2fec813160d17e618e8505250e17ae32088911655175620f8d568b33107c59b458d810a2bb225dc36106be12ea2bacaa3081a2a42299cd250dd2316a280d07d0e5641d204bc6a7012d13ce0818f5489bb13243c044d9883e103c5ce44d5883e103c54b44cf965e4b8454d44a1881e2a7224cc40f1741119e2078a9a88c3103c602445d881e3552222c40f181110fe2078b58845b1a5c0a585250eea22dc326822c88571c3c38481ad085510be288946288570fcc89a835f10ed10a6a0b841787320e941d38ec6882b011c1b343a1a75a4eda1c3c0d522f90d4e2d9805885ff001c079420381d2142ca21414f8a52252a04bc203061602bc17f8655012d02ae2fc80ab029d0d0e21684da867709d402c432b87a2))) (q (q (ReplayFast.packedGroup 6 0x2174126840f262e17ec8a78cd6809308b403180a3009a054c0b1849d00921f3c207860e82c70054253804b08ba12bc25a82c5081e33840b0cd3f195a09341d14153809a028c1168063094e012c26a8153096a103c5384153893a0054257815306ae4f1c0e986c70d720bac1f64153881e2a42079c22d00c600ac02684a102a61f3c253804b0c9e204c207889a814b381c1e040a3845a018c051804d096e129c02583510506204c207841b19bd028e051840f0325028e01588ae80c70584292820902c2149403180a5014600546eb88f70a060bec033853b0bf6207c84f875b0d52058c448804b009a10b428c8189097a484ca058463230a011c0798019014e062c18d91390dc22fd20c5ca1d0492070a0c4c52511ee140c29d881f213e1f9415d8a5882c70294051816111ee140c292853b103a217c924860c82c3018c05280a3005605840a986d9009619b410741618056062a051c063014a028c0b086d904b50586282816302c200ac36c804b041e204c3bb841b19fd058e282815302c314940f8415380561932051c0a500c6028c0b0815304b505866eb82490029054e6eb81b301460bec03180a50312140c292853b103e427c01580170a321d6c354881d100e217c2928015064e05fc0e686330dc203f460a876f08f618f4211822508c606f42648153031d028e0d98503014a375c0c485250a76207442f80150c66028c085804a814711bc0d9850300c602946eb81890a4a14ec40f909f0fca0bec03385fb103a028c0158017002a1d6c35488210f3a217c29c863301fa05840b18a7a814700ac00b80a3002906ce05281b3002a234c2b241b3814a164a0c4c02b158e06240d98ac484b7202c02541b38056005446981b2814721a405141898a3e148c20640a58312149410482731bad018e0318525041208b480080630a4a14ec40f909f014a0aec28e40a5845a400403185250a76207c3d192f100c614941168015058a0294025825b14ca2a9c28f8575154a09343c3425b845a02940258063002a1e6416488eb158502961168063058a005412d82c9154a234c2ba40a3864e06d4182859505da0294051826704be15e4011425ba002149429d881d100e217c00a8799084a29b431992a30399018e116825b005608242918d5d00c615da12dc02b1552018c563422d9bae0c1c3148014841314140f8c7ed0a75062e15d8a5c831301340158dd7288a18620b1d3c1277e42cc0b1416f80c6103c652416180f609ec092403b836a0c9c0f982ab048e06d419381f30c0e062c0c4833703d90056015801502c2005c01d816f0db2012c24c80630836103c2cc81f082df05840b7403b82c200ec13184d883e305840f8403b802a0b140b0803a840f2de431f8b7482c30054137802b094a1d34292831d002e103c1038323045a098c0b0849d094e12bc25a88910096002c104825b0a3210b416388630ee61b845fa84630d520d1c5388ce1279e2c1a1a3c78b289e1c1a163c02b002e1e8c84f92f1099e29c428182fb09b9096e5488cd7164a049c97882f9068e06c43d0825b18b90826253804b096a12dc015801706a2064c2228d5882c3081c116826306461294207802b002e0c7400a82c7079a107c0258535085a12f473492f5224e0f941e7903b0ff616b409a81611efe082483c441f84c60f3436c8a9b0a060bec03392870bf618f431a43cd8a4a064c9ab92df11222cb20c9ca9b03262a62163c525079a157429d422d840e12942078525002a08b445b82c7093a12dc30785211772117420f8049152d0b1e29d850509a908b640e881f10be1e8c978822c840f1294207802b002e149400a86470c86081c20d82c7094e12dc1628670858f14ec282850314c6119ca2d82c68abb207440f885f0f4649bc978855d153519c66538a631956321c46a88131959081e2928643116e0b14652820714c9190e40e881f10be1e8c93792f1058a298a252c0150056005c321875700c61294025864f094219b640986b0894300ac25044a585f6018c281802b002e129436c8817158a2aa454e881f213e102c26e8a7e8c9f00ac2bb46439bae00ac00b8643288a19362078d5c8c8f005416286fc8c8700ac30c4207840e4bc22ccc81316f915760318a908327140c2928192881b2a74015c02b081a196400a440d860600ac0fe41ff8596309a0b0d127097a0f3c90585b5235501262cc87d280570b1401580490a6e34e4206404985920b14015840f195500ae181802b02c207f2015c53700561574026402b82c200ac0ff8647009500ae01581610c8e012c8a88643050601241618a5a8093107c02446478db21352290c40f0a4101266c480491aa9190e26a80630eee106c20f8d6b102633da22ec41f08b9164e1648ac282c3058418182630cb200542c982c9081e2a622c9c659002a1b64025820f25e21eac42e86430836103c66f8d591026164a321c2c9002916c62d882b28c83366c57b40fb897a178c07d43a381321ae49e340fb8e8e1d1490f86c707460aac07d429584160a5231ac25527c509b61368c728c1b103c52741618cb24de41c98537229a02bc90885b304aa1e340b042818502071a206c2bb0819181e12390de889f176c22745ff8d7a07720b0c68f0d2619440b045fd8bf2236219ec33d198e1ba461d45f981ce03ac532425d84ba4842105c20b158a1ba452e42b784a6) (ReplayFast.packedGroup 6 0x1f7c84f8757215e14c41f08a730a121d742fd8370870f065c11682c78e3e0ade15f81ac845b0b2c53d41e386120cc405792110b6606d42e541ad835a30c40a081e2835b06b41a88c48835b06b41c98c3c835b0e1c6258c3f056e06b42088c46835b1db40f1921118861bd405785b30a2a14bc3a5886d07c206b461f849d1882149c525822d0a12109409387a10ab64aac3eb42b785ee078c1a082c7188e0e4c61e853114960f842888c41058a1ed40748bbf15ce0adc16f8b628727101c61f42c7989a0bdc163438783c605046188351189211541628bbe86a30ccc8b6434b85a613fa1a3ca5f19223224a478c9284530f4c2f98228868b0d9c809836486830c4c18b8c4c858f237461f42bd80d6381a0d9c09105d9027e163809f036509b613682ec8507049c04d81b1057909ee1d5848b004509d613d827505063b32134cd8b24da31ea0a5c6e50295064e134839b071e3f4a0bec55102f9027e04f809b03250c9e0e082c7013629ba191c5ed21da19a218dc31b10210c7e16386410136298218ec5fd0bf228e218dc3db008e4282182c2c514bd03ae0de80e701d5099e133866f0ce641fa181c11b1f150bee2e888a885d70bac1c7838520c10bae82b839b20d50b962cb859b0b3a40da16ad09105860a02167c15f058a07320e1c0e903850b1e04e809f03450b062098bc0856f1aac40a428384f60e3c76a427b84ea0e941c68ece84eb0ea41d384cc84b70ed4934401784b6005c661427388b20e1a134cfdb070a3f5a133d0870cf2420212dc017056e2dea0c4c209193a05040c44209951200ee1a0820900761134133403b9a3e09a4697831704b634b41628511037a1ed458e8273045e08d446d82371722218c01d924918a909ce16281bd062e14443da8b1d0612347c17a833525861f7c378834b18a9096e1658d2b04b60622134c2cb1a56062438f8267857e31520dcc331056106d629782e3036a06e43e0920684c7497c3568857100617aa075c1bd01d62a8a12fc3090cf5096e22a820884a7145c3af424d84c20ca418488bd27b64f6435d827f124a16ea124ccaf2502329a116ca4b28d63102112cc93190a21cc52f420f84820cd2104c2c50379081e25c89388347068c10382cb143d068e0d18a2b0a6228941048a231e32132c2058a208413101c51242078282068a0ffd2110dea02bc2d982cf072507f60a0802a83e340e47e68477207d07be2c185890d2507b61de803d06d106f60de81f1018303045fb8407180903060ff81bd148a03046148517166a2b8404d81ed182e07bc608946b0f4e1e943e288030bd61aa43b185fb25a62d7c0fe8397185507f60de8a4503de3044a3587a70f8a03046148b3515c2026c28b81ed182e1e9440185eb0d521d8c2fd92d316be185c3b382db0f42201c0ff82d5029e2f2413a82e483df06f40608c29053e07fa0f6c1bd018230a40ff81338a6213043b440c1837a05045eb81ef03fa06f438f8c2b018207b45af926f180903060de8a450a2205045eb888b03fa081c263886310d61e8c3ca813102664ae408980c1024210247f241ed83fa06f438f8c2b02822f5c18b8a450a221ed457081ed182e14a43ba863d13ed081e0f68c17037a30442848209185614a40a0820717ae29144458bc928d60c5c3d087a30f6a217c3ef8ae10eea205431e89f716bd08260fe93791792081e0de8141057e2f5a0fec1bd03fe07c60a08bd683db06f40a08bd703fe06f40f68c1102822f5c21684b925ea07be15f8bc883db06f421d814117ae291407b946b01d21eac42e9343184e13047da82bf02362f240858f8e802b00543e841e5802a1c9a0f1c0151889073600a8c8c8387005460741bd802a307a0d9c0151635068e00a8a28832f005453b4193802a2a1a0c7c0151485062e00a842083130054693416f802a33d20b1c015199d058600a8cf282bf00545f2415385fa230207dc4c508d102d60378061078901061e380b5078900363468041001903ce64280a9858a2f72020c9f70076090c020815f03de05fc3f9857f11d90106121803b036a27dc0bf832700820aac0f980a903ca504a05cc0b914de102c54040b98826101c53840a98d1a02e405440b5898a472a054c243007607bc0af89f700820aac134890080831884578403b8d1a00ec0f1824302fe30940d1403b8d1a021c12181b5016a00ec0f68041015100ee310803a816b090c4fb868d02fe06d40438861117e462498e834502be1fcc2bf81a6814741e47b2907c810b1d4c3aa805880ef0cbc903406780ce24f465f40698852105c1d4839d20b5019e120823b16a1018ea25875a809b005403b40498c0a180c57b402b802a02d200bc253040d00561818049002a01346eb824d0146149407980fb002e103c96f9313096e17ec603914f00d1005e07d8dd70666019c30480f301461494042802b002e018c0248adb1026054a033c0f30146149407d80850056005c18080630092129c3fb92df00ce207c56d85fb0f464abc04a93bf02a7106c56a40fb814614940318dd70666013402480150056005c131831f095e129c25a84b7081e012c5f58161185903ce02482c081470124015819680c7375c02688cf002901360fe8049845a018c00a80a30e4203cc026815302c6129c448804b009205bc409840f08362c1c31580fb0ce105be3e78015096a4bc416287ab02de)) (q (ReplayFast.packedGroup 6 0xbd4013831702be0ccc583934d25ba026c66b84d7025a1dcc07086e10386003c372829f00d9070e2989127085a12e43df83d122160d841094193862e33842178b0682df035c59a831701521f7442f92830fbe427c3d18ce1255e515c98b90a7012a03842fd86a925ee05ba054c2f5062e083a01dc0d702c6064c28883170a1a02a401d4193862e11e4669416f858a2f7a0b1c15f02de0586165806c82bf0ccc02682ce8283057c84181412115057e0af87230e5e41f20afd0850e4a41d20a0c72920f501b60368cff0282324406b82f502be33dc46e8cde82bf035c0368cff0282324418b815f161e058c3da415f83260504648806d19fe058493a8cfd02be2e0c1d18cde82bf050464882df02bd064e06b806d19fe0504648831719a203cc4248845170608ec1968183161d058e288850b19fa3394412815f858a2fa2036c06d19ee104466f406d82c221645c18141192208d418a8331242202bc06b8cdf0c7a16cc17a80b7102a1f743ef87c90f461104108946b161e06bc6728881058a01b45f4414182820582079c2f526761e8c3ef831708f2007440a82bf035a0b140af80c116aa2b5493a800c81531eac42e87a30fbe0c5c0798cd32572429c98b801d045e1aa42fd8b05268a02a2079c16302de0b2c668403b862e0bd49f6930302c6025411680f324ea00ec0c9833481e74fb40e187df0f2a079c43580f283cf14ac66440f399a64a7407993551995070e66992b9045e08dc05440f399a6058c18b8333213e20dc853800f0d521bc494081ad19a222f407941938fbe1e8c06b93ed0a2e4c0c116819309ee33520c9c7df0f46035c9f69303045a49d4104803b05ea4264664403b8482027401d418f990a322c9a48c86830f00540a08187191e1064642418788aa05bc0cb82c517d905be19982c502870a7c22a8be1179a035c00a8455037a51ac3d0885f0cba2f7a095c0d7025633c40b781431a0211545f6818f19d2128c48986a906ea061a0c7c16f08aa2fb45dc8187858a32520a1c16f0286050464a4181894603a4a4a9468828704ac28882c517da06041a087b502862c4a0c0c2c517da009c288824d16264da48498cfb11a62e1a0a1c027057e09340d6412b99fe04ac1658c94825705040b740f189d251e204fc52d11c501e61bc85590aae0dec008801310a9005601585171eb2027c0a180150056131c26580790bc61a242fd8133051e184c125927508aa145c0ff812b01e206b415d82bf179904ae09582c50bf104ae09582bf0ef103c6007807b015a03dc24e81e722960604354873701e2061c3de888f1695061e0c3819b031e04ac14082711de5063e080829b1f19061e7518e871d2a0a84140418190621cfa04fc0790c46027a0a1c02b098e132c03c83631e5651dc70440158bc600540c086230c4a1b1410680f70652050430e861104fe17ec27787450e7e127426584c10d521adc00781dd11a6061c157825901e302b40c7814305ea0b140c98ad701e223bc5ab809b1b5e0a0a0c9c41316aa224c56a41438286244c64484131931063e06b818f082629820c7c2c5082628f20a1cbcd08262f3a00ac1810c4a188c36281431772005204fc09f0d11060603c8370813f17342eb80790cb64fbc35b82dd087d005600a80f7015a027c781407980f200aa00ac0150386063a0b9c3a1272101e628b8f5900f21a0439d8e0880f301e426384cb0cb6382479586830c22187422a80f706ea04cc4a3828502e606042b087bd0326003c08082c10172039c0f3c1e71f560e147d241e7871e079a0c0c4cb00f238243418133050a187415586570c22251c28b876705b2131c32d845501ee0dd493a874f03f6095c0848ff303020a1c6be810f0a6208a422d892c850f3e140638f4c850b01e4704861d0c22145c3b382d905b61a0c22a9275021216dc1ca83250cd1095e0d68101001d04ae5a98a3715a62f044498bbc80f3131c265813324ea115428b86c10d6e1cdc90a82850d0603dc96090f705b60b6403c800f025606548b882af05d61ef412b88a307e5095e05c819308ee040416080e71f56079e1cd8fa2825715848c2812a80f3145c341849d24ea01e48c291b502571f8c1b1804307ea17cc12b40798a2e1a0c87b82ef242a49d403c908d07e6079c1439393241206a203cc1fb01ae4b0407b9275001e08b4056812d1dfe3c0477d8efd1df21e9423b812b0f3a01e409242858d6e1b0493a8455121e1a4c0f38108845b0c9c9804197858e1c7c0d6814d08aa0aec5e640d781ae29f40cb822d14f61154142420d898e0832116c197028208b2142c141060908b61658a5e81af035c52f8141032d035e1c3822d14fe035c18991510359035e1168a7f070e035c516882d06a229ea06bc22d14fe065c1c38757215e216496a8a7914f6090428683350b3e29bc3ef8a73213e0e1c0cb84b90a5a0a140d6842d0a2a216453c832f0ea213ec1e8846b07b6442c35480d722d20ae43028a3b215a28821a8c387062a08d42cf8a73045a29fc24d8350845b0adc1c38393045a28b21c9c3a314e108b6475822c870f02e41cb8a7907260e1c53f833314e20e8c51682df060b0c1451d43a3905249ba1cbc38714fe1d5c857839687270e1c53f8757215e0e4c53c839791ba29c21c9c197070e29fc53a81a3109629bc11d92c30dca29ec18b852921561f7442f87750c7a) (q (ReplayFast.packedGroup 6 0xe1400e41c3875200720dcc3a5003900061c780008183094406041b1865209ea05fc38f017d06b6a1085f481bb123406e41978b0607b2026c2530099064e158804c824f049c3b5418f8a0e0f5a0c5c82d11bd061e042845a82df021427c4169a4d250b4034416380260bfa0a6c00f029a012a0b0c3990039050e258801c8263003c95e804a80f717dc27d407180f6007200dc5bd00e2006a034c06907920072097cd6b01d22af2095c1bd05920b1465f41278a2e0132080c36f003900060c581e50ffe000499840e78816007206bc1ef06d502ce25584a3196902a62e79106811335f444780a680df0f1c13a801c80db01bc703406389f6023c09f405b878a158400e403b88fe137c23e401d803a07f401d8c950662018c64591510456016a031c06303fa00742038c8680c700740fe808900c60d1c00e81fd190a0224036846f00c6324c01d8c95039a035c0548c8f0eee4da45e681e315e902a600e81fd00763254198806d190e11bc0e68859242202bc5b885b30ca202dc1648bcd01522bd418485cb22da0b9c18488e102ba4382054c01d03fa00ec64a81cd015e194431e885916e2484406b806319261444180809b046606c496e92b109fe1e9c18c85fb0f8a06b40e588e10e120bec0aa851a811300740fe8c870a4e035c0318c930602073401d8c950a5e1c7c0d6810124221b8407788f31911018e00e81fd039a00ec64a8063179a065c164806c80c700740fe81cd007606e464a403b807600740fe81cd190e3c74059403b803a07f40738bcd0076049c0fe801d01122bd40e6803b0972322c29484c700da039c5e680630d52144c06b848926264db40138c850bf61e8442f85312502491c87281ad09e604ac27d83d1025e0fcc22c80a8825f449455b412b88a22102054c3f708860d844a1408983fa00740e6803b0972322c29484c700da039c5e68027015207f400e81cd01ae022493a8c930a220c040738bcd00c61aa40984089803a07f40738bcd00c61aa406b812b15ea022464983010a2204bc098c8630f46427c09892af262e038404a85fb25ed04be0fe801d02562bd40e6803b0972322c263806d004e14a40738bcd01534a0492380a921c902260fe801d011104ae0fe801d0076323c0738bcd01ae4da4093c8251925039e03186a9003a07f40e6803b01ae049c26384b900da322c35780e70dca324c945830d15ea054c3d0885f190e101c642865b219e323a093c1fd003a0734298801d03fa0734916803a816700740fe84071909018e00e81fd00c6324c044c08900da00ec4128160811300740fe81cd053e00ea031c08900c600ec00e81fd0e860732031c0b3011200740fe81cd0076144c06b802700c6322c296842d279e0fec57a80e103864284232836108a616fc1e88373042649ea031c0d703fa429c428885f004e01b42888301003a018ca2081ad16e24f3c3bb812b15e902ce01d81fd003a073406b84c700da0fec9e7877722da038457a84e11799022600e81fd267e514406b403b81ae07f400e80b319260c04044803b191614a40e6853119121d3409394690f563c640c740b383fa00740e685e7011307f400e803b1916035c64481cd093a14fc2688089030e050c59a82f90576244ca2e8af5035a1aa43d3809b065204bc3b1928b0f8a17ec16d888d27ce2dc2044c0d703fa007464481cd01d200ec268853f093a322c21285290a161d340938c9306024d543d087a70f4a201c3eb87c51006053c1e585eb0baa11240d686a9179a0d3405988bd191e2bd404d8163190a0fc41f792b50bf60d3c053888d0e7e00640448b710d0e21c4300416383fa007401d8c8b1912035c9aa849d0a52142c3a683d68167035c0fe801d191203a401d8c8b11060fec9b48bcd0d5222f457a403b803a07f4059806d007605861648bcc807707f400e803b039a02cc0368161058606b20b0c517061643dc3a783290216219c2f881eb0e264082099d0f901ed02ce01d81fd003a04cc0e6403b83fa007401d8af5192602cc0b0806c816700740fe80b3190a0ce40e6403b81ae07f400e8c93060232240e6816100da058c07494690f5621743e78543179a17ec19c801d03fa089401d8c8e82c707f400e8b711926035c1808c8928d21e8442f926f190d05860fe801d1912523c06b415f9b0a0502096c8bf146904ae3ec8bcc81e710b4318401d82c2057c163801d02be04ac29684c11e3233542038ce2818314bc11e40b38912035a01dd359086605a200ec0c100760074583403b81e602cc060803b062e14ac3b9801d10c621ac586909f0f2a4ae406b822f262e17eca3d816081e71b8405980c1003a2c1c1d18ac9057e0b140d6876515a900760598317003a1f7c3d1936d01ad02ce0b180c1217a0c5c0af8333162208ec059806d066a1f743ef885f0f464a040078ce10a560afc94e81ad0dc2042c3df8ce7269a035a059c2b702c600ec67c80c11622057c29880d701e61e843e4823b11a62e140d880b319c103ce0af92fb269a334c1f08ce68183035c0b180c101e6334c1628beb007633e44248b85065a060a079c2c502c603045f5803b19f20b7c8578b85102a1f7442f926f19c1030606b82b701820b141288405059601b42f1812d01e62f72096c6270d250306162803b080a0302054c7d9035900ee18b803b01ae02a43ee87df10be1e8c941816f0326) (ReplayFast.packedGroup 6 0x41b2152c2a51b4607fc6ce42a58386082471d42a3854a070c15c42a1869e08ca13cc2a304f207ac76c427983ce0a8a0e2d05903ce418a0a5c3dd038904660a5811880ef120c06e8076827b20fc1b88279068a00240039117027a15341b184530635007e391801e84f30aec3c4427186f60de42a6827083830eec027415780ca00f4150402d9f420db40d0819503363e5c7cd81e3081616a47d891b5007a45847db8f8b0af609e480787b90f5e40940ab802d0382228c77e440b8816079c0ff8fa288173eac0e68fa4854741b40e18ed283230a8c3bd819085671184256419185460644159401f8d2a007a204cf31039a3cda1fdd07503fe417a03bd0d9270a01dc8f24367839a3f62099c32702650a8647382a0854b3aa40ff8eac84570d9441f8027085a0dc41a984fb054a0d9c20a800704550d9688c8363009e0d942a6932f00dd0fb61b8835311410ebe1f683ae87ef0c941fac347068107ee0fd83f51d8a073476643f583d6082482843f1997e06244228abc87df029c056808b07490fb60dc81e302c2414a1f0caff013629a21efcf410e663d0a1edc09526ca42420d4c165006e06a2115c3530456002430543d7882206221e6cd0b1ab2354c52a8a98853f0a7c27143cb9a7a2cb454c887519550f2619290c8878b0f141e3c1890822325a1e2c419080e32a2079c37101e50ef62c390fe81e70d4c07943af811e41440f3905a811f07340ff90668057023c0154207840e00aa150c2a100550ea687d802a847708ec015427584ea00aa118c2310055094e129802a849b093401543a78b2200aa115c22b005507d60fa802a8037006c0154339867200aa1d2cf1b00550e86945802a829b053401540c1818200aa078c0f100550d161a2802a873f15b4015431b863600aa04fc09f00550e76479802a836b06d4015439b8ed200aa07dc0fb00550106020802a80ef01dc01541bf837e00aa1ccc76100550e5e406802a872b111c0154393906e00aa145c28b00550e46436802a871f1b34015438d87b600aa1c3c5c300550dd61ba802a870b3c640154383a4ea00aa1bfd18d00550dce87e802a86e314b4015436f897200aa1b4c4c700550d86262802a86b313040154355897e00aa1a9c51300550d46265802a869f14bc01543478a6200aa1a0c54100550cbe29f802a864f145c01543258a2a00aa18cc53d0055048e440802a823f00ac28a85ab23d2423433141199b1a1bc463f4115a876048ca4b41118222046408a8eb08233047c08c8f8e860b01947034301806a3ff217fd179284d0bee37c89f8849f176c12742f98b1201a211bc6d3046d023e047808721f90bce2c487ea85d7329459a840719310b9e21284a30ab50b7e03885b10bd107ee0fd81e302c23b0a038c03721b9004600880711da500460088faf02263f74030916124123cec01e905903fe032c83681a12089004601c920f087a00447be91f901863cea11ed39b241d064e198819280bb017411e406b80d6016a0d9c05b03520d648e5407b836601ea16ec7510a6e13ea163cf1302363cf20acc20d02b10a5e1648a3884d30f7c0e2c1c905b5007e2d3801e806f0b1c2ed85df006e056600e8188806f160c2ef854d006e05648f380711d95056601b85830bbe056482081a1055d056601b85df058e176c073857f0b060fcc2c280c7019a41940ac8b2b038a3acc8018f5c82b30b1c2ed822f0bba15fc2c185df01ce354c1f980950b02431c54b8d55255e1eac42e90c50f0606f201bc5dd0afe160c2ed82c70bbe039c6a983f30b0a16042a6856b0412073401b80c704d2056416e91e720dd09a680b91e7052e3a420acc09507aa00d40e2815916561ecc86387ef152e35541aa93dd249d00de2ef81cd041217742bf85830bb60b1c0738d5307e60f542c285810a9a15ac1348037200e068475a42698412039c01591e706f2443c88283db1a7609a416481bc84d3049c98694531aaa318c3568ebb053a3aba01bc035006e06841348279204a06f43d981270fde35543568354806f410c75f8199006e45848158fcf04f20a740de8c63261a514a16ec2091db50b6e4628af6859f1b9429942c78bbe0832160c691057a016a15dc41508be0a962a682a50022445a15cc2091fad0ade354804c8563092465542af855e07340f58eca855f3b4c10490588557472c1d781a8836706cc27d426984d241540f58ec884d30824134426584ca18b2131cafb15fa098c58042a58a9e0d7c1e9423384661df2150c3ad235e0d141bf429f85ea0bcc0d1429b8536417c1048ed6853705840fd8eca82bf446c0af9116851f04040f6803a850f1a6c36d426d861e09b2142c25101590a0e32888e084ff3bbc08d8ee483eb005442c84cb274a17843b085cf229e194c0fa921f0d920fb46014269839a3b42113c227009908c61188651118d099613482650dca31f213dc667106608a213ac0f10b21007e00f82a508d909c6003836884cb1ba41344259a93a3e54034425780c602f2129c4cb1e31093625f856c847b490c108423b8ff2054413242378d360d4a0a8c5b302a108ce491877e845b11d4786422b8a260e7a114c3830b8908961c1923284270e0c8b342118706460a107c3830b910076209801c841b107400e4209873a00720ffc39b003907ee1d3801c83db12a400e41eb872200720f3c38f0039078e1c6801c839b))))) (q (q (q (ReplayFast.packedGroup 6 0x40c201dc05506020894689803a80ab06040d1803b01ca051a01dcef503923e72002c1450076203c3c8879f024a09dc0ad87ad0f661fbc002902f206a09a479340058cce01540bb800501a248c4100820501ca034c2ce82251c720b5a0d4c2c9058a327a046c00b019e0fcc1dd8273011a033c0b9c0c3018a3a32046c0cf011a047474940cf80160d543498689069e0a2c3a880cf272602b4908825d07f222cc7e280a701ba0f22067c69303aa077c0ed838300160d5434486550ca20d3c14587510042484419891d105421a8c31d8c7300b20fe49b5886081670cbc03d400b8d2609541a7834106621a2432c80b30016454407883e5242219442b184fd07220e1c1458021048a02b40b9863b112e163c0d4838100ea4c8c09f80b103624c1c06782d507bd033e11783db019d06c60d882c3057e29aa0d8c0ad14b2071c1ef41738dba05960b2849f035102ce3498255069e0d049088391070e1a2432a828b004205cc0a693ad272209741a6837f239601bc9ce8195271e06c400c80f5052606fc11680b3063a1bec7d9422d85ce0b2c1628c12837f09540df82cb058a291a0dfc29714d5008600b85e100420d3c1c8882d037e0e740b98398842b4eb4891939080430e6400b8021068e0e741c280f125ea178410a41f5868e0e72010c021049607d2113c227045a152479b422d88e208b2113cf151e7e11cc79c418b868e094a083c1f906fe0fd2046ce8f01923b8a010c01707ea005c2f0874506a60c9444c85b910f60a1427580170bc21d141a9832511320e042dc887b073205cc27384ed004227d4171809305c20964032819b0762440c354807f04a2008c21a80f704de005412a808d002e19ac08385fb04fe062c05c80b7080e28bca0e8b9283171b9c15f818b283a2972083c08d058e041c08d8f40820f3c2c7888f0707b216740838f04811b0c7c15f82808043095400b85e111320e643a2838104b201940cd83b10b7205cc88180150e4219ac55d91f3017a04ec1289323011a09b413786c9046a089c2f68121022600847f08fc31e1e072497f4235846a0c0c7d84235841e20d487a87af046a3bcc0178f92846b00c4a0742278242044c7f18fd51e1e3f7c98d8fca842b1d143818172840f0d4c88c41ef8812078c0b08f2e831f056c88f822881d703ac07380b882df1b8410340f999561db400782b1249251041888c3521622dd205cc0f90172063c0f781fd068e325c00e8cab0876523c0b78cac83df03e40f781fd192d07be07c801d03fa32940d6c3470515063e0fe80b901f201dc64b801d002a32b4a2c87ab10ba1e8442f8347051632942f0876d0912197c3e790a715f217ec5e886a90d261a241c788bd048e18f437081ad0ee103e603b818f002e005407c801d068e0e741b28d030286178c1fd418f81720c5c19988bb003a0b2c1a3828b02de21241e582b3001a2e7a07cc0b905ea01dc00b80f1068e0a2c1a0818f09fa012c97a81ef28d21eac42e833f01f20b144259411057e197c5e186a915d617ec9b741ef857e31720c7c18f1a060afc4248c5d11a62e5a0c7c46f0bc2005c173834d0e821d120b7c74d00ee00541c1824d0736003c24e852902de325c652818f0b1905be294874d0596342c69e818f27d902e603b80b902de2a6c0fe81ef14c505be0fe8a63062e2a041a3828b1522141c0b792b90f6e470c2cf87dd0bf61aa454c885f071e178437094230d1105be5318a811096068c11782351462093c32482c5065a173c30a816f147d07be00a82cb153101e611383a880ef07bc03c8077068e07f40ac83c50596354a0f7c41900f201dc1a381fd078a22ec0acc017073501e620383d680ef01e40fe83c500ee101c54b8d551092212c15f8b9d165600346314079883201de03b81fd078901de0c48411066601dc03c937901f30afc62740798312104416583cc80ef06241e284111a1a0bdc1208d0f062e4ae43ee87df10be427c3d181890822343454093170cde1dd4294804b072651a46814061868e04fa00bc0f906b20d4403c942d002e0abc03c8077002e0d441ac80610f7a48241948199006e174c1b982fb10ed03e600b807901f20d442f1873906d207bc2d281fd06b2003ca168345022605640e68fae83df01e407c8351033e0da411e84c281f30d641a88079285a005c1574079802e0d441ac836900f2016c2d182a30226045c1b3939b06f501e61ac825b01f101de19781ef06a20d6403b8369068e01e20f7c35100ee0d6400b942d04b60a920cbc1ff1fcd01de07c835100ed05660ac847702263e8a0acc1131f4d03e61a88017038903ae073801d1a1d01de2f18158802f09c41a88369002e01dc13c9171007a10f48b0854d0a9e16240f7824b0d123f14334407786a20da42428077236a03ac9868351007a10f418c9161027d03ae00b807706a200f48b091b506d245c42c4835906a200f421e848500a63f1486b8267010206f407c949a80ef005c138835104f1005e1b4819723b605d42f18847026a0d641a88369247a223c0fe91db090a130c2c181970e720cbc18c82710ba601dc33280eb002e0b1410681bc81d703ac75081eb1f5901de1b48215067601dc979427186b20da41a8827086cf3a6c0ff8e9e868b0d1407581cd1f0d0d160758f8886370d9c7ee40eb841a03aa15dc32f09f50ae61b88355068107160e281cd03fe) (ReplayFast.packedGroup 6 0x29602183d500020ff42d09321019a1fd47e890f5033a409c7e3408780d63ac402180cf00020d3405985af018a3d5a035c04300020efc1fb404380ee00042f280f902c2010c7f240019fce01ac0928fd1010e3d5c0618f17000219e47f481e10159021e7f3806b01f204947e881951f9a167403b8c250cd63dac78b406b832e3f9c1a6806b1e2e0dcc06480cb018613c41e88eb11fa23d5c1c2819b076a017c05e8fc71fba085c05f8fcc80d7065c0678fe70ae20d3400086790cfe19cc7f48fd11fd607840358f8f006608647e691cf1fba0af41828f57018a3ac2035d393007e0d84052403f807e5004053402980be01aa000c1971fce0d3405b83d5019e0004758805b005203147ab82bd1fd6165c3804001816e0fdc05b83d51fce15c40cb83b51fba00041fe83ff1fd63d5c330805f010e0fe405e8fcd1fa207dc80f9179245502de0cb80f9016e0ed403b801d1fba0ffc08040b7832e3f9c7f281251fa21ccc0908f8f236604b436b80ad04863d5c412894504a22eec05b83cc824b03e40658f17018e04066128f5681f33ac40648f17018a3d5c8d9811d1f1d010e02181571fb2065c0d08fd100ca48240658f1680873f7418d81e723163f9a018c3bb1d620eb47ee805107723f9c1b083551c020c6402183d506b6032406280cd1e2e3d5c7e8803107d63fa433c81e507fa3fac10d8abb027610e48cc86a523a1010e1dd8eb1018a3d5c75880c91e2e010c8c440d9822a3ac40e1835501b248847e640d983860eb47ec802906c20d5401f85c11c021674197831927361b5c06c83d509f61c0470385c704cd03d62c4834709f60fa42f740eb909e17aa072c04b02c620949cd40dd86a6012c09885ff001e0dd402540d381a2040400e40d1801e511402540cf864a0ae2060c5890acd02e600b838481670f0c0fd409d86aa09d2047c0e700390236161867480ab0b3c62b86f11a6500760fe808d019e32bc00e921100aa0d3c047872105660274118842b018205b430f835f07dd0156067808f0e4202346578055000a02ca00ec08f059602346578c97000a0072059c4d122a20aca046c0b9011e07f40468149013b0b2c178408d83fa0234091809d011d02360fe808f001e033c53180b3194a0234076838317a22be4026934d0d52080a067c2cb011d02ce02a8361011e003c165802701662be40678cad104a0bc2067c08f05964db498987a10bf6217c41194410c7a2dd4125868e8167023c165872107060944656877717a203e40ae897a81570d1c1cd405580aa023c1a381fd05160e6c04ec2cb01190156047872100aa07f404e827502160aca04ec05502460dc41c28365073e023c14d872100ca48fc0af4055811e0154a1680ab07ee07ec16581fd10fa298c64b809d03dd02ae02a834706820e141034055868e015204bd0690123079c83a405586820e141a9805506ca49a41d7408f811e025c0488021002e02ac1fb8364815707d404740918042005c0484097804220b419c80ea812305a42f183ae811f023c0fe8caa811f0ccc15980911ab619645cf808f1a7a02bc3288a9924220a0c05580c1006e356459682c5091e4f346038d0b0bf608dc249408f953202446ad80af000a10ec0a1846122a20a0c1cb8d4509a200dc04782e6812302446ac82c5180e052405c409195320c5c1628c070a221ed459684050eb102366528cad291e298a041c1070a9e4834031c0050cd101762cd82291066199c91591dd03ee0a643c7405785221b72027c04f06de0fb202ac069045601ba01cc33d05ce082a018cf2906c21fa2005d0ed22821c52002c005015e1a049d383312422002c0fe834f05161d4401c838101ba305401885d90c3a1624310830f01660f02018c34f0516484401c80dd0cb206340058005015e1a0432893a70ea208c42b18d7d111e01543a080310c4e042201cc005015e1a0432a8651274e0cc4908800b03fa0d3c14586590ea204fc0fc803900b2158c35080550e820b04197938f04ad00e60578681274e0cc49088659069e1d4430e8621061e0874176826d054e0422005c005069e0a2c010800b06aa02bc90893a7012e097434083bd00ae08c42ec85890b16016c14980af0ca200e499180d9003200c202bc05d069e00140108097242202bc340865500160d5412e93a70cb21d449ce871b00ae1a8419284fb07d20f242e3805b271e02f4272405d869e00140109211015e1954328800b06aa0cc43138309066e08cc35081b70061015e1a78231228243b438e871b270901561f4836a80170d3c1a080050516002c05785690caa1a0410a403b954a32d46b68b391a2e123c5d3400b87220e1c00290ed069e0a2c1a080f10cb202bc9d386810e3a08542c5915107ca0692002c5e500160d541a7828b0cb21d449088331000a04fc1978abb03f203d495b8063017a017c0ba40058d2609440024031869e1d441e982ba800b04d40024009a1220b2c18f4005869e0a2c90880dd00160cc419782dd0d26095432c818d01fa1b84344835504ba033c0a6849d0caa19443a880210cd602341e98009010635f40489155053208c477382a90ad606cc17680750776066c02982ef000a00c47b78f6d04d23ba2018c03100763dec7bb8e051dd900ee8ee85a90f72199c3d7883302b608a413b8f50800b00c40028057007616a41ff805c807700c401d8f250296)) (q (ReplayFast.packedGroup 6 0x19a42da88b3014d00fe1a3801b065e023c145805722ba092c128803e80af0d1c00583a50c46187c1258251011e0a2c00886d5007f4e4c01f91f3068e0954008813f05c20b64194805680170944056800a813f092c128808f0bca00148a080b6813b0d1c174838a80170d1c047828b0bca19ac0058001022e02740ba8ed91d1a3b2c0998f6b0d06165c76e409d8036023c2f2866b032a0ed404e8f3b207241b47029058813b0d1c0008113005e095400780ff0016023c14585e501663cd47a18f030ae2406409986831e8d002e017824b04a2023c2f2800500220274005809f016f2d34344409f811e17940028011001649cc344409d811e00bc12a800f0166006c0008f4b08ee3cec1da81171d1900e6047800500223d2c79a820b0232151402a401b868e00bc04785e5000a00441c2839b0096027404f8719016e094412a824b016602b41138039003601a201cc347011e0e14056839b051617940028011069a38b40a0803b094600e479f40b7868e023c017809d0682179405b409f868e02741a0802f011e179404f80b78c921a4401080c10b6a4e42010c08f0bca0f043228020813f0d1c04e802f0736012c047838505161794002801104a2095412580b3015a0ca4030809f0d12002c8de81410076128c7a0409f868e0e6c025808f000a004493982bd044d02761a3839b011e0e142f280050aa215642af809d04a2092c31c86690d1102761a385590682023c01785e5013e1922017c347011e1794002801106aa033c12680f1092a02e401785510e160274128824b0c721e3c344409d868e023c1aa80f1092a00bc351870b013a0ddc12680cf0bca0014324869110f64504196806103ae3fcc0d2402f8172023c04e8377019e0d5412685e500b202dc3248691049e00bc01a40b7868e0044047809d06ee0d540788495000a1c5c05c82b90bca092c33487cd0d1207e401080b681730d1c047809d06ee0d5407884950bca0014008855f0a9e243c38b824b0f9a041c05bc02f00d102ce12a8251001102a600886230cb6052434492e30cd102960fe80110db900260088008813f0d4c10a409987620aaa04bc36f01e502461258098811b0d540e9408786a60d0a02ec32709ed013600e8d5280430d4c8914011868e02e41a3801700420e742f1801100ba1d1490e83ae802b01345e783c7002a06a2041c3270e9e10b407a838c81030c2c3a7892e80fb1ff422582b7037900c626d803080e33a0c09b81351f06031c06280c3209e3b847a594310112036c8e8406f8fd6035c8e58007113d015602a822280d705ec72c4065857202a202fc05f02e60324749405f82e63bc202ec0172232152c3a34051880e0072027c3a3003900d638e868105f1008e03f807d004500b61318b02804f15cc0c7401f803a32a200dc011076e0ec40178027006a417c032801f005a40ec00d8195070a412436b80cb1e8100b683a85710022000401691090a0100d61a983f4805f004415c8327013e033c0918377076e00040178721006a009c03b80050c961cc407b86d720f60a247a083bd030a4ffc2a98008805f00441db8001005e00d608d9074805f004406781230762009c82f80770cd6083c41a90f5005e3d0436b864a805b167414e82ff2351007e000811b0c950046016801f0002013c0d0819f03320144907806500be004482080c71ef100460e69045202e40e40088f7d0afa00d414e83d501761ee49cd90f50a8d014600f804f005a00041be81131f5e07347d4404f805a000400f81c500ca483c0898fa903fe3ee201ec08d18f60b2c61b402d809e007c01e843d0f7600040898f531f5e079c063802c809f007c01e80810f7601440279157235e004407281ed0121014600f803d0102004c028805d003e00f404087bb01ca01ac00b922880d707b404b405d864a476c1fa405182464c8a013c11b0001007e08a800100a2009c0e181ff1d96170413c801700ba134423784871dc2443c88b8ebd23aa007c76f405d82460de2013c051022a00040e185c104f216e42de85b5004e3b7475e8ee103fe19cc765805d021a3b7a02ec54d0ab2005c22b92e30daa13441b1832707520f8c240405180863b6408a8051055e476c0ba405180863b6488d942d02464e6c0ba4043822e00060008fd900ba010c028918b00620452021c0011fb2017401880f11fca01447f380711fba01bc1d3806b0cd6001400e83fd07fe3fac7ab808306ba041c125821f0b9e1a4c7e680dd0086021a041c2f30fd619242a6821b0105021e2388fee80e33f9c02e80011fb20ec47588031022203640648f1680d7014403b405d80a200047ec805d1fce070c0f381b91d623f740ab8fe480bb01440008fd91c02462c09e8eb103d63f72028c0011fb2014402e858300d63f740f181eb1fca3ac400b91db22e206648da8f8f02463f347f680d3033e01c416f8fc705263fbc13b817880d7017402880011fb2446ca168007024648f202ec05100023f647f381c303ce3ac49008fdc80a300047ec803107ed010e2d985ed02a244447f680210ade0172000c04300020d34104831b06fa3ac2021c06b1d62000404383b31fba02947f58043069a01441ff8f5701661a1410d811e80a302947f5805100860f54000834d003a047c05b8fc7204e1f9c8b18211018a16a40668f571f9a085c7e840b780020674059c0cd1fa1) (ReplayFast.packedGroup 6 0x404785e50016003405a8009026a004c1a38385064a0004047828b0bca0074036910709a6156424184fb1cfa10046e84013868e00040fe8009011e125c0448103070a0c94006828b23ae04dc09a80030bca0014459805b07de029c00e85c703b201ac04e83c902720bb4241830f0ab20a4c0cd887a801b0d1c0008135011e0a2c2f280051e5219243448251015a0e141d6801d169a01ac24183ea8017000409a800b1de20d1c0478385003a03141ff8e8d076a3cea005c347000204d4047828b00160354991805e80170d1c00180090096000409b8135011e0a2c00280110016361431d9217001a46f4324805f112a06548988038801b0d1c008808f0516000c0058d850012001490b863b00961794128824f09c21a4403780388017000409a800b04a21392005c08f0bca002c7a187311e91002e1a380030012012c0fe808f0516004401d84a31e823c0c15a811d07763a32004c347000207f409a808f0516004406782b9039e0414275800904a202b400593230046066c04981290db9002e1a3808f06aa03c40088001026a0ae406780030012027c0e7800500161c5c24883e50516179404c80688017023c1aa85e50a9a0ddc046864506fd002604782b906aa1794002864900420ddc43d400383fa0d1c0138001011e04d41c180ad07360a2c004800322aa002c0068347070602b41cd808f051619ac00c820f002620cc8b1801b0056059c01483ad018a3a22015c11d1d0900a608e8e8a803707041da8eeb02ce3cba00cc08f0bca3d0a009c033011e19ac1078571106a43d40288212801b023c2f2866b1dc63bf4107883322c6059c77d83b5018a3a1a005c3470002023c1458383004e0934004800322aa04d405685e5000a00441658f431e061cac18e84e500be3d2c185819b0e320aa41464003811e01fc00140078e9e2272001c027000204d41c180ad00bd00061a380070032023c2f2800b121e00041e986910c92006c197828b0026173c0068347011e17941968031043e0694001858b253613ec02c86a503ad004e0038abb00260e0c0154013800e023c2f2800b121e1a44002887b0b662aec0c88013005e381c00e80290095003603c81dd01ee10dc9324007868e023c145802f00360cbc00580010bca1a4400380250dfe02744878005065201141564007868e001c000808f00161794348828b001a093c037803f03fa023c2f28011034a057436e400d800e0004005808f0c9217943488005001a0c8a01fc08f0bca00fa006c347000e000404785e500161a44324828b0c3a01bc006803fa2063e6402d400d801a04ec015c00b000202b4272400d80c20d1c000808f051617940058691000e192430e806f0e9e243c00d832f005e4e2437f82c1013a01fc176912d0349001e005808f0c9217944878691000a173c0038045001a0e0c03c8108801b0d1c017808f0516006c197800b0c92000400388a7013a00142f28691121e0114006929b0056069a006c08f000a1794348890f008a088432481d70349001e005808f0bca006c0178007076a48840d54007811e0074000802f000a00440038383001a012c38c8029807e00a2018c347110d00a60478005002200bc38c800120e6023c0028011080e0152003c00b011e173c000864900360cbc008800705a200c403c81dd00521b72018c3470002023c2f2800b121e192431c858900b600ae03f861a80530d1c3a7832106ea0c1c34e869f00f5001e047802f000a0044012871880030d1c005808f0bca243c348801b065e00bc22780d1000e0db44598031003a00042e78029007e01cc19581868053023c2f28005008a00ac1dd81aa80030d1c047828b006200bc00285e500161a445a684390c9200a400e800706da0344000803f08ee00ac74183e88057023c2f2805b0056008a018c007011e002c01780d10bca1a4400e80310b66195c55d803f800211dc1ff8f8280630d1c017800706da023c005844f0bca243c00d832f000a0044042805910f610dc13584fb007e4d4c38c40078016023c2f28691005e00c42da80070026441a003c3470016023c018801b065e010c03280070c35010e005808f0bca1a442da890f00c500fe1a3808f0122002c32484970bca1a4427a83d107c6016c011892d04d6037c97581a5065a087c09f4031868e002c227808f0c921794487801b065e411401885cf007e010c0c3403f868e023c018809100164114324801b065e00fc8ae804387ce032c79d403f868e023c01880910bca22cc496861a80630d1c04785e520da000400586490c4600bc068869105160014008866b005241cc43d85b71b0a07c408690708053023c00280110061009e1a3808f0516179400280110cb605248df80a8804b0ca4030400b868e006c047800b07760eb40178255001e092c14585e5000a0044335800101fe00a40be80431da63b642cd803f23960dac75b8025008e009c752826f04fa0a1c76f403f811e179476c8ed30022001433583d503ca0ff476e8031969a49ca014c0010036023c00583bb075a00bc12a800f022e00c2005c347005e0954007824b0036023c0028011001600fc1f983730d060f44014813f0652015c38c819503360ed4029808f0bca19ac00081f10976380c2b982e504f500a604785e5005202f202bc03f0276017a01fc00b0496094404785e5000a00fc1e7808b09a6))) (q (q (ReplayFast.packedGroup 5 0x154656400d81ce062c02b40018002002602b8005802e0fda000c1fd0002013454c824105ea0014004800d165a0b1460381931ab60c5c27183cb0fbe1b443d18153041a03841ab80fa801300140008a9905ea01341208009066a1f7c3d1946b1a7a00646ac8797086100660008a99058a0afc603840518c900260008317062a0c4c6ad8b9f18ca1d443ec8430800b000454c804d1a16016423c884901420c5c5cf8b2d000a356a000c1fd0032104401a803b062e00dc019874f0002002402d8043007a1f640274001807600dc019831705ea07f4022801d053e026c3da87dd0fbe0b14285885f0f8600840149405258a1b442fd800103a201440d780068013104400c8035007600dc01981fd009e1d3c0fe879700121f6401e4037862e144416282bf0f6a008401c8405003900d6208801900ce00cc01a8065057e101401c403580ce00cc28882f503fa011400e82c51096026c9b69313279e1ed4849802100261e843d385fb0d5200f41698035100e1f149bd885303961d949b0817f001e0554370838901fa040c1478037273e0592033c19300cb0b14010401988220062000c0010105018e000807c807b000401e40618002025a02fc00107c1016e00083f080b300041e64057800201da02ac34702b1014e00080a280a30004132404f800204aa025c34700f5011e00081b4808b0004033404380021ec2020c34725e500fe0008cc2807700046c54039800231ea01ac001177500ce0008d888063000431b402f800230da015c001196500a60008d6a804f00045bc4023800232fa010c001037900760008b5080370004534401980022af2009c001031100460008cc0801b356454c93691659002e000818904722dca004c0011ad604bc55e8cbf27862eea002c30d0729000e1b084028003023c2f280010006092c32486910b9e002403c832d026a060c0028355019e0ae40828035015a13ac3178022800b000c125800900020cb40c18005011204d42724009814a0016001808f04961794348800102fe04d408581031d5601b40dd83ab004622cc02081a6800700240058003012a000409a84e501660d1c1c28001026a023c002801100be01fc1dd837307a20eac38c829500e1000e1a3800303fa00240058095000204d4047828b000a003407484e5013609445668afb1676013c59e400d868e02540008135011e0a2c27280b3070a003402f809b00fe0eec0cd8053060245547d4400d8096000407e808f092e4c1c0c0807500bd002e1a3800b0012000409b8135011e0a2c2f2800d016a004c05688bf04a2093c08786490d2207640f481f30ace155421c801d0b8e0cbc03584fa8027) (ReplayFast.packedGroup 4 0x90411f8af8800b2cd4001c0010596000c65684110021000e008820d000200240088a550006007c19880050eee2f3c184948f1932008402382a080430d842168061010e1d44198830906a6012c0579211227a010437b823a803f0004008948f14aa000c64c83611946325c31f852b003e0e4c4319247219e05bc619401f8002002400784ab0dca014a001c0010022523c00e8003002f1044652400d819e0072002c0110032005c0028a55001a000c1064005802e00640088b03000a004c00ec20d0021005e00c8011003a005c002c031015a026c9b4800500190076000801915f6523c5814017801200649838011041a1044067802d26d232b2008c0010596000400e80170056523c008401d8032007402e803f002e00ac285802310ca1e941a49267012a00840b5801f24de009a011c0090032005c015801d00ba00fc28588030f22008c014800f007a0574186832904c2042ca29808127b605c2014c14f04be00ba011c009009d007600082cb0002002400b802b01d212cc02f83490f4a200c2858063084a003c01e804f11d2001c0e783a902fe2f1a00cc2cb0001005e00082cb035a039c00f401386c20fda006c01319422bdc53080492625001658180e3002100060fe8001000a008c2088caa800b00040fe800d14c6001400f8c9714aa)) (q (ReplayFast.packedGroup 3 0x7c1a5400b801a001c00e800f0026001400886a90016005a00ac003001a003c00e80070026001486382eb0d52002e1018348800b026c008800508222be2002c005000d0026008841117a1001e00884190032001c0058c98800f002400382db05fa0064006800f000603ac35480148017000400c8028800f00640138003061a003400782eb000e143c3d28803004617aa003c001001a003c001802705d603b43a78011179e017465185290042354407e8c33004a001c3ec80b1035e2dcc00584268053000c4128910804f000c00e83610155008e35483a0804300043728529216e03bc3c882cd258d00360068056803f) (q (ReplayFast.packedGroup 1 0x6c2088a6280070004165800100060b24004400380020074003800d000600440c980050026005400581270bf61044652850b06921e8442f8af90492) (ReplayFast.packedGroup 0 0x7f400082cb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30701 : (runProg 6 (evenMask 217) (s30701,get4 s30701 0) p30701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h64 h72 h76 h78 h79 h80 h84 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7505,(R u1 Z3 1)⟩,⟨Z1160,Z4711,Z1160,Z1160⟩,⟨(R u40 Z1987 40),(R Z5626 u103 103),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2747,(R (R Z6292 u64 64) u128 128),Z2747,Z2747⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4154 u78 78),(R (R Z7839 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,(R (R Z5157 u78 78) u103 103),Z1341,Z1341⟩,⟨Z2217,Z5706,Z2217,Z2217⟩,⟨Z2867,(R (R Z6708 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z522 12),Z4446,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1510 29),Z5461,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z5788,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3033,Z6915,Z3033,Z3033⟩⟩,⟨⟨(R u84 Z968 84),Z4575,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1817 u103 103),Z5546,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z5865,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,(R (R Z7169 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,Z7555,(R u65 Z32 65)⟩,⟨Z1194,(R Z5092 u78 78),Z1194,Z1194⟩,⟨(R u40 Z2051 40),Z5644,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2773,Z6456,Z2773,Z2773⟩⟩,⟨⟨Z267,(R Z4180 u78 78),Z267,Z267⟩,⟨(R u28 Z1370 28),(R Z5173 u78 78),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2245,Z5723,Z2245,Z2245⟩,⟨(R u113 Z2933 113),Z6760,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4475,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1581 93),Z5479,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z5804,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,Z6954,Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1034 84),Z4611,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1833,(R Z5564 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6004,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3451,(R (R Z7237 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3847,(R (R Z7651 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u8 Z1221 8),(R Z5121 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2151,Z5665,Z2151,Z2151⟩,⟨Z2796,Z6560,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z356 8),Z4354,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u28 Z1420 28),(R Z5189 u78 78),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2274,Z5748,Z2274,Z2274⟩,⟨Z2983,(R (R Z6828 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4512,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5822 u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7021 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1095,(R Z4638 u103 103),Z1095,Z1095⟩,⟨(R Z1865 u104 104),Z5589,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z6124,Z2628,Z2628⟩,⟨Z3527,Z7311,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,Z7757,(R u65 Z116 65)⟩,⟨(R u93 Z1281 93),(R Z5139 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R Z5682 u103 103),Z2182,Z2182⟩,⟨Z2835,Z6644,Z2835,Z2835⟩⟩,⟨⟨Z459,Z4408,Z459,Z459⟩,⟨(R u93 Z1489 93),Z5439,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),(R Z5766 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2999,(R (R Z6883 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u84 Z922 84),Z4543,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1756,Z5521,Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z5840,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3201,Z7088,Z3201,Z3201⟩⟩,⟨⟨Z1137,Z4668,Z1137,Z1137⟩,⟨Z1949,Z5610,Z1949,Z1949⟩,⟨Z2671,Z6212,Z2671,Z2671⟩,⟨Z3618,Z7378,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,Z7522,(R u65 Z20 65)⟩,⟨Z1167,Z4718,Z1167,Z1167⟩,⟨(R u40 Z2035 40),(R Z5630 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2752,Z6380,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4160 u78 78) u103 103),(R (R Z7848 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1352,(R Z5161 u78 78),Z1352,Z1352⟩,⟨Z2224,Z5710,Z2224,Z2224⟩,⟨(R (R Z2887 u104 104) u128 128),Z6721,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4452,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1531 93),Z5467,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z5792 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3038,Z6920,Z3038,Z3038⟩⟩,⟨⟨Z979,Z4583,Z979,Z979⟩,⟨Z1821,(R Z5551 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z5869,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,Z7179,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R (R Z7565 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1198,(R Z5097 u78 78),Z1198,Z1198⟩,⟨(R u45 Z2095 45),Z5648,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2777,Z6476,Z2777,Z2777⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4187 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1402,(R Z5177 u78 78),Z1402,Z1402⟩,⟨(R u12 Z2251 12),(R Z5728 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,Z6769,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4490,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5483 u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2394 45),Z5810,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3060,Z6975,Z3060,Z3060⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z4616,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u40 Z1837 40),Z5572,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2591 49),Z6020,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3456,(R (R Z7256 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,(R (R Z7672 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u84 Z1232 84),(R Z5125 u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2158,Z5669,Z2158,Z2158⟩,⟨Z2803,(R (R Z6568 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z4366,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5421,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨Z2282,(R Z5753 u103 103),Z2282,Z2282⟩,⟨Z2987,Z6845,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4519,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5499,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),(R Z5827 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3105,(R (R Z7035 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z1114,(R Z4644 u103 103),Z1114,Z1114⟩,⟨(R Z1870 u104 104),Z5594,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2653 u20 20),Z6148,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3536,Z7323,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R (R Z7781 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),(R Z5144 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,Z5688,Z2186,Z2186⟩,⟨(R Z2839 u103 103),(R (R Z6652 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4418,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1495 93),Z5445,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z5773,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,Z6888,Z3009,Z3009⟩⟩,⟨⟨Z926,Z4555,Z926,Z926⟩,⟨Z1762,Z5527,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z5846,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3208 u128 128),Z7093,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1141,Z4679,Z1141,Z1141⟩,⟨Z1967,Z5614,Z1967,Z1967⟩,⟨Z2675,Z6228,Z2675,Z2675⟩,⟨Z3633,(R (R Z7391 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7532,(R u65 Z24 65)⟩,⟨Z1172,Z4723,Z1172,Z1172⟩,⟨(R u40 (R u8 Z2040 8) 40),Z5634,(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨Z2762,Z6416,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z239 65),(R Z4167 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1356 u92 92),(R (R Z5165 u78 78) u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2236,Z5714,Z2236,Z2236⟩,⟨(R (R Z2891 u104 104) u128 128),Z6734,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4459,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z5796,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3044,Z6926,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4592 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u40 Z1825 40),Z5555,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2558 113),Z5942,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,Z7202,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,Z7592,(R u1 Z43 1)⟩,⟨Z1203,(R (R Z5107 u78 78) u103 103),Z1203,Z1203⟩,⟨(R u109 Z2116 109),Z5653,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,Z6488,Z2781,Z2781⟩⟩,⟨⟨Z300,Z4333,Z300,Z300⟩,⟨(R Z1409 u92 92),(R Z5181 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u12 Z2257 12),Z5732,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2962,(R (R Z6778 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z694 u16 16),Z4499,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5487 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5814,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R u28 Z3067 28),Z6994,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4624 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5576,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z6052,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,Z7272,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,Z7734,(R u1 Z92 1)⟩,⟨(R u84 Z1240 84),(R Z5131 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2164,Z5673,Z2164,Z2164⟩,⟨Z2815,Z6588,Z2815,Z2815⟩⟩,⟨⟨Z406,(R Z4390 u103 103),Z406,Z406⟩,⟨(R u29 Z1472 29),Z5426,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2292 u76 76),Z5758,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2991,Z6853,Z2991,Z2991⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4526,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5503,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R Z5831 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7047,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1119,Z4656,Z1119,Z1119⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2661 84),(R (R Z6168 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3566,(R (R Z7342 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4134 u78 78),(R (R Z7795 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u28 Z1309 28),(R (R Z5149 u78 78) u103 103),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2197,Z5697,Z2197,Z2197⟩,⟨Z2844,(R (R Z6672 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z505,Z4427,Z505,Z505⟩,⟨(R u29 Z1501 29),Z5449,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5778,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R (R Z6900 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z936,Z4562,Z936,Z936⟩,⟨Z1788,Z5532,Z1788,Z1788⟩,⟨(R u49 Z2525 49),Z5857,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3233 u64 64),(R (R Z7106 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1145,Z4687,Z1145,Z1145⟩,⟨(R Z1972 u104 104),Z5618,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2714 113),Z6256,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3641,Z7491,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7546,(R u65 Z28 65)⟩,⟨Z1181,Z4730,Z1181,Z1181⟩,⟨(R u40 (R u8 Z2046 8) 40),Z5640,(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨Z2769,Z6436,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z258 8),(R Z4174 u78 78),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1360,(R (R Z5169 u78 78) u103 103),Z1360,Z1360⟩,⟨Z2240,Z5718,Z2240,Z2240⟩,⟨(R u49 Z2908 49),Z6751,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z574 12),Z4467,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z5800,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3048,Z6946,Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1025 84),Z4599,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u40 Z1829 40),(R Z5560 u103 103),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2577 49),Z5980,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3393,Z7213,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R (R Z7604 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u8 Z1211 8),(R Z5116 u78 78),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2133,Z5660,Z2133,Z2133⟩,⟨Z2785,Z6547,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z340 79),Z4343,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 Z1414 28),(R Z5185 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2269,Z5739,Z2269,Z2269⟩,⟨Z2975,Z6809,Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4506,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u80 Z1646 80),Z5491,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2435,(R Z5818 u103 103),Z2435,Z2435⟩,⟨Z3086,Z7007,Z3086,Z3086⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4630 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z5580,Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3500,(R (R Z7282 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R (R Z7740 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1254,(R Z5135 u78 78),Z1254,Z1254⟩,⟨Z2177,Z5678,Z2177,Z2177⟩,⟨Z2822,(R (R Z6600 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),Z4402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),(R Z5435 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2298 45),(R Z5762 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2995,(R (R Z6873 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z906 u20 20),Z4534,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1750,(R Z5513 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2512 113),(R Z5835 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3180 u64 64),Z7082,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1131,Z4663,Z1131,Z1131⟩,⟨(R u40 Z1936 40),Z5605,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2666,Z6188,Z2666,Z2666⟩,⟨Z3595,(R (R Z7361 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4146 u78 78),(R (R Z7829 u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u28 Z1322 28),(R Z5153 u78 78),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2210,Z5701,Z2210,Z2210⟩,⟨(R u40 Z2852 40),Z6692,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z509 u76 76),Z4436,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5456 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z5784,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,Z6907,Z3029,Z3029⟩⟩,⟨⟨(R Z958 u20 20),Z4567,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1812 u103 103),Z5538,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z5861,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u128 128),(R (R Z7136 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1152,Z4699,Z1152,Z1152⟩,⟨(R Z1976 u104 104),Z5622,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,Z6276,Z2731,Z2731⟩,⟨Z3651,Z7498,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3710,Z7506,(R u1 Z11 1)⟩,⟨Z1161,Z4712,Z1161,Z1161⟩,⟨Z1996,(R Z5627 u103 103),Z1996,Z1996⟩,⟨Z2748,Z6352,Z2748,Z2748⟩⟩,⟨⟨Z194,(R Z4156 u78 78),(R (R Z7841 u64 64) u128 128),Z194⟩,⟨Z1343,(R Z5158 u78 78),Z1343,Z1343⟩,⟨Z2219,Z5707,Z2219,Z2219⟩,⟨Z2870,(R (R Z6712 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z550 79),Z4449,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1527 93),Z5462,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R Z5789 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3034,(R (R Z6916 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z969 84),Z4578,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,Z5548,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z5866,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3317,(R (R Z7172 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7556 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1195,(R Z5093 u78 78),Z1195,Z1195⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨Z2774,Z6460,Z2774,Z2774⟩⟩,⟨⟨Z283,(R Z4182 u78 78),Z283,Z283⟩,⟨Z1375,(R Z5174 u78 78),Z1375,Z1375⟩,⟨(R u12 Z2246 12),Z5724,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2934 113),Z6762,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4476,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5480,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2384 45),Z5805,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3054,(R (R Z6958 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z4612,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1834,Z5566,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6008,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3452,Z7248,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,Z7657,(R u65 Z68 65)⟩,⟨(R u84 Z1228 84),(R Z5122 u78 78),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2154,Z5666,Z2154,Z2154⟩,⟨Z2797,Z6564,Z2797,Z2797⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4358,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R Z5190 u78 78),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2276,Z5749,Z2276,Z2276⟩,⟨Z2984,Z6839,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4514,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5496,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z5824 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3102 u92 92),(R (R Z7026 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1107,(R Z4639 u103 103),Z1107,Z1107⟩,⟨(R Z1866 u104 104),(R Z5590 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2650 u20 20),Z6132,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3528,Z7313,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R (R Z7758 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1286 93),(R (R Z5140 u78 78) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z5683 u103 103),Z2183,Z2183⟩,⟨(R Z2836 u103 103),Z6648,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z460 12),Z4410,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1490 93),Z5441,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),(R Z5767 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3004,Z6884,Z3004,Z3004⟩⟩,⟨⟨(R u84 Z923 84),Z4546,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1759,Z5522,Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z5841,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3205 u128 128),Z7089,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1138,Z4671,Z1138,Z1138⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨(R u84 Z2672 84),Z6216,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3619,Z7379,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,Z7524,(R u65 Z21 65)⟩,⟨Z1169,Z4719,Z1169,Z1169⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z5631 u103 103),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2754,(R (R Z6400 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z227 65),(R Z4162 u78 78),(R (R Z7852 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1353,(R Z5162 u78 78),Z1353,Z1353⟩,⟨Z2225,Z5711,Z2225,Z2225⟩,⟨(R Z2888 u128 128),Z6722,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1533 93),Z5468,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),(R Z5793 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3041,Z6922,Z3041,Z3041⟩⟩,⟨⟨Z980,Z4587,Z980,Z980⟩,⟨Z1822,Z5552,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z5870,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,Z7182,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,Z7569,(R u1 Z40 1)⟩,⟨Z1199,(R Z5099 u78 78),Z1199,Z1199⟩,⟨(R u45 Z2096 45),Z5649,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2778,Z6480,Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),Z4318,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,(R Z5178 u78 78),Z1406,Z1406⟩,⟨(R u12 Z2252 12),(R Z5729 u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2953,Z6770,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4492,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1592 93),(R Z5484 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2396 45),Z5811,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u28 Z3061 28),Z6979,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z4618,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1838,Z5573,Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z6024,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R (R Z7681 u64 64) u128 128),Z88⟩,⟨(R u84 Z1234 84),(R Z5128 u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2159,Z5670,Z2159,Z2159⟩,⟨Z2804,Z6576,Z2804,Z2804⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4367,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5422,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨Z2285,Z5754,Z2285,Z2285⟩,⟨Z2988,(R (R Z6847 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4522 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5500,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5828 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1116,(R Z4647 u103 103),Z1116,Z1116⟩,⟨Z1871,Z5595,Z1871,Z1871⟩,⟨(R Z2654 u20 20),Z6156,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3538,Z7325,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7785,(R u65 Z127 65)⟩,⟨(R u93 Z1299 93),(R Z5145 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,Z5694,Z2187,Z2187⟩,⟨Z2840,Z6656,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z475 12),Z4420,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1497 93),(R Z5446 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z5775,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z6891,Z3011,Z3011⟩⟩,⟨⟨Z927,Z4556,Z927,Z927⟩,⟨Z1763,Z5528,Z1763,Z1763⟩,⟨Z2522,Z5847,Z2522,Z2522⟩,⟨Z3209,(R (R Z7094 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z1142,Z4683,Z1142,Z1142⟩,⟨Z1968,Z5615,Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R (R Z6232 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3635,(R (R Z7394 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,Z7533,(R u65 Z25 65)⟩,⟨Z1173,Z4724,Z1173,Z1173⟩,⟨(R u40 (R u8 Z2043 8) 40),Z5635,(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨Z2763,Z6424,Z2763,Z2763⟩⟩,⟨⟨(R Z244 u77 77),(R Z4170 u78 78),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1357 u92 92),(R (R Z5166 u78 78) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2237,Z5715,Z2237,Z2237⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4462,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1554 29),Z5472,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z5797,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3045,Z6927,Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1019 84),Z4594,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z5557,Z1826,Z1826⟩,⟨Z2574,(R (R Z5950 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R Z7596 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u8 Z1204 8),(R Z5109 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2121 109),Z5654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,(R (R Z6492 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u8 Z303 8),(R Z4338 u103 103),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1410 u92 92),(R Z5182 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u12 Z2258 12),Z5734,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2965,Z6796,Z2965,Z2965⟩⟩,⟨⟨(R Z695 u16 16),Z4502,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z5488,Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z5815,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u28 Z3072 28),Z6996,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4625 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1852,Z5577,Z1852,Z1852⟩,⟨(R u113 Z2612 113),Z6068,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,Z7275,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,Z7735,(R u1 Z99 1)⟩,⟨Z1242,(R Z5132 u78 78),Z1242,Z1242⟩,⟨Z2170,Z5674,Z2170,Z2170⟩,⟨Z2817,Z6592,Z2817,Z2817⟩⟩,⟨⟨(R u1 Z414 1),(R Z4392 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1474 29),Z5431,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2293 u76 76),Z5759,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2992,(R (R Z6855 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4527,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z5509,Z1736,Z1736⟩,⟨(R u113 Z2509 113),(R Z5832 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7052 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1121,Z4659,Z1121,Z1121⟩,⟨(R Z1920 u103 103),Z5601,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2663 84),Z6172,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3589,Z7353,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,(R Z4138 u78 78),(R (R Z7796 u64 64) u128 128),Z139⟩,⟨(R u28 Z1311 28),(R Z5150 u78 78),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2198,Z5698,Z2198,Z2198⟩,⟨(R u40 Z2846 40),Z6676,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4430,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1502 29),Z5452,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5780,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,Z6903,Z3023,Z3023⟩⟩,⟨⟨Z953,Z4563,Z953,Z953⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z5858,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),Z7114,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1146,Z4691,Z1146,Z1146⟩,⟨(R Z1973 u104 104),Z5619,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2719 113),Z6260,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3642,Z7492,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,Z7547,(R u65 Z29 65)⟩,⟨Z1184,Z4731,Z1184,Z1184⟩,⟨(R u40 (R u8 Z2048 8) 40),Z5641,(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨Z2770,Z6440,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z261 8),(R Z4176 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u28 Z1364 28),(R (R Z5170 u78 78) u103 103),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2241,Z5719,Z2241,Z2241⟩,⟨(R u113 Z2921 113),Z6754,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4470,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1566 29),Z5476,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z5801,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3049,Z6947,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1027 84),Z4604,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u40 Z1830 40),(R Z5561 u103 103),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2578 49),Z5981,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3395,Z7221,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R (R Z7617 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u8 Z1215 8),(R Z5117 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2136,Z5662,Z2136,Z2136⟩,⟨Z2786,Z6548,Z2786,Z2786⟩⟩,⟨⟨(R u79 Z343 79),Z4345,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5186 u78 78),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2270,Z5740,Z2270,Z2270⟩,⟨Z2976,Z6815,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4507,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5492,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5819 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3092,(R (R Z7008 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4634 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z5581,Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6104,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3503,(R (R Z7291 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,Z7748,(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R Z5136 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z5679,Z2178,Z2178⟩,⟨Z2828,Z6632,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),Z4403,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z5436,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),(R Z5763 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2996,(R (R Z6877 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R Z907 u20 20),Z4538,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1751,Z5515,Z1751,Z1751⟩,⟨(R u113 Z2513 113),(R Z5836 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3181 u64 64),Z7083,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1133,Z4664,Z1133,Z1133⟩,⟨(R u40 Z1937 40),Z5606,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u84 Z2667 84),Z6196,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3613,Z7364,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4147 u78 78),(R (R Z7831 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u28 Z1323 28),(R Z5154 u78 78),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2212,Z5702,Z2212,Z2212⟩,⟨Z2853,Z6696,Z2853,Z2853⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4439 u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1507 29),Z5457,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5785,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3030,Z6908,Z3030,Z3030⟩⟩,⟨⟨(R Z959 u20 20),Z4568,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1813 u103 103),Z5541,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z5862,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3259 u128 128),Z7139,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1154,Z4700,Z1154,Z1154⟩,⟨(R u40 Z1980 40),Z5623,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2734,Z6280,Z2734,Z2734⟩,⟨Z3675,(R (R Z7500 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,Z7509,(R u1 Z18 1)⟩,⟨Z1165,Z4714,Z1165,Z1165⟩,⟨(R u40 Z2032 40),(R Z5628 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2749,Z6353,Z2749,Z2749⟩⟩,⟨⟨Z218,(R (R Z4158 u78 78) u103 103),(R (R Z7842 u64 64) u128 128),Z218⟩,⟨Z1350,(R Z5159 u78 78),Z1350,Z1350⟩,⟨Z2220,Z5708,Z2220,Z2220⟩,⟨Z2873,Z6713,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z551 79),Z4450,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1528 93),Z5464,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R Z5790 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3035,Z6918,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z970 84),Z4579,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u40 Z1819 40),Z5549,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2552 113),Z5867,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3318,Z7176,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7559,Z35⟩,⟨Z1196,(R (R Z5094 u78 78) u103 103),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z5646,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,Z6468,Z2775,Z2775⟩⟩,⟨⟨Z292,(R Z4184 u78 78),Z292,Z292⟩,⟨Z1380,(R Z5175 u78 78),Z1380,Z1380⟩,⟨Z2248,(R Z5725 u103 103),Z2248,Z2248⟩,⟨(R u113 Z2939 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4479,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1583 93),(R Z5481 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z5806,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3055,Z6961,Z3055,Z3055⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z4614,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u40 Z1835 40),Z5567,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2589 49),Z6012,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3454,Z7251,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R (R Z7659 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1229,(R Z5123 u78 78),Z1229,Z1229⟩,⟨Z2156,Z5667,Z2156,Z2156⟩,⟨Z2801,(R (R Z6565 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z4362,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z5191 u78 78),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2279,Z5750,Z2279,Z2279⟩,⟨Z2985,Z6841,Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4515,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R Z5825 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1108,(R Z4640 u103 103),Z1108,Z1108⟩,⟨(R Z1867 u104 104),Z5592,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2651 u20 20),Z6136,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3531,Z7314,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3883,(R (R Z7762 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u93 Z1287 93),(R Z5141 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R Z5684 u103 103),Z2184,Z2184⟩,⟨(R Z2837 u103 103),(R (R Z6649 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z463 12),Z4411,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1492 93),Z5443,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z5771,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3005,Z6885,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z924 84),Z4547,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1760,Z5523,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z5842,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3206 u128 128),Z7091,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1139,Z4676,Z1139,Z1139⟩,⟨Z1957,Z5612,Z1957,Z1957⟩,⟨(R u84 Z2673 84),Z6220,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3620,(R (R Z7382 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7525,(R u65 Z22 65)⟩,⟨Z1170,Z4720,Z1170,Z1170⟩,⟨(R u40 Z2038 40),Z5632,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2755,Z6404,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),(R Z4163 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u92 92),(R Z5163 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2231,Z5712,Z2231,Z2231⟩,⟨(R Z2889 u104 104),(R (R Z6730 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z558,Z4455,Z558,Z558⟩,⟨(R u93 Z1535 93),Z5469,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),(R Z5794 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,Z6923,Z3042,Z3042⟩⟩,⟨⟨Z988,Z4588,Z988,Z988⟩,⟨(R u40 Z1823 40),Z5553,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2556 113),Z5872,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,Z7186,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R (R Z7577 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1200,(R Z5105 u78 78),Z1200,Z1200⟩,⟨(R u109 Z2110 109),Z5650,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,Z6481,Z2779,Z2779⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4326,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1407 u92 92),(R Z5179 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2254,(R Z5730 u103 103),Z2254,Z2254⟩,⟨Z2958,Z6773,Z2958,Z2958⟩⟩,⟨⟨(R Z692 u16 16),Z4495,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5485 u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2409 109),Z5812,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u28 Z3062 28),(R (R Z6981 u64 64) u128 128),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z4619,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1846,Z5574,Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,Z7261,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R (R Z7684 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1236,(R Z5129 u78 78),Z1236,Z1236⟩,⟨Z2161,Z5671,Z2161,Z2161⟩,⟨Z2805,Z6580,Z2805,Z2805⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z4378,(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u29 Z1468 29),Z5424,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2290 u76 76),Z5755,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2989,Z6849,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4523 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z5829 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7037,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1117,(R Z4648 u103 103),Z1117,Z1117⟩,⟨(R u45 Z1873 45),Z5598,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2659,Z6160,Z2659,Z2659⟩,⟨Z3540,(R (R Z7331 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4130 u78 78),(R (R Z7786 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1304,(R Z5146 u78 78),Z1304,Z1304⟩,⟨Z2188,Z5695,Z2188,Z2188⟩,⟨Z2841,Z6660,Z2841,Z2841⟩⟩,⟨⟨Z478,Z4422,Z478,Z478⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5447,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2316 109),Z5776,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,Z6892,Z3012,Z3012⟩⟩,⟨⟨Z929,(R Z4559 u103 103),Z929,Z929⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z5850,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,Z7097,Z3211,Z3211⟩⟩,⟨⟨Z1143,Z4684,Z1143,Z1143⟩,⟨Z1969,Z5616,Z1969,Z1969⟩,⟨(R u113 Z2708 113),Z6244,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3637,(R (R Z7396 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7534,(R u65 Z26 65)⟩,⟨Z1175,Z4726,Z1175,Z1175⟩,⟨(R u40 Z2044 40),Z5638,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2764,Z6428,Z2764,Z2764⟩⟩,⟨⟨Z247,(R Z4171 u78 78),Z247,Z247⟩,⟨Z1358,(R (R Z5167 u78 78) u103 103),Z1358,Z1358⟩,⟨Z2238,Z5716,Z2238,Z2238⟩,⟨(R u49 Z2895 49),Z6748,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z569 12),Z4463,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1555 29),(R Z5473 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z5798,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3046,Z6930,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1021 84),Z4595,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1827,Z5558,Z1827,Z1827⟩,⟨Z2575,Z5964,Z2575,Z2575⟩,⟨Z3339,Z7206,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7600,(R u1 Z45 1)⟩,⟨(R u8 Z1209 8),(R Z5110 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2122 109),(R Z5655 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,Z6536,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z306 8),(R Z4340 u103 103),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R Z1411 u92 92),(R Z5183 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u12 Z2260 12),Z5735,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2970,Z6797,Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4503,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5489,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5816,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3080,(R (R Z7000 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4627 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z5578,Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6076,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,(R (R Z7277 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7738,(R u1 Z100 1)⟩,⟨(R u84 Z1245 84),(R Z5133 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2171,Z5676,Z2171,Z2171⟩,⟨Z2818,Z6596,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z4395,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),Z5433,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2294 u76 76),Z5760,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2993,Z6863,Z2993,Z2993⟩⟩,⟨⟨Z883,Z4530,Z883,Z883⟩,⟨Z1737,Z5511,Z1737,Z1737⟩,⟨(R u113 Z2510 113),(R Z5833 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7054,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1124,Z4660,Z1124,Z1124⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨(R u84 Z2664 84),Z6184,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3591,Z7355,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,(R Z4142 u78 78),(R (R Z7822 u64 64) u128 128),Z141⟩,⟨Z1316,(R Z5151 u78 78),Z1316,Z1316⟩,⟨Z2199,Z5699,Z2199,Z2199⟩,⟨Z2847,Z6680,Z2847,Z2847⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4433,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1503 29),Z5454,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z5782,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3026,Z6904,Z3026,Z3026⟩⟩,⟨⟨Z954,Z4564,Z954,Z954⟩,⟨Z1791,(R Z5534 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2527 49),Z5859,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1147,Z4696,Z1147,Z1147⟩,⟨(R Z1974 u104 104),Z5620,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2720 113),Z6268,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z7551 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1190,(R Z5090 u78 78),Z1190,Z1190⟩,⟨(R u40 (R u8 Z2049 8) 40),Z5642,(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨Z2771,Z6444,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z262 8),(R Z4178 u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u28 Z1368 28),(R (R Z5171 u78 78) u103 103),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2242,Z5721,Z2242,Z2242⟩,⟨(R u113 Z2927 113),Z6755,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4471,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1568 29),Z5477,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z5802,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3050,Z6950,Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1028 84),Z4607,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u40 Z1831 40),(R Z5562 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2579 49),Z5992,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3434,Z7222,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R (R Z7629 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1216,(R Z5118 u78 78),Z1216,Z1216⟩,⟨Z2145,Z5663,Z2145,Z2145⟩,⟨Z2787,Z6552,Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4350,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u28 Z1417 28),(R Z5187 u78 78),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2271,Z5741,Z2271,Z2271⟩,⟨Z2978,(R (R Z6817 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z768 79),Z4510,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5493,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2468 80),(R Z5820 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3099 u128 128),Z7017,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4635 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z5587,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6108,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,Z7307,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,Z7749,(R u1 Z104 1)⟩,⟨(R u29 Z1266 29),(R Z5137 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2179,(R Z5680 u103 103),Z2179,Z2179⟩,⟨Z2831,Z6636,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),Z4404,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z5437,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),(R Z5764 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,(R (R Z6880 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z920 84),Z4539,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1752,Z5516,Z1752,Z1752⟩,⟨(R u113 Z2514 113),(R Z5837 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3182 u64 64),Z7085,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1134,Z4666,Z1134,Z1134⟩,⟨(R u40 Z1940 40),Z5608,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u84 Z2669 84),Z6200,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3614,(R (R Z7369 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4150 u78 78),(R (R Z7832 u64 64) u128 128),(R u84 Z177 84)⟩,⟨Z1327,(R Z5155 u78 78),Z1327,Z1327⟩,⟨Z2213,Z5704,Z2213,Z2213⟩,⟨(R u40 Z2856 40),(R (R Z6700 u64 64) u128 128),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨(R u29 Z1508 29),Z5458,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z5786,Z2329,Z2329⟩,⟨Z3031,Z6911,Z3031,Z3031⟩⟩,⟨⟨(R Z960 u20 20),Z4572,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1814 u103 103),(R Z5543 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z5863,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),(R (R Z7144 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1155,Z4706,Z1155,Z1155⟩,⟨(R u40 Z1983 40),Z5624,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2736,Z6284,Z2736,Z2736⟩,⟨Z3689,Z7502,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R (R Z7511 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1166,Z4716,Z1166,Z1166⟩,⟨(R u40 (R u8 Z2034 8) 40),(R Z5629 u103 103),(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2750,Z6368,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4159 u78 78) u103 103),(R (R Z7845 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1351,(R Z5160 u78 78),Z1351,Z1351⟩,⟨Z2223,(R Z5709 u103 103),Z2223,Z2223⟩,⟨Z2879,Z6714,Z2879,Z2879⟩⟩,⟨⟨(R u79 Z555 79),Z4451,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1530 93),(R Z5465 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),(R Z5791 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3037,Z6919,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z971 84),Z4580,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1820,Z5550,Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z5868,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,Z7178,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R (R Z7560 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1197,(R Z5096 u78 78),Z1197,Z1197⟩,⟨(R u45 Z2090 45),Z5647,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2776,Z6472,Z2776,Z2776⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4186 u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1401,(R Z5176 u78 78),Z1401,Z1401⟩,⟨(R u12 Z2249 12),(R Z5726 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2942,Z6766,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4487,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R Z5482 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),Z5807,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u28 Z3056 28),Z6962,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u84 Z1038 84),Z4615,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u40 Z1836 40),Z5569,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2590 49),Z6016,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3455,Z7255,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,Z7668,(R u65 Z70 65)⟩,⟨Z1231,(R Z5124 u78 78),Z1231,Z1231⟩,⟨Z2157,Z5668,Z2157,Z2157⟩,⟨Z2802,(R (R Z6567 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4364,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u28 Z1426 28),(R Z5192 u78 78),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2280,Z5751,Z2280,Z2280⟩,⟨Z2986,Z6842,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4518,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5498,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),(R Z5826 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1111,(R Z4643 u103 103),Z1111,Z1111⟩,⟨(R Z1869 u104 104),Z5593,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2652 u20 20),Z6144,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3533,(R (R Z7319 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,Z7776,(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R Z5142 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R Z5685 u103 103),Z2185,Z2185⟩,⟨(R Z2838 u103 103),(R (R Z6651 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4414,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1493 93),Z5444,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z5772,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3006,Z6887,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z925 84),Z4551,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z5843,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3207 u128 128),Z7092,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1140,Z4677,Z1140,Z1140⟩,⟨Z1960,Z5613,Z1960,Z1960⟩,⟨(R u84 Z2674 84),Z6224,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3632,(R (R Z7387 u64 64) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R (R Z7530 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1171,Z4722,Z1171,Z1171⟩,⟨(R u40 (R u8 Z2039 8) 40),Z5633,(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨Z2757,Z6412,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z233 65),(R Z4164 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1355 u92 92),(R Z5164 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2235,Z5713,Z2235,Z2235⟩,⟨(R (R Z2890 u104 104) u128 128),Z6731,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4458,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1552 u78 78),Z5470,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2338 45),(R Z5795 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3043,Z6925,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4591 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u40 Z1824 40),Z5554,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2557 113),Z5886,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3331,(R (R Z7187 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,Z7588,(R u1 Z42 1)⟩,⟨Z1201,(R Z5106 u78 78),Z1201,Z1201⟩,⟨(R u109 Z2115 109),Z5652,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,Z6484,Z2780,Z2780⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4327,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1408 u92 92),(R Z5180 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u12 Z2255 12),(R Z5731 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2959,Z6776,Z2959,Z2959⟩⟩,⟨⟨(R Z693 u16 16),Z4498,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5486 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z5813,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3066,Z6992,Z3066,Z3066⟩⟩,⟨⟨Z1042,(R Z4623 u103 103),Z1042,Z1042⟩,⟨Z1847,Z5575,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6035,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R (R Z7264 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R Z7687 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u84 Z1238 84),(R (R Z5130 u78 78) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2162,(R Z5672 u103 103),Z2162,Z2162⟩,⟨Z2807,Z6584,Z2807,Z2807⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4384,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1470 29),Z5425,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2291 u76 76),Z5756,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2990,Z6850,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4524 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5502,Z1733,Z1733⟩,⟨(R u113 Z2507 113),(R Z5830 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7039,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1118,Z4651,Z1118,Z1118⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,Z6164,Z2660,Z2660⟩,⟨Z3564,Z7334,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4132 u78 78),(R (R Z7790 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1307,(R Z5148 u78 78),Z1307,Z1307⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨(R u40 Z2843 40),Z6668,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z495,Z4426,Z495,Z495⟩,⟨Z1500,Z5448,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5777,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3016,Z6894,Z3016,Z3016⟩⟩,⟨⟨Z934,(R Z4560 u103 103),Z934,Z934⟩,⟨Z1770,Z5531,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z5853,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),Z7102,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1144,Z4686,Z1144,Z1144⟩,⟨(R Z1971 u104 104),(R Z5617 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2713 113),Z6248,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,(R (R Z7397 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7538 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1180,Z4727,Z1180,Z1180⟩,⟨(R u40 (R u8 Z2045 8) 40),Z5639,(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨Z2768,Z6432,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z249 8),(R Z4172 u78 78),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1359 u92 92),(R (R Z5168 u78 78) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2239,(R Z5717 u103 103),Z2239,Z2239⟩,⟨(R u49 Z2902 49),Z6750,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4466,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1557 29),Z5474,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z5799,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3047,(R (R Z6931 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1022 84),Z4596,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1828,(R Z5559 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z5968,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3361,Z7209,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,Z7601,(R u65 Z62 65)⟩,⟨Z1210,(R Z5115 u78 78),Z1210,Z1210⟩,⟨(R u109 Z2128 109),Z5659,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2784,Z6544,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z310 8),Z4342,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1412,(R Z5184 u78 78),Z1412,Z1412⟩,⟨(R u12 Z2261 12),Z5736,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2973,(R (R Z6805 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4504,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u80 Z1640 80),Z5490,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5817 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3081,Z7002,Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4628 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5579,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6092,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,Z7280,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,Z7739,(R u1 Z101 1)⟩,⟨(R Z1251 u72 72),(R Z5134 u78 78),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2176,Z5677,Z2176,Z2176⟩,⟨Z2820,(R (R Z6599 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4401,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1483 29),Z5434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),(R Z5761 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2994,(R (R Z6868 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R Z905 u20 20),Z4531,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1749,Z5512,Z1749,Z1749⟩,⟨(R u113 Z2511 113),(R Z5834 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3158,(R (R Z7067 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1128,Z4662,Z1128,Z1128⟩,⟨(R u40 Z1925 40),Z5604,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2665,Z6185,Z2665,Z2665⟩,⟨Z3593,Z7356,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4143 u78 78),(R (R Z7826 u64 64) u128 128),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u28 Z1321 28),(R Z5152 u78 78),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2209,Z5700,Z2209,Z2209⟩,⟨(R u40 Z2850 40),(R (R Z6688 u64 64) u128 128),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4435,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1504 29),Z5455,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5783,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3028,Z6905,Z3028,Z3028⟩⟩,⟨⟨(R Z957 u20 20),Z4566,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z5860,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3237,Z7128,Z3237,Z3237⟩⟩,⟨⟨Z1148,Z4697,Z1148,Z1148⟩,⟨Z1975,Z5621,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6272,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3649,Z7495,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,Z7553,(R u65 Z31 65)⟩,⟨Z1193,(R Z5091 u78 78),Z1193,Z1193⟩,⟨(R u40 (R u8 Z2050 8) 40),Z5643,(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2772,(R (R Z6448 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z263 8),(R Z4179 u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u28 Z1369 28),(R Z5172 u78 78),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2243,Z5722,Z2243,Z2243⟩,⟨(R u113 Z2928 113),Z6758,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4474,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),Z5478,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,Z5803,Z2382,Z2382⟩,⟨Z3051,Z6952,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1031 84),Z4608,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1832,(R Z5563 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z5996,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3439,Z7235,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R (R Z7632 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R u8 Z1217 8),(R (R Z5119 u78 78) u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2150,(R Z5664 u103 103),Z2150,Z2150⟩,⟨Z2795,Z6556,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z354 8),Z4352,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5188 u78 78),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2273,Z5747,Z2273,Z2273⟩,⟨Z2979,Z6820,Z2979,Z2979⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4511,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2474 80),(R Z5821 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7020,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1091,(R Z4636 u103 103),Z1091,Z1091⟩,⟨Z1864,Z5588,Z1864,Z1864⟩,⟨Z2626,Z6120,Z2626,Z2626⟩,⟨Z3506,Z7308,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R (R Z7753 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u29 Z1267 29),(R Z5138 u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2180,(R Z5681 u103 103),Z2180,Z2180⟩,⟨(R Z2834 u103 103),Z6640,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z455 u77 77),Z4406,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),(R Z5765 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2998,(R (R Z6882 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u84 Z921 84),Z4542,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1755,Z5517,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z5839,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3183,Z7086,Z3183,Z3183⟩⟩,⟨⟨Z1135,Z4667,Z1135,Z1135⟩,⟨Z1943,(R Z5609 u103 103),Z1943,Z1943⟩,⟨(R u84 Z2670 84),Z6208,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3615,Z7377,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4151 u78 78),(R (R Z7836 u64 64) u128 128),(R u84 Z183 84)⟩,⟨Z1332,(R Z5156 u78 78),Z1332,Z1332⟩,⟨Z2214,Z5705,Z2214,Z2214⟩,⟨(R u40 Z2859 40),Z6704,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u12 Z521 12),Z4443,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1509 29),Z5460,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z5787,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3032,Z6912,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z967 84),Z4574,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1815,Z5545,Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z5864,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1158,Z4710,Z1158,Z1158⟩,⟨(R u40 Z1984 40),(R Z5625 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2743,Z6288,Z2743,Z2743⟩,⟨Z3690,Z7503,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30701 ok30701)
