import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s21822 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 107212048072720) (lf 155659) (lf 155659)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490495625) (lf 8707502790911056789516) (lf 13490495625) (lf 13490495625)) (lf 141303419363561)) (node (node (lf 9597722763) (lf 1080953531236483100) (lf 9597722763) (lf 9597722763)) (node (lf 1080969475564880016) (lf 9298167914032467279916) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48934106488855) (lf 9002803832771928522790) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862694456)) (node (node (lf 792713258540826760) (lf 1080969471201927232) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 466999) (lf 1130522263658627092) (lf 466999) (lf 466999)) (node (lf 16980353181) (lf 1153055660998295662) (lf 16980353181) (lf 16980353181)) (lf 3277077)) (node (node (lf 1026919682161262724) (lf 139647641436176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1564855) (lf 1130533262130511942) (lf 1564855) (lf 1564855)) (lf 7584161893) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 11678277678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 139650862661696) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124496039062568972) (lf 8707836057283482812428) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16577896691)) (node (node (lf 95118293082253) (lf 1008900885470511148) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 900818887158333492) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 8560118009296671146032) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445872513900345131196)) (node (node (lf 85771907383428) (lf 1144024269602144328) (lf 85771907383428) (lf 85771907383428)) (node (lf 516123) (lf 1130533259848810532) (lf 516123) (lf 516123)) (lf 1876163) (lf 3522861)) (node (node (lf 2617548809) (lf 9298023783451228373008) (lf 2617548809) (lf 2617548809)) (node (lf 869299194305118384) (lf 1130534364192292972) (lf 869299194305118384) (lf 869299194305118384)) (lf 68727060930637) (lf 3342691))) (node (node (node (lf 11074183301) (lf 1335380) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 16107044948) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843405) (lf 9002839851673342902292) (lf 1843405) (lf 1843405)) (lf 1135041812513980596)) (node (node (lf 9731956875) (lf 918829992434565166) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 1135017065582329928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687688) (lf 1153055656837546032) (lf 123159866687688) (lf 123159866687688)) (lf 141304359002305)) (node (node (lf 1946329101) (lf 139646433132611) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 1130504673351368752) (lf 4362575917) (lf 4362575917)) (lf 7852630117) (lf 3473723)) (node (node (lf 7046832137) (lf 95669054717996) (lf 7046832137) (lf 7046832137)) (node (lf 97926090784102505085681668) (lf 7969732104954111623176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9298240007368016167116) (lf 3539321))) (node (node (node (lf 10134610055) (lf 17046683715) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446929) (lf 7527136358968959959068) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 9002803831672416895012) (lf 1728595) (lf 1728595)) (lf 1144050111280365750)) (node (node (lf 26939175854089) (lf 1135014320561684532) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015777091751) (lf 1130533257969762312) (lf 105015777091751) (lf 105015777091751)) (node (lf 137453719142602) (lf 9076861041537218084932) (lf 137453719142602) (lf 137453719142602)) (lf 3326211)) (node (node (lf 6510092305) (lf 1144046259834699888) (lf 6510092305) (lf 6510092305)) (node (lf 12684992669) (lf 1130534360702631992) (lf 12684992669) (lf 12684992669)) (lf 7047274567) (lf 3227975)) (node (node (lf 90671650296583557193433100) (lf 112161863598126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 1153018270757289992) (lf 57729259987013) (lf 57729259987013)) (lf 16175194287) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 1134996725959720976) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 9076536751577721241612) (lf 14564270217) (lf 14564270217)) (lf 141303419363505)) (node (node (lf 909820592747806859) (lf 1144003926019784732) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 7717969971) (lf 8264961095818015064110) (lf 7717969971) (lf 7717969971)) (node (lf 103367511432038939215151126) (lf 7969822193439333613606) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1040507)) (node (node (lf 14161191059) (lf 1144021520621748288) (lf 14161191059) (lf 14161191059)) (node (lf 532537) (lf 140754333892628) (lf 532537) (lf 532537)) (lf 8523604055) (lf 3473693)) (node (node (lf 30239724199943) (lf 7379472327789397770256) (lf 30239724199943) (lf 30239724199943)) (node (lf 2089151) (lf 140754334302278) (lf 2089151) (lf 2089151)) (lf 1080992019110461640) (lf 3359067))) (node (node (node (lf 1409392645) (lf 12080144436) (lf 1409392645) (lf 1409392645)) (node (lf 105015240155279) (lf 123158724870216) (lf 105015240155279) (lf 105015240155279)) (node (lf 130305886822541) (lf 1153051256375050252) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 112710479093893) (lf 1080971124496269356) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337364) (lf 9298077846437966217268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 7969876242132420296752) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 1237015) (lf 1080976071694614604) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 140754334023716) (lf 1548467) (lf 1548467)) (lf 1892547) (lf 3457327)) (node (node (lf 7046832167) (lf 95667980976156) (lf 7046832167) (lf 7046832167)) (node (lf 1153027620231119024) (lf 1130537662861443182) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 110016382146554406048989228) (lf 3285391))) (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (node (lf 3288719377) (lf 131955757547606) (lf 3288719377) (lf 3288719377)) (node (lf 1974473) (lf 1153018271696814102) (lf 1974473) (lf 1974473)) (lf 138554908639412)) (node (node (lf 11745239183) (lf 1135002774548742190) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 1130480481410842632) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 1153049060304551992) (lf 761931) (lf 761931)) (lf 141304224686305)) (node (node (lf 120956816359564) (lf 1080981571400237142) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094074909) (lf 1130531061630828592) (lf 4094074909) (lf 4094074909)) (lf 15906709733) (lf 3408193)) (node (node (lf 7181033515) (lf 109962706092076) (lf 7181033515) (lf 7181033515)) (node (lf 1026932878649893058) (lf 1153011673687425032) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9298226494919463764140) (lf 3391869))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 13355901063) (lf 13355901063)) (node (lf 132503030849709) (lf 8855401011470265925660) (lf 132503030849709) (lf 132503030849709)) (node (lf 1089988771729391762) (lf 9002839860469435924516) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9372058511608756486326)) (node (node (lf 3288473613) (lf 1135007169977540662) (lf 3288473613) (lf 3288473613)) (node (lf 135801968418967) (lf 140754333794312) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389402717) (lf 8707908156658962727000) (lf 8389402717) (lf 8389402717)) (lf 3514795)) (node (node (lf 1351843) (lf 94567664025616) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 891820483057057819) (lf 1564735) (lf 1564735)) (lf 7986798663) (lf 3457353)) (node (node (lf 97318390292621) (lf 131953073193006) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259986953) (lf 8560172030501967134728) (lf 57729259986953) (lf 57729259986953)) (lf 17114718383) (lf 774708755769425936)))) (node (node (node (node (lf 1204359) (lf 1143993478645571600) (lf 1204359) (lf 1204359)) (node (lf 61026049810471) (lf 139650191573046) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679563) (lf 1153012773467504652) (lf 1679563) (lf 1679563)) (lf 132507057856689)) (node (node (lf 42333143965709) (lf 810742501865848876) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 8560262118987189125158) (lf 135804250415303) (lf 135804250415303)) (lf 2056427)) (node (node (lf 1220629) (lf 109964249694280) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 1130537656955863062) (lf 12886417590) (lf 12886417590)) (lf 15101305049) (lf 3309861)) (node (node (lf 127005875364007) (lf 7379481334988652527632) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 1130537661385048152) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 131957033582792) (lf 3375457))) (node (node (node (lf 4630814725) (lf 12886237248) (lf 4630814725) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 13690896460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663119) (lf 8707655914397899292686) (lf 1663119) (lf 1663119)) (lf 8389566565)) (node (node (lf 7526974222789667537028) (lf 1144008874291871788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447589) (lf 9298077853035035983936) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288983) (lf 8781623053369664536624) (lf 6510288983) (lf 6510288983)) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 1135019269370642508) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 1130512369261789222) (lf 1564843) (lf 1564843)) (lf 1925283) (lf 3424565)) (node (node (lf 3825606693) (lf 109961632350236) (lf 3825606693) (lf 3825606693)) (node (lf 614467) (lf 140754334695542) (lf 614467) (lf 614467)) (lf 139104396091621) (lf 3457393))) (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688721) (lf 138553498501216) (lf 62125695688721) (lf 62125695688721)) (node (lf 1974417) (lf 7969741127546529169444) (lf 1974417) (lf 1974417)) (lf 7986667575)) (node (node (lf 11745222791) (lf 900818886352986164) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 1130493675550572552) (lf 65424633159703) (lf 65424633159703)) (node (lf 778267) (lf 1153056756886061112) (lf 778267) (lf 778267)) (lf 1157564759124345056)) (node (node (lf 12751913102) (lf 1080987066810892384) (lf 12751913102) (lf 12751913102)) (node (lf 8389107741) (lf 1130537658700693552) (lf 8389107741) (lf 8389107741)) (lf 16443613413) (lf 3178821)) (node (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 1026932878448541828) (lf 8560036922513145774088) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826572574767) (lf 3506557))) (node (node (node (lf 9740205138888510980100) (lf 864780749122306076) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751766673) (lf 8264925065921484406828) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 9003074047650059616292) (lf 64327135043605) (lf 64327135043605)) (lf 7986815065)) (node (node (lf 9731956877) (lf 918839882200670272) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 1130531059214909452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1153052360986968152) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 3557138469) (lf 105562780467216) (lf 3557138469) (lf 3557138469)) (node (lf 4228309039) (lf 1130531062973005892) (lf 4228309039) (lf 4228309039)) (lf 15638257863) (lf 3457357)) (node (node (lf 103915728511141) (lf 105565196386356) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745161) (lf 1153030365385375752) (lf 57730333745161) (lf 57730333745161)) (lf 62129856946225) (lf 819744752043212816)))) (node (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (node (lf 91277957880799342247591950) (lf 117660629778496) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551710789) (lf 9002803818478277361676) (lf 59928551710789) (lf 59928551710789)) (lf 141303419314353)) (node (node (lf 86321394720907) (lf 900827139401121836) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579237) (lf 8855401021365870575662) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 1153051258119880742) (lf 135804116164759) (lf 135804116164759)) (lf 14020088513050675216444)) (node (node (lf 10182981059645083369476) (lf 1080973874818842696) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 1130504672546062372) (lf 499755) (lf 499755)) (lf 106994141370981130044981282) (lf 3391789)) (node (node (lf 1035927981061849222) (lf 8264961079325340647440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115557171377) (lf 1130534363923857512) (lf 106115557171377) (lf 106115557171377)) (lf 15906726059) (lf 3514795))) (node (node (node (lf 13221568645) (lf 13423370312) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715618958) (lf 138552156323916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13624729743) (lf 8707601874500905631764) (lf 13624729743) (lf 13624729743)) (lf 68727329169461)) (node (node (lf 7527046286980976582788) (lf 864786790463569966) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025301) (lf 8855446067257749012544) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385289) (lf 9003074054247129382960) (lf 5973385289) (lf 5973385289)) (lf 1153061709118554302)) (node (node (lf 14429905047) (lf 123151745450051) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 1130534359494672422) (lf 2056363) (lf 2056363)) (lf 1876069) (lf 3506487)) (node (node (lf 7046897701) (lf 123155772080156) (lf 7046897701) (lf 7046897701)) (node (lf 1663171) (lf 7969633025762309292040) (lf 1663171) (lf 1663171)) (lf 132507057627309) (lf 3252619))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446957) (lf 139654889193596) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079625) (lf 6789194542823244169252) (lf 16175079625) (lf 16175079625)) (lf 140204310323415)) (node (node (lf 9346855575561) (lf 963869282075697204) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 1130511267736879112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 1153030369411907652) (lf 2056413) (lf 2056413)) (lf 1157564758318907584)) (node (node (lf 12751913102) (lf 1144037459110920259) (lf 12751913102) (lf 12751913102)) (node (lf 16980123837) (lf 1130512370469748792) (lf 16980123837) (lf 16980123837)) (lf 16443547813) (lf 3293509)) (node (node (lf 26941055082509) (lf 98967723868206) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430052551) (lf 7969786148149640167432) (lf 14430052551) (lf 14430052551)) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 109960357789828) (lf 918820090991370268) (lf 109960357789828) (lf 109960357789828)) (node (lf 864788446912544912) (lf 9297969755648862617644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974708232082422267924) (lf 6789194543922755797030) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7852597305)) (node (node (lf 97316510998665) (lf 963877535526600768) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655861) (lf 1130531059349127182) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 1153052362329145452) (lf 16980386013) (lf 16980386013)) (lf 3260685)) (node (node (lf 125906229436549) (lf 117657408552976) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 140750642249755) (lf 12953575599) (lf 12953575599)) (lf 16577781959) (lf 3391829)) (node (node (lf 130304007577741) (lf 123157382692916) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 1153049057083326472) (lf 15638012103) (lf 15638012103)) (lf 1657386792662138928) (lf 878307490117713936))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963877532305375248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 109963377180726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906181) (lf 1153002877862707212) (lf 128107668906181) (lf 128107668906181)) (lf 16175194345)) (node (node (lf 11476770955) (lf 1080949679992627228) (lf 11476770955) (lf 11476770955)) (node (lf 1080969475564863632) (lf 8264952088618760306734) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 65426780905495) (lf 9076590809066900946982) (lf 65426780905495) (lf 65426780905495)) (lf 1693418338057388088)) (node (node (lf 1543675923) (lf 1135012670153392192) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 1130531059751780372) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232406172) (lf 1153056760509939822) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3162391)) (node (node (lf 8412526040113556504708) (lf 6420241635954756255760) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 1130534361642156102) (lf 17114325175) (lf 17114325175)) (lf 7584161865) (lf 3408215))) (node (node (node (lf 1089541) (lf 11677491246) (lf 1089541) (lf 1089541)) (node (lf 105015240155303) (lf 112163608428616) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124504285601153036) (lf 8781713105571002810380) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16443662547)) (node (node (lf 112710479126669) (lf 1008900880973979692) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864357) (lf 918833285667848244) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108004270018969750) (lf 8707691961886615994416) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9445872513900345000124)) (node (node (lf 98966516703378) (lf 112155823800355) (lf 98966516703378) (lf 98966516703378)) (node (lf 417835) (lf 1130534359360454692) (lf 417835) (lf 417835)) (lf 1876131) (lf 3359023)) (node (node (lf 7046750245) (lf 900799095949033488) (lf 7046750245) (lf 7046750245)) (node (lf 9445602264933595545776) (lf 1130537662727225452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68727060930605) (lf 3244397))) (node (node (node (lf 13221666949) (lf 688195) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365777) (lf 16912449620) (lf 26941189365777) (lf 26941189365777)) (node (lf 1974477) (lf 9003074038853966594068) (lf 1974477) (lf 1974477)) (lf 138554908754100)) (node (node (lf 9731956871) (lf 107214061338670) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 1135019264605585484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034163400) (lf 1153056756349190192) (lf 15034163400) (lf 15034163400)) (lf 141304358904033)) (node (node (lf 85837127663780156267462668) (lf 139651063988308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1130511270421233712) (lf 4362575901) (lf 4362575901)) (lf 7315693637) (lf 3522875)) (node (node (lf 7046897673) (lf 98967589650476) (lf 7046897673) (lf 7046897673)) (node (lf 97926681079912863791333380) (lf 8560027915313891016712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9298240007368016167084) (lf 3187075))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (node (lf 91882494649641645491191824) (lf 8855301932278463594524) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 1153018272636338212) (lf 5839167571) (lf 5839167571)) (lf 1144050111280234678)) (node (node (lf 3288473615) (lf 864791194952532022) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 1130534357481406472) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 8560262136579375169606) (lf 1810525) (lf 1810525)) (lf 3416479)) (node (node (lf 158333969596432) (lf 1144052854756982908) (lf 158333969596432) (lf 158333969596432)) (node (lf 16980091053) (lf 1130537659237564472) (lf 16980091053) (lf 16980091053)) (lf 7047274535) (lf 3260743)) (node (node (lf 90673421238059478307651620) (lf 11677630510) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 8560117987306438590472) (lf 40136939708425) (lf 40136939708425)) (lf 17114718443) (lf 10939924496)))) (node (node (node (node (lf 1335429) (lf 1134986279256612880) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 123157516910646) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012041) (lf 1153011673955860492) (lf 15638012041) (lf 15638012041)) (lf 16175194289)) (node (node (lf 1155085) (lf 1144000075715338268) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 8560118003799113007142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072827)) (node (node (lf 12013723795) (lf 918844280247222339) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 1130494776001740822) (lf 106115288719541) (lf 106115288719541)) (lf 1843297) (lf 3490077)) (node (node (lf 56628540203047) (lf 8264916043329066860560) (lf 56628540203047) (lf 56628540203047)) (node (lf 1581121) (lf 1130531064315183192) (lf 1581121) (lf 1581121)) (lf 131957033582820) (lf 3391835))) (node (node (node (lf 2483134469) (lf 13087703092) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 131954818023496) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1153055654421626892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16309182643)) (node (node (lf 112711552835717) (lf 1135001675037114412) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740197) (lf 9298239976024551850036) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603593) (lf 1153029268558086192) (lf 48934106603593) (lf 48934106603593)) (lf 14093884496544902529118)) (node (node (lf 1252030384766599174) (lf 1080976073842098252) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1548459) (lf 1130500274633703462) (lf 1548459) (lf 1548459)) (lf 1892515) (lf 3506479)) (node (node (lf 3825524745) (lf 98966515908636) (lf 3825524745) (lf 3825524745)) (node (lf 1153027620096901296) (lf 1130538762373087342) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 139104396091627) (lf 3375473))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (node (lf 7583703087) (lf 138552827412566) (lf 7583703087) (lf 7583703087)) (node (lf 1646737) (lf 9076861016248450646038) (lf 1646737) (lf 1646737)) (lf 2023543)) (node (node (lf 11745222795) (lf 1135002771931029550) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 1130481580922486792) (lf 31339772796967) (lf 31339772796967)) (node (lf 761883) (lf 9003074058645175894072) (lf 761883) (lf 761883)) (lf 141304224686273)) (node (node (lf 120958896808084) (lf 1135024762163740739) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389107765) (lf 1062946276330831899) (lf 8389107765) (lf 8389107765)) (lf 16443580645) (lf 3440961)) (node (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 918844288368394372) (lf 6494001586253917896712) (lf 918844288368394372) (lf 918844288368394372)) (lf 9298240007367613317292) (lf 3416479))) (node (node (node (lf 13356032135) (lf 783712101566103580) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783057) (lf 9371909845535072895004) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327403610181) (lf 8560172045895129923620) (lf 64327403610181) (lf 64327403610181)) (lf 7986913385)) (node (node (lf 3288473609) (lf 1144014371850010678) (lf 3288473609) (lf 3288473609)) (node (lf 135801968320663) (lf 1130494775330652172) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 9003074076237361938520) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 1368227) (lf 95667175669776) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 1130512371275055172) (lf 4362592311) (lf 4362592311)) (lf 6912794663) (lf 3375437)) (node (node (lf 130304007577771) (lf 138550143057966) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745221) (lf 1153029265873731592) (lf 57730333745221) (lf 57730333745221)) (lf 9372026984762366017710) (lf 878296495001272336)))) (node (node (node (node (lf 1335431) (lf 1144021517400522768) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 109964048269376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 7969786150348663422988) (lf 1925323) (lf 1925323)) (lf 17248952557)) (node (node (lf 42334217707533) (lf 819749701120606252) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 8855301942174068244526) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 8781623047872106397734) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 29139004465171) (lf 963880282359513160) (lf 29139004465171) (lf 29139004465171)) (node (lf 12886417588) (lf 140754333909014) (lf 12886417588) (lf 12886417588)) (lf 141302345474265) (lf 3309863)) (node (node (lf 819750800901554310) (lf 8264925050528321617936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 106115691389105) (lf 1130538760896692312) (lf 106115691389105) (lf 106115691389105)) (lf 131957033566408) (lf 3408225))) (node (node (node (lf 9463472261) (lf 12885450816) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 117661435084876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958087) (lf 1153018271159943182) (lf 1958087) (lf 1958087)) (lf 8389566549)) (node (node (lf 7527046280383705464964) (lf 810743601377476654) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 963875879145603136) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 1153040263674527792) (lf 5973401673) (lf 5973401673)) (lf 1153061709118619886)) (node (node (lf 14429642899) (lf 1144026466477916236) (lf 14429642899) (lf 14429642899)) (node (lf 2056383) (lf 1130522264866586662) (lf 2056383) (lf 2056383)) (lf 1990851) (lf 3359031)) (node (node (lf 3288637449) (lf 112160655638556) (lf 3288637449) (lf 3288637449)) (node (lf 680003) (lf 6493884492663606050824) (lf 680003) (lf 680003)) (lf 132507057823917) (lf 3482023))) (node (node (node (lf 4764852231) (lf 16107462768) (lf 4764852231) (lf 4764852231)) (node (lf 4362477613) (lf 139653010145376) (lf 4362477613) (lf 4362477613)) (node (lf 16174915785) (lf 8560036937906308562980) (lf 16174915785) (lf 16174915785)) (lf 69826975031351)) (node (node (lf 1171591) (lf 918833290969448500) (lf 1171591) (lf 1171591)) (node (lf 93694038668630720082395158) (lf 1130494775062216712) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608356753915930) (lf 7969885260326791331908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157564759124345024)) (node (node (lf 1228942) (lf 1080987063388209219) (lf 1228942) (lf 1228942)) (node (lf 12953559221) (lf 1130538758212337712) (lf 12953559221) (lf 12953559221)) (lf 15906676933) (lf 3195205)) (node (node (lf 8633859947400709554314) (lf 131952938975276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 9002758780282980319240) (lf 1630279) (lf 1630279)) (lf 13503521126143666995246) (lf 3539325))) (node (node (node (lf 79174032212100) (lf 864776894858919964) (lf 79174032212100) (lf 79174032212100)) (node (lf 132504104607917) (lf 8855220876281263800364) (lf 132504104607917) (lf 132504104607917)) (node (lf 102762974726248130400632900) (lf 9076861023945032040484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986815033)) (node (node (lf 97316511015049) (lf 105564055699520) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 140754333827084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 1153056759033544792) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 88255274414894044026257412) (lf 109960827043856) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 1130534361507938372) (lf 8523341879) (lf 8523341879)) (lf 15638257831) (lf 3490125)) (node (node (lf 97318390243469) (lf 112162266251316) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101532535098123534404) (lf 8560262102494514708488) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 62129856913457) (lf 878301992559493136)))) (node (node (node (node (lf 1597579) (lf 11544059948) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 123158187999296) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1153018271025725452) (lf 59928551661581) (lf 59928551661581)) (lf 16175145137)) (node (node (lf 95118293049483) (lf 918828892922937388) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339638579221) (lf 9371909855430677545006) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 1153052357631524902) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050138345532)) (node (node (lf 99516339626131) (lf 1135017065582231619) (lf 99516339626131) (lf 99516339626131)) (node (lf 499739) (lf 1130511269615927332) (lf 499739) (lf 499739)) (lf 1892581) (lf 3440941)) (node (node (lf 8486322024707295297670) (lf 7379562399781945344016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 1130537662458789992) (lf 141300197728441) (lf 141300197728441)) (lf 16040943787) (lf 3162467))) (node (node (node (lf 10000375941) (lf 13691543628) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 139651667968076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 8707655917696434176020) (lf 16040648847) (lf 16040648847)) (lf 139104664576181)) (node (node (lf 1171471) (lf 878307492130979886) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9371954901322555981888) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 9076861030542101807152) (lf 6510288969) (lf 6510288969)) (lf 1148555360443678910)) (node (node (lf 963870385950048390) (lf 138546787287107) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004373065187498) (lf 1130537658029604902) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7315726437) (lf 3522871)) (node (node (lf 7046733833) (lf 131951865233436) (lf 7046733833) (lf 7046733833)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (lf 139104127590605) (lf 3375481))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (node (lf 62125695672337) (lf 7084333436405832597532) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174882961) (lf 7969786163542802956324) (lf 16174882961) (lf 16174882961)) (lf 140204310323383)) (node (node (lf 1140973581) (lf 1008905283517022260) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 1130512367248523272) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728715) (lf 8560262135479863541828) (lf 1728715) (lf 1728715)) (lf 1157563658807279808)) (node (node (lf 4362313745) (lf 1135039058432458864) (lf 4362313745) (lf 4362313745)) (node (lf 12685058221) (lf 1130522266074546232) (lf 12685058221) (lf 12685058221)) (lf 15369543845) (lf 3342661)) (node (node (lf 59926672416805) (lf 100067235512366) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 8560081958509419560968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 109960827576454) (lf 918841536836894748) (lf 109960827576454) (lf 109960827576454)) (node (lf 1080969475564880044) (lf 8265006130714777223212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400518164) (lf 7969786164642314584102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7852466233)) (node (node (lf 9731940489) (lf 1008911880586788928) (lf 9731940489) (lf 9731940489)) (node (lf 3825655861) (lf 1130494775867523092) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 9076897092324469669996) (lf 15101304989) (lf 15101304989)) (lf 3162383)) (node (node (lf 810742502000967812) (lf 123154966773776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581247) (lf 140754334285892) (lf 1581247) (lf 1581247)) (lf 16577781927) (lf 3424597)) (node (node (lf 103915460010125) (lf 131953475846196) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 9076861008551869251592) (lf 13490512009) (lf 13490512009)) (lf 1657386792527921200) (lf 918823943845543952))))) (node (node (node (node (node (lf 1106053) (lf 1080953530431176720) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 6493992581253686394892) (lf 128106595131529) (lf 128106595131529)) (lf 132507192074417)) (node (node (lf 13624254603) (lf 1134996726765027356) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 7527091332868290822190) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1153018272770555942) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693417238545760312)) (node (node (lf 10134659219) (lf 1135012667535679552) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 1130534358286712852) (lf 4362543157) (lf 4362543157)) (lf 6510338135) (lf 3277079)) (node (node (lf 1368103) (lf 6641602564839673528336) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 1130537660177088582) (lf 1564847) (lf 1564847)) (lf 925801) (lf 3424599))) (node (node (node (lf 872488965) (lf 13087653934) (lf 872488965) (lf 872488965)) (node (lf 97318524477583) (lf 13422461000) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601103884) (lf 9003074034455920082956) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16443662515)) (node (node (lf 112711552868493) (lf 1008913530458210348) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864341) (lf 8265060178308352278580) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108003719927611542) (lf 1153022671488221232) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445872513899808129212)) (node (node (lf 98966046916740) (lf 963882476215304259) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558540946620442) (lf 1130537657895387172) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1925351) (lf 3408175)) (node (node (lf 3825606695) (lf 9371954874934276915216) (lf 3825606695) (lf 3825606695)) (node (lf 1153027620231151800) (lf 1130538762238869612) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 62129722466349) (lf 3309933))) (node (node (node (lf 13221798021) (lf 1597524) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688749) (lf 17046683732) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679505) (lf 9076861015148939018260) (lf 1679505) (lf 1679505)) (lf 134706416615604)) (node (node (lf 11745239183) (lf 1008901984982138926) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 1135024762163740756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 8707836081472738623544) (lf 778333) (lf 778333)) (lf 141304358904001)) (node (node (lf 121506572181645) (lf 1008923970718318659) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 1130512369932877872) (lf 8389140541) (lf 8389140541)) (lf 7852564549) (lf 3350935)) (node (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 8781388844198808289288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8855504637150434525356) (lf 3219847))) (node (node (node (lf 13355835527) (lf 774708756574732316) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783085) (lf 9371810766343270563868) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 8560118002699601379364) (lf 16309215443) (lf 16309215443)) (lf 1112522164304265398)) (node (node (lf 1140957193) (lf 878307492667850806) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1130537656016338952) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321749) (lf 1153040265150922822) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 303139) (lf 1144052852273938499) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 1130538758749208632) (lf 16980091037) (lf 16980091037)) (lf 7449927751) (lf 3408201)) (node (node (lf 90673421238059478307651596) (lf 117659421818926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745223) (lf 7305793433487435923464) (lf 57730333745223) (lf 57730333745223)) (lf 17114718439) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 1135014318145765392) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 131953610063926) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906121) (lf 6494001588452941152268) (lf 128107668906121) (lf 128107668906121)) (lf 141303419347177)) (node (node (lf 24740957888523) (lf 783720904101576748) (lf 24740957888523) (lf 24740957888523)) (node (lf 12148170899) (lf 7379562416274619760686) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415315) (lf 8707691956389057855526) (lf 135804250415315) (lf 135804250415315)) (lf 2089211)) (node (node (lf 14161207443) (lf 918844288233209928) (lf 14161207443) (lf 14161207443)) (node (lf 105565532897460) (lf 1130522263792844822) (lf 105565532897460) (lf 105565532897460)) (lf 6510338137) (lf 3522845)) (node (node (lf 88859811120685952352403462) (lf 8855211853688846254096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592313) (lf 1130533263338471512) (lf 4362592313) (lf 4362592313)) (lf 1080992019110461640) (lf 3440987))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 138551887888456) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663175) (lf 7969741115451901263886) (lf 1663175) (lf 1663175)) (lf 9224480056519836713138)) (node (node (lf 112711552966797) (lf 1135001672419401772) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973740181) (lf 8855401025763917086774) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 1153030368069730352) (lf 5973401685) (lf 5973401685)) (lf 14093884496544902529086)) (node (node (lf 1252047976952643590) (lf 1135019267223158860) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 2056381) (lf 1130504672680280102) (lf 2056381) (lf 2056381)) (lf 1990891) (lf 3309873)) (node (node (lf 7046897703) (lf 100066027552796) (lf 7046897703) (lf 7046897703)) (node (lf 565315) (lf 1130538762775740532) (lf 565315) (lf 565315)) (lf 132507057873069) (lf 3408241))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622097) (lf 139652339056726) (lf 35737416622097) (lf 35737416622097)) (node (lf 1974497) (lf 6494001601647080685604) (lf 1974497) (lf 1974497)) (lf 8523800663)) (node (node (lf 1171595) (lf 1144009973803499566) (lf 1171595) (lf 1171595)) (node (lf 65424767508519) (lf 1130484879457419272) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 9076861034940148318264) (lf 778323) (lf 778323)) (lf 141304224555201)) (node (node (lf 120958896808076) (lf 1144031964036055126) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094009373) (lf 1062946277337956400) (lf 4094009373) (lf 4094009373)) (lf 15638241477) (lf 3522881)) (node (node (lf 11611234443) (lf 11543412780) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 6789149491433807593480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 3441021))) (node (node (node (lf 1122313) (lf 810737553593761820) (lf 1122313) (lf 1122313)) (node (lf 132504104607919) (lf 9298167905236374257692) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972254741) (lf 8560262117887677497380) (lf 48933972254741) (lf 48933972254741)) (lf 7986913369)) (node (node (lf 79724190736521) (lf 900825483422752832) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 1130504670935449612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 9076861052532334362712) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 1400995) (lf 98965710602256) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 972885277557686299) (lf 4362592303) (lf 4362592303)) (lf 16040927463) (lf 3391821)) (node (node (lf 95119232770189) (lf 139649654702126) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 7969885227341442498568) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 783715955024183312)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (node (lf 91276186993368266130636814) (lf 112163071557696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663115) (lf 8707655913298387664908) (lf 1663115) (lf 1663115)) (lf 16175177905)) (node (node (lf 42334217805837) (lf 864785697394393132) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 8265060175009817395246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 1153049059096592422) (lf 135804250415255) (lf 135804250415255)) (lf 14020088513050675347548)) (node (node (lf 29139004465157) (lf 963880277192015939) (lf 29139004465157) (lf 29139004465157)) (node (lf 516157) (lf 1130494776941264932) (lf 516157) (lf 516157)) (lf 17248821465) (lf 3326247)) (node (node (lf 1035927981531652258) (lf 8855220860888101011472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197744825) (lf 140754334449752) (lf 141300197744825) (lf 141300197744825)) (lf 7449976939) (lf 3440993))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (node (lf 8781442908838841073806) (lf 123158993305676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1630351) (lf 8781623034677966864398) (lf 1630351) (lf 1630351)) (lf 8389566517)) (node (node (lf 7527046286980976582794) (lf 819750800632234030) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 8855401031261475225664) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 8707908134668730171440) (lf 53332287332425) (lf 53332287332425)) (lf 9445881521099734106302)) (node (node (lf 12282159239) (lf 117653516222531) (lf 12282159239) (lf 12282159239)) (node (lf 1466539) (lf 1130531060959739942) (lf 1466539) (lf 1466539)) (lf 1990819) (lf 3424567)) (node (node (lf 7046832165) (lf 10469670940) (lf 7046832165) (lf 7046832165)) (node (lf 1614019) (lf 7969624018563054534664) (lf 1614019) (lf 1614019)) (lf 139104396091597) (lf 3506545))) (node (node (node (lf 4764917767) (lf 16107044931) (lf 4764917767) (lf 4764917767)) (node (lf 3288702993) (lf 138554572243056) (lf 3288702993) (lf 3288702993)) (node (lf 16175079629) (lf 9002758795676143108132) (lf 16175079629) (lf 16175079629)) (lf 140204310421719)) (node (node (lf 1433743) (lf 98966985932852) (lf 1433743) (lf 1433743)) (node (lf 93696104730989123407855654) (lf 1130500272620437512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 8560181070686570725444) (lf 1810643) (lf 1810643)) (lf 1157564759124213952)) (node (node (lf 1556630) (lf 1135030262339436640) (lf 1556630) (lf 1556630)) (node (lf 12953559213) (lf 140754334122032) (lf 12953559213) (lf 12953559213)) (lf 15906676901) (lf 3227973)) (node (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 12027736542807803314182) (lf 1153012773199069192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 140203907735787) (lf 3359103))) (node (node (node (lf 900799099506311300) (lf 900805692213452828) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 102762089264516544363790356) (lf 1153051257985663012) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986683961)) (node (node (lf 9731956873) (lf 105558753960000) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 1130494775464869902) (lf 1515577) (lf 1515577)) (node (lf 6241755165) (lf 9076861061328427384936) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 99517413499013) (lf 112159850332176) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 1130537660042870852) (lf 8523341871) (lf 8523341871)) (lf 16577847527) (lf 3539277)) (node (node (lf 130304007577765) (lf 12080283700) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532526851584983048) (lf 8707836055084459556872) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 62129722695729) (lf 864780748316999696)))) (node (node (node (node (lf 1335443) (lf 11543273516) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 131954281152576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285601153092) (lf 8707691942095406694412) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 17248952497)) (node (node (lf 112710479093899) (lf 918841537910636588) (lf 112710479093899) (lf 112710479093899)) (node (lf 29140480991253) (lf 8855446057362144362542) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270019068102) (lf 1153055656166457382) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 114852565098911132447113276)) (node (node (lf 99516339626117) (lf 1135017070347386952) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 1130522264732368932) (lf 516147) (lf 516147)) (lf 1925349) (lf 3457325)) (node (node (lf 3288653861) (lf 8265006115321614434320) (lf 3288653861) (lf 3288653861)) (node (lf 141300197728433) (lf 1130538761970434152) (lf 141300197728433) (lf 141300197728433)) (lf 9224444023324234301610) (lf 3195235))) (node (node (node (lf 11074117765) (lf 13690830915) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 14362001492) (lf 1450033) (lf 1450033)) (node (lf 130855441318030) (lf 1153018271562596372) (lf 130855441318030) (lf 130855441318030)) (lf 139104664461493)) (node (node (lf 9961448974183116652550) (lf 900815587818102830) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 963880277192114248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034163414) (lf 1153051258790969392) (lf 15034163414) (lf 15034163414)) (lf 141304359002353)) (node (node (lf 237595) (lf 138551552344148) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 1130538757541249062) (lf 1548349) (lf 1548349)) (lf 7852597349) (lf 3359035)) (node (node (lf 3825606665) (lf 138548935098396) (lf 3825606665) (lf 3825606665)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (node (lf 4362477585) (lf 7895990175650529263644) (lf 4362477585) (lf 4362477585)) (node (lf 16175079569) (lf 8560081973902582349860) (lf 16175079569) (lf 16175079569)) (lf 140204310192311)) (node (node (lf 26939175854093) (lf 1080962877555081268) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 1130522262853320712) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056403) (lf 9076770969544670511172) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 6509797393) (lf 1135039060579942512) (lf 6509797393) (lf 6509797393)) (node (lf 12685058205) (lf 1130531062167699512) (lf 12685058205) (lf 12685058205)) (lf 1892455) (lf 3162439)) (node (node (lf 59926672416781) (lf 105564793733166) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 8707655911099364409352) (lf 1646665) (lf 1646665)) (lf 17114734831) (lf 3473791))) (node (node (node (lf 109960827576452) (lf 963856087936163868) (lf 109960827576452) (lf 109960827576452)) (node (lf 1080961229026328720) (lf 8855301941074556616748) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 8560081975002093977638) (lf 1761367) (lf 1761367)) (lf 7047159865)) (node (node (lf 11879456909) (lf 1008911876090257472) (lf 11879456909) (lf 11879456909)) (node (lf 4362543159) (lf 1130500273425743892) (lf 4362543159) (lf 4362543159)) (node (lf 16980353229) (lf 1153055660864077932) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 1026919682631049378) (lf 131951059927056) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114341567) (lf 1130522267014070342) (lf 17114341567) (lf 17114341567)) (lf 15503777959) (lf 3473749)) (node (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 1153051256106614792) (lf 128106595147913) (lf 128106595147913)) (lf 132507192107241) (lf 918841536031588368))))) (node (node (node (node (node (lf 1138821) (lf 1080971122617221136) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 12214501430) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 9002749775282748817420) (lf 15638143177) (lf 15638143177)) (lf 17248952559)) (node (node (lf 11476787339) (lf 1134992876326379548) (lf 11476787339) (lf 11476787339)) (node (lf 3691405331) (lf 7896026214343152943150) (lf 3691405331) (lf 3691405331)) (node (lf 103366625961301253300994070) (lf 7231952430489609371686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1024123)) (node (node (lf 12013707411) (lf 1144019869408149568) (lf 12013707411) (lf 12013707411)) (node (lf 466997) (lf 1130537656821645332) (lf 466997) (lf 466997)) (lf 8523620447) (lf 3375389)) (node (node (lf 3691372583) (lf 7084324422609508073488) (lf 3691372583) (lf 3691372583)) (node (lf 17114325167) (lf 1130538759688732742) (lf 17114325167) (lf 17114325167)) (lf 860233) (lf 3490135))) (node (node (node (lf 4630585349) (lf 12080930868) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 117661166649416) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480269) (lf 9076861010750892507148) (lf 15906480269) (lf 15906480269)) (lf 16577880275)) (node (node (lf 95118293049477) (lf 1080958479508570156) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 8855355988668131672116) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777753) (lf 7305793455477668479024) (lf 1777753) (lf 1777753)) (lf 9335178535360133824700)) (node (node (lf 98966516703364) (lf 1008918473160097859) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564861) (lf 1130538757407031332) (lf 1564861) (lf 1564861)) (lf 1990887) (lf 3440943)) (node (node (lf 3288653833) (lf 94568469331996) (lf 3288653833) (lf 3288653833)) (node (lf 1153027620231151792) (lf 140754334613612) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 68726792233005) (lf 3211631))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (node (lf 4362477615) (lf 123159664394326) (lf 4362477615) (lf 4362477615)) (node (lf 1843401) (lf 1153052356423565332) (lf 1843401) (lf 1843401)) (lf 1135041812513980596)) (node (node (lf 1187983) (lf 1080959579020197934) (lf 1187983) (lf 1187983)) (node (lf 9002857885867424645268) (lf 9372026971011221946454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 9002983986652628320312) (lf 761939) (lf 761939)) (lf 141304358772929)) (node (node (lf 103364630315148) (lf 1080981565829988419) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074925) (lf 1130522265537675312) (lf 4094074925) (lf 4094074925)) (lf 6778560549) (lf 3375425)) (node (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 9002749773083725561864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 9298240007368015970476) (lf 3375485))) (node (node (node (lf 11208417415) (lf 774704902311346204) (lf 11208417415) (lf 11208417415)) (node (lf 97318524526737) (lf 918820091528314908) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 8707691955289546227748) (lf 14430134419) (lf 14430134419)) (lf 1144050110474928310)) (node (node (lf 26939175837705) (lf 1008906383028650038) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669463) (lf 1130538755527983112) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 9076861042636729712710) (lf 6510321741) (lf 6510321741)) (lf 3482023)) (node (node (lf 319523) (lf 85771570872336) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 140754334187576) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7449927719) (lf 3424585)) (node (node (lf 97318390292645) (lf 123156980039726) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964745) (lf 7969876220142187741192) (lf 48933166964745) (lf 48933166964745)) (lf 16040911023) (lf 13087408144)))) (node (node (node (node (lf 1138823) (lf 1144003925214478352) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 138550679928886) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 8707610877302113878028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175177961)) (node (node (lf 24740957921293) (lf 783720897659125804) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936883) (lf 7896071250339426730030) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748119) (lf 9002839861568947552294) (lf 119311441748119) (lf 119311441748119)) (lf 2056435)) (node (node (lf 945853788350218387) (lf 109962102210632) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416630964) (lf 1130531059885998102) (lf 12416630964) (lf 12416630964)) (lf 1585320401457348696) (lf 3277089)) (node (node (lf 100617059360903) (lf 7084333429808762830864) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362575929) (lf 1130534362850115672) (lf 4362575929) (lf 4362575929)) (lf 128108541542600) (lf 3318163))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 139651399532616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 7969786151448175050766) (lf 1958091) (lf 1958091)) (lf 2007157)) (node (node (lf 6346382602072256233604) (lf 1135014320024813612) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702322573461) (lf 9371954895824997842998) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 8560262124484747264048) (lf 53332287348809) (lf 53332287348809)) (lf 14093884496544902398014)) (node (node (lf 10256777044238822162438) (lf 1135019264605519939) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564851) (lf 1130511269750145062) (lf 1564851) (lf 1564851)) (lf 1925315) (lf 3391797)) (node (node (lf 7046750217) (lf 105563585773596) (lf 7046750217) (lf 7046750217)) (node (lf 581699) (lf 140754334679156) (lf 581699) (lf 581699)) (lf 139104127639757) (lf 3441009))) (node (node (node (lf 4764803079) (lf 15033172035) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 131956428636256) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843345) (lf 6789149506826970382372) (lf 1843345) (lf 1843345)) (lf 8523800631)) (node (node (lf 11745222795) (lf 864790088998453300) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258023) (lf 1130485978969063432) (lf 65424633258023) (lf 65424633258023)) (node (lf 778315) (lf 9076870042139403075640) (lf 778315) (lf 778315)) (lf 141303419248833)) (node (node (lf 990895282651824268) (lf 1144031961552699459) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107757) (lf 1130533260654116912) (lf 8389107757) (lf 8389107757)) (lf 15638241445) (lf 3547567)) (node (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 1026930679425286276) (lf 7969741112153366380552) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129856929839) (lf 3473789))) (node (node (node (lf 4899086345) (lf 819740898585133084) (lf 4899086345) (lf 4899086345)) (node (lf 132503030849681) (lf 7084333445201925619756) (lf 132503030849681) (lf 132503030849681)) (node (lf 64327403610133) (lf 1153049058962374692) (lf 64327403610133) (lf 64327403610133)) (lf 7986913337)) (node (node (lf 97316511015053) (lf 918839888039215168) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925158) (lf 1130512367516958732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 1153051261475323992) (lf 8389369941) (lf 8389369941)) (lf 3178761)) (node (node (lf 1466531) (lf 100065222246416) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 1130522266879852612) (lf 8523358271) (lf 8523358271)) (lf 16577798375) (lf 3440973)) (node (node (lf 130303739125901) (lf 100067638165556) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 8560181037701221892104) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 810737552788455440)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 12885590080) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 8781442889593360089100) (lf 1679437) (lf 1679437)) (lf 17248952553)) (node (node (lf 80999653353768227677749252) (lf 864785690951942188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 9371864819434403758126) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 9076861025044543668262) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050675347516)) (node (node (lf 46732801187861) (lf 963880284506996808) (lf 46732801187861) (lf 46732801187861)) (node (lf 499763) (lf 1130500274499485732) (lf 499763) (lf 499763)) (lf 140752589652184) (lf 3375405)) (node (node (lf 1035923583015338118) (lf 810727103401459728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 141300197744817) (lf 1130533264412213352) (lf 141300197744817) (lf 141300197744817)) (lf 16040960235) (lf 3490145))) (node (node (node (lf 11074084997) (lf 13422362691) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651726) (lf 131955086458956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1958031) (lf 9076861011850404134926) (lf 1958031) (lf 1958031)) (lf 7852433461)) (node (node (lf 7527046286980775231620) (lf 864786796906020910) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 9371909865326282195008) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288981) (lf 1153049059767681072) (lf 6510288981) (lf 6510288981)) (lf 1153061709118619838)) (node (node (lf 14429642887) (lf 117660831105108) (lf 14429642887) (lf 14429642887)) (node (lf 2056371) (lf 1130533259983028262) (lf 2056371) (lf 2056371)) (lf 8929278100447367282850) (lf 3473719)) (node (node (lf 3825508361) (lf 117658213859356) (lf 3825508361) (lf 3825508361)) (node (lf 1630403) (lf 8707493781512778776584) (lf 1630403) (lf 1630403)) (lf 139104396091565) (lf 3539313))) (node (node (node (lf 4765048839) (lf 16107724912) (lf 4765048839) (lf 4765048839)) (node (lf 35737416605713) (lf 139654083887216) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174915729) (lf 1153012775078117412) (lf 16174915729) (lf 16174915729)) (lf 140204310421687)) (node (node (lf 1187857) (lf 107214463991860) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1130504670667014152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 9076689904751377694788) (lf 1810635) (lf 1810635)) (lf 9482770506746634698944)) (node (node (lf 1556622) (lf 1144037461594194016) (lf 1556622) (lf 1556622)) (node (lf 12953559197) (lf 1130511270958104632) (lf 12953559197) (lf 12953559197)) (lf 16443547845) (lf 3260741)) (node (node (lf 24741897609229) (lf 139649520484396) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 6789194527430081380360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 918823944650850332) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 132504104607889) (lf 8855247897879028072492) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632852) (lf 1153055656032239652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852597337)) (node (node (lf 11879456911) (lf 963875879145463872) (lf 11879456911) (lf 11879456911)) (node (lf 35737953558581) (lf 1130512367651176462) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 9076870070726705397868) (lf 8389369885) (lf 8389369885)) (lf 3244301)) (node (node (lf 125906229502117) (lf 9664364560) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 1130538759554515012) (lf 12953575607) (lf 12953575607)) (lf 16040911015) (lf 3375445)) (node (node (lf 103915728511117) (lf 117659824472116) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 1153040260990173192) (lf 14564270279) (lf 14564270279)) (lf 1657386792662171696) (lf 864770297789153296)))) (node (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (node (lf 97318524510375) (lf 138551351017536) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249052438445024641036) (lf 1153022669072302092) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 7986913395)) (node (node (lf 86321394720901) (lf 963864884029186092) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412517) (lf 9371954891426951331886) (lf 64324987412517) (lf 64324987412517)) (node (lf 972895731106496662) (lf 7969822198936891752496) (lf 972895731106496662) (lf 972895731106496662)) (lf 141304224719085)) (node (node (lf 810733704834072708) (lf 1144024264971190339) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516139) (lf 1130531060825522212) (lf 516139) (lf 516139)) (lf 1990885) (lf 3506477)) (node (node (lf 3825524773) (lf 8855301925681393827856) (lf 3825524773) (lf 3825524773)) (node (lf 141300197695665) (lf 140754334580840) (lf 141300197695665) (lf 141300197695665)) (lf 1941613) (lf 3309923))) (node (node (node (lf 13221601413) (lf 13691805772) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 15033172052) (lf 3288719405) (lf 3288719405)) (node (lf 1679561) (lf 8707691946493453205524) (lf 1679561) (lf 1679561)) (lf 138554908754148)) (node (node (lf 9961448974183116652550) (lf 900827139535339566) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 1080973869248577608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564376776) (lf 1153052358302613552) (lf 14564376776) (lf 14564376776)) (lf 141304359002337)) (node (node (lf 1286173) (lf 139648916504660) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 140754334040102) (lf 4362575925) (lf 4362575925)) (lf 7047258181) (lf 3391803)) (node (node (lf 7046897713) (lf 139648446742556) (lf 7046897713) (lf 7046897713)) (node (lf 46734412161093) (lf 6789140484234552836104) (lf 46734412161093) (lf 46734412161093)) (lf 139104127393965) (lf 3449251))) (node (node (node (lf 13355786375) (lf 17046986878) (lf 13355786375) (lf 13355786375)) (node (lf 7583703057) (lf 7084360458003596869660) (lf 7583703057) (lf 7583703057)) (node (lf 1080987069563076752) (lf 8707655926492527198244) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1144050111280365782)) (node (node (lf 1140973577) (lf 1135006073083625524) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957911) (lf 1130531058946473992) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 1153040265016705092) (lf 2056395) (lf 2056395)) (lf 3293443)) (node (node (lf 6510092317) (lf 1144046255204073539) (lf 6510092317) (lf 6510092317)) (node (lf 16980091061) (lf 1130533261190987832) (lf 16980091061) (lf 16980091061)) (lf 7449944167) (lf 3211591)) (node (node (lf 59926403915789) (lf 109962840309806) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 9002803816279254106120) (lf 48933166964805) (lf 48933166964805)) (lf 140203907735727) (lf 3506559))) (node (node (node (lf 1006739467) (lf 1008895937198424092) (lf 1006739467) (lf 1006739467)) (node (lf 8855301943827497320592) (lf 8855446056262632734764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426915254343) (lf 8707655927592038826022) (lf 65426915254343) (lf 65426915254343)) (lf 1693418338862825528)) (node (node (lf 11879456905) (lf 1080969474624847936) (lf 11879456905) (lf 11879456905)) (node (lf 4362543159) (lf 1130512368053829652) (lf 4362543159) (lf 4362543159)) (node (lf 14832738461) (lf 1153056760375722092) (lf 14832738461) (lf 14832738461)) (lf 3293455)) (node (node (lf 1026915284114751620) (lf 138548129792016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292335) (lf 1130531063107223622) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 3539285)) (node (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012101) (lf 7969633027961332547596) (lf 15638012101) (lf 15638012101)) (lf 16175194349) (lf 89619862028304))))))
set_option maxRecDepth 524288 in
private def p21822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a40cb420184020cac1034e3d81e601ca6f7c3eb1bdd3816079807a9ad700bc6f74d2986fe34a238ac05d1c091c163a28714825704ac1ea42eb82d60bac6b5412b8ec61ea4382812a9c77136c2524e39841202fa71bc16b05ca15ec0ca419982d606640cb82dd043d172e27f85ca9c0b05ac70247798f961de26f7c3ad0a7e37ba718c3af1c6138d623883c5875a0f12110c599044138ce2b083d49c5b05ac71640cf819e0082718c48107ad35560b582e51aa938be242878589a61e143df878c9c5b0b8c6aa4e2b80c2055a702c57b1c0938a62f48d889c4f040c0974e25876e01a424d83da9c47104427047c3817e1bee3e186fa9c2707742a1841b1c25388601a80788e7b1f5c39e83249c3f0f7403c4e1d86fa1b141d34119820611b401781189c370d6c16240df81be01c26f3cde70ac938661bd81509c2f0ff403d4e09806a01d23dcc16b1aa91d861aa81fc8dfb0dec0ab400180a60ebc24083d7025a1d8400087b90dfa02f21e7c3b5079d379e05f8de70ec11f161ab81468ea71d4c3e280571c1138062028e008e071f0c3814e1585ce04ea2e9c2090ba50ace189831107020ab615982ad0675384e2ca85a89c2308946c04e0f85be0cea706c495027515962b283d4844308840f5808703a5382e0278df88f3b1f143ce85189c131d7c6da4e078b2e1712702c2e50331380e306858a9c0315342c74dff804e37c26fec5731b0937ee0b581989bf30ebc2b4847f07ad37de1c481549beb355c3af4df385720492247c48f09c137c61d6854508d60f126f7c46d07890f6626183d909791e6e1da879a825b0ebc1eb812d1bca1d8a6f6c56909060f5a6f5c05b00f137a62a5858e9bcf1ee437e4de58f521c12163c40d00f50b0e16383290585378e1ec849c9aab01ac6aa4d61870e35821ffc3ff0a9a16226f0c4d907061ada690c169007a05ea324c105023d190e324851f0c85172e00b809d1a41171e2e5851d0b8d377e34384f3012610942d38ddd83ca376e3e7871d8f661c72390c74f0e4137662cb85ea9baf18843204dd5819a00826e9c13102160b141864dd186fe0bb26e7c51b0a3a17aa68dc21b0d12346a6e6c4b71369372e08281249b93020405946678d1a1a2c36a46638cc6149c3334dc7949e05744dd410d821a13820cdc16b0af6066a6e2c7e10e870c943a787429b870b5c3ed87358f7e1cd26e0c6510c9a28426b1c3851ac536fe330865f05d6127a6dec2e7093d36ee1bc85ea8d4b1a940b0815d135d36e60b681cd004136de00985369b6b15ac1eac3af07a90f261da83c89b670ebc02b83d69b630a2c19d475d8eba1f0c3774daf88e636b63e6877b8f7e1dea688c6871a211c4629b868f0c4e13820b9c56d0b1505960b2871102e536ae1b683909b531f343dec6810dcb1b943de4da7868a1a5a6d2c4e90d290f0e1d683c29b471f0c3ae4da192d6367e4f38d9d82ba26a234bc6870d2d366e02d80748d2b1a1c34a497392e6284a264c68f099136660a089b48993188c27040b987121ae205ac0b5000e02e2212c34f0b4e1a6a210c421099210926cbc4e5096a143a6cac4f30b4234426c9c68d0d8e36461be86b88d4b26e40ad8a1a882713f435243ab88261a442f186b906621672093c68b0d461a9431085510a6d048e0918009024d0ea60b480370ab20adc0c0407d87560c9c1d4407b80fa001403d4d8f80b601ea6c6c0430795362e68587909b130e1c35d4d878a9e16326c2c16b1b09088e1db82229b0b0b8c0cc46b587061ad26c1c61b07f216426c0c16b0ae6065a6bfc293067535f61db83f90ae20f6a6bdc28b05dd35e602181249aef041409d46bb8d1a1aea6bac3b507a210fc1e743cd8ab601141e647598f1e1d626b9c61b050135c631086648447124c1fb83da843f088c10f833a9adf10d421982369adb1a340cd85770af61aea6b5c57b033135a60b5819a9acf13ec3854d6581aa08da6b1c0d502ad358634685e90d71357e0b5857d03351bde3dc86f69abb0d641d347018f521c026adc6210c7d356634586a49aaf1f143a94d558afa06623d1c7a30f721d523c0c7d70f011c663e587189aa734343c94d518f021f5c3e347878f321e1a6a7c6e50f09353627f8d4b86ae0532388c7590f1e1c426a4c4fd0855341627f8d049a8f14046a346b58d1a1ad26a3c36502991f5631a834b0d311f262cb85c28f631ec42fb4593839608ca2c8c5910a36164a376c7d50b0a1bb43d585f88dc71f242d186e30f5a17ea3d8c7d50fae1eaa373c6e70f6134ae1a68d2a9a8b342c3e34d39869234e26a1c0a9029935060b6816f067534fe0e582029a7b1a2c1b185bf0d4d34ee2c285f89a3b1a1c68e4d398d0e13dc31a86989a3f0dac68f4d379a4a0e42086c10d02a934d63a4872f8f961cba699c3b907761382698c4ad08c611da697c4630911343e68785fa9a5b168c0f24d2b89ee168c34d4d298516072c1ad833a9a4f1a1c182863507221a5c692cd0d0e91348e3768781091125ce4b9815b136134860a6814906ba049268fc28505ad347627b86988f37155c1e7474d8fc20e44375c6eb0e991b7636e879b0a31346e68b86b09a33086c68bc7dd0e531ecc3944d1584361eac391c7d70e45344e08280209a2317dc34d8d0f8f5a34363e587c89a171f5c3ea4d0986a60e82683c35b03fd3416056870b86c20532374c6e90e15) (q (ReplayFast.packedGroup 6 0x102401440bd856207ea014c02901f601ea014c6491896309c00084d3199a00a465d840900f6035c07a8c3700fe01440b1800500be01746738c97041615ac05e86ff033a06a4389872d18e633d40c6854f0b220b240bf85ed062207541c5826282c70004204807b01ea30dc06b86491896309c0148cbb1c4201e4622803702c631ca324c001081200a465d8deb006e262463944d3805232ec26981b118e5134e269802919762e9437c81a5192d134e67a8029037e32ea0ecc77b09a5025e2ac818080032e9467681d918e600dc000805f012e33d437a8c970f7219242be81971a521bda324c09719ea0764639803719da19240c046f5812e399467a4401806e01e204bc00103b231cc2a783fd0ae2163a000c6f5012e339c0ec8c73080233b400083df19c211141e6400183b231cc01b8097000230dc02c80788003339c5d281d918e61be464b856b006e025c20080d719da00a465d820b000237ac62546f9806e017470b44058a9e05fa04bcce703b231cc01b840119da0f7420280f501f6102c61b8c2719ea01fc04b86f782fe19262ac8d6a812f15846708c27005a076463980370802035c67681d50df206042ac8cfb1be21d443aa8da30dee166404b8c4b027e05043248c448df3309c67081d918e600a41ad86f907520ad467d8c45028e11c46cc46f9997606fc6664405880a1bd667a81d918e633b433b8cfb0cfa0ea466641d9880203d40148cbb1cda2624625416380fe076401580510282025c37a86f90df61c3c05e824702c5100672084009cbb11b41e24e41805232ec4c48c73006e39e24c4c1b5033a06c467a8c971bfa33320fdc1fb02f510062008e6d189510062008c27006639a2200cced080230dc7208059011600a465d8077007200dc6708c730402076473580e913113906676840b19ea00a465d81bf036a397270bc5730a9e37ec0cb81811a5205fa6f7c24112d1100605d8152825b0cc410140299cee03fc0148ced01e7102403d4029825a325c02e80ff1cde33847388c450802309c01480f3186e390467b8e1719ce014c3af8d5708da37bc1e28cf50a7215cc3a7c40b0c361632200c0f3186e04b464b8e4119ee385c67380530ebe355c02e8e71188a00cc07c8077081610242008cf519da1d3c6704e1781fe0fec03d412d81fe39ec67a840b0259363e0f9817e825b363c73d8cf5189604b470b8ce6825b39c46228e7319da040c73b856b090204b273dce731cc939e602d80729ce7102473b8e7100f603e47398cf5188a309c0a089b10346051c639836106ba00dc0bd4e7787ba39d607f807a9ce738fc67f4e71806a39c4625805b01fe01ca738c0f31cdb04a40a940f380b203cc7368ce11cdf00e40394e6d81e601640398e6d192e38141ee8023006e00d46398c450a8e068c67a840d07fa33b4673846d0ea60f12736ce6d199a0164112819305c60b840aa4e6d9cda31cc02c80f3006e01ca736c1b9033e33d47088c969cd70f7c21a8ce69cd301640394e67806601ca732cced034606b472ecc73199a0ea46b5c67719f508be1178d6a9c6304c4010459980aa38c20f7c33b03de166472e43a386ee0e8a731c71d0649398614582bc9cbf15ec0cb4e5d8106074a72dc37b074d39666b189e69caf15b42a485fd0b15395630281728c130e0c19d4281873e18241404e5385be04ea728c4b112f1393e2a283c49c9b15bc2c74e4b82a20e041c281929c930d5c0a5410f851a043a723c03300ed391602e80769b2b36546328c4f03523162721c4ff029137d66fa83d69c8301746b64e3f8c32164271ec38102b1384e2588a269bdb0dfc1774ddf813200826e9c6cf00f936fe0828d2a9b2b365462e81a518a536560d681bf189935b61138d6b8aee065a6a1c38902ad34b64dd815f143934ae09d838102ad347e2a485888faf15f41ed47d5820a374a3e5c57b1b7d04b602a812c8f7f1a1c6ca47b3869e377a3d4c16b1ad91e861a78d2c8f3f016471e47998be2384a3cbc3af1bd9109634384248f1f13fc6a1469d8d0e1a720a1c13d02850f061d683c0878f0eb41e3478d85ee347a0c6c16703190f5e1d783d68d5b1a2435646af8d121aba355c6890d551e2e3438d2a8f131a1c3ea46998d0e1a6234dc6870d351ac634486b08e9f0fac6b5473b8e9e1cea386c74f0e191dce3cc87968e8b1e643b945658e8a1592379c7450de5000e3c780028dff1e3c37f47718f661dc23b4c7b30ed11d9e3df87668e631efc39846e18f961b8236fc7cb0dbd1db63e5876c8e7f1f5c39f47338fae1cca387c7a90e1d14663d085188e831e7c28c44d38f1a134a39fc78909a51b863c584d2864b1d0419246df8e7e0c92001c6df00051596370800280a7014c2b24e0b87ce382a6dac0571b69104e34584129b1b0ed46c64d918d1a36426c2c0671b09088e03482229b0f15cc6c3462d8d1e18b20e9c16d03a51ace34686b28d6f1a3435b46b98d1a1ae20cbc16b032d06560b58194830705a40c1418182d206020bec16902f905fe0b4817e832705ac0c943cb876a0f2a1e8c3b507a11676348859c8d471a2c35146a18d161a821edc3b707b50a560b7829488d30eec234417b82d205ea353c68b0d4d34761a88d1c85d7019c1754e258af238926fec0671bf908860b682209c23018c70840b98d1a02e26afc06b1abd0f361da83cc9a7b13f469e42078042) (ReplayFast.packedGroup 6 0x51a73bc5d10d5939ce3e7871d1cd139c627284b70a1d35360518d4c9cd712dc23b4e69838e09140f24e658b4e13cc34e4e5586ca356271cc4f308491c6e1a08e390e920e4418f831d03ca0aa4398871a9c731c643978e389c9f12b431986809c8304a4244c463095a122271cc1e506460aa2703c5511c0d37463bd84768e83063c6e8400380061d022d6c5b30b5a14da67fc50919fd38d63268e1d86de1aba3ddc7bb0d05385e064823098431ec42fb84cf18421eb26f3c28505f633da6ccc5d10f7d360e283870e9b0309cc70e4c4b86c6312a6bec5d10d6135ce69b86989ad70a1431c8cf68def1bdc20e4cf7869633da625c4f91895344e2bb81948f3b1e743af477f834231f2386c70d0efd312e3648c4a99ff19343574cfb8f8e1e2267bc2a90e621f3434c4cf58b0a097c2fd4ced9a1e1a52673c37d06aa1b041d381f99a8e14040fc8d588eab0d54132875499c302846a34cdd8c6e1a02666c18705a932ee0508146958318dc5604c978ba21ec2324c51f0c9131ce3948736989716dc6ac4c458fa21dcc2874c378e1e18cc3ec8d0d1b49309e27787888f631ec43584c218eda108a37dc3850df513262648644983b1f64686878897f7022c0a14ba589de18cc34c49898c6634723e1c6810f371b943ed475d877e12ac66e426b84d61d561bc83a68e5b13ec72447138ca61aba387c3730c9e1aba381c2850e791bfe08b81428df703140ab46f98f0e1f7a37bc7450fa11bd62ac817c8de31f3437286848ddf18cc67546498a5a1702312c377061634220bdc04102f5181660e8c210cf630922b3c4fb1a95100e27d814c87ff153c01b817e87f301846894325820e0a5216ec21b0e520c92164c6030b190a062388e4e845f018c11741e78a5a1912011c73d0e2e0792000c00117f6079c64b8023035e33d2011c1e7192e00045fd8023034231ca011c0230a9e0a0472a8cba8503079c64b8001034e2fea0f3c00117f6008c0f38cbb05020b2467a81b305b902fe02080be85c3189414a42dd98e6153c0b942c980022fec0f381c119750a060f38cbb00460a0467a860119fd0a0600081c117f507ee0e9833a83cf008c2bb800117f62e941138197032a003c00281fb0c0a33d40e181bb199a31cc17082dd0c920cec0f382298b36074a0fdc023044e15dc0ca800117f607ec28e85eb07061adc1148cf50a9e31cc0db8ccd0502112c2c842298046089c2bb8197000a06540008bfb174a070c0dd8ccd18e60b741cf8649043e09ea0fdc023044e15dc0cb8005032a00045fd8ba503f633d40e181bb199a31cc17082dd045107ee0b9802283ef14b428e864483e3041415a81248333010415d8096825f156c02283ce8257010c3cd41038872138205fc54f017b0ad40c040718a961622032c5470785013614582f0809704140aa40258a9a100c2c7402399ee00045fd8ba5004a00140328cf507f2008c613803d18e606840d981b7192e32ec666857303320e640fb80fd0c360a0a014c54f0b1d008e0328cf5004600140008bfb005232ec0d381bd0366039c64b8ccd18e615cc6fe80410a9e37ec6258c450592012c08180710dde1c0c097847d1afa339c2408ced080e163a014c06519ea008c002812b017a325c05f8ce70ace00045fd804d0051058e2038590825700040728bfa817f00045fd80bf01b204aa05fc00117f6013403886ef0df602fc095c435186d02fe0008bfb009a01fc10980be817b00045fd8e111b0230dc104804900fe036403887c30ddd0196011800500022fec0d7855f038607040dd8c97199a32ec6398045008200f46708c45184e0fbc0328ce7009e02f462582e3032608241128c3700fe03646f340bd80022fec027810302c630dc1128193059204aa032c53f00022fec1f781bb18e6070465d81c3199a06bc64b8ba500ca15f461b8199009203640f882b100e205f437885591aae38d467d402599ee00045fd8ba5017a309c01281fb18e60fe467a81af038607041f48c97199a32ec37a8ce687f307ec639854f07ba00045fd83f91976069c64b85730b1d0fe61ee82638c3616420fdc00117f606ec0d081b319ea325c65d857303f6360c67341fb80022fec1f18ce10c360ffa012c00117f600945d2826319ce07ec61b804901b201c437786fb07f233d40d781c3038206ec64b8ccd197631cc37ac06b0afa0664324c1f1056205ea1fcc00117f6036403f804907f231cc0d08c9700d638e46c043f98ae200045fd8ba50a9e0fe42c6861b1976069c64b806b1c2d07ee03281fb19e90196032800117f606bc0e08c9719760894269c57d032d098e0008bfb174a058c61b81fb19ea06bc0e181c10376325c6668cbb18e6018c1128193032e0b74170851b045306040bf82b1043f079c19d41fb80022fec5d281fb197603dc7088c97034206ac6398ccd0a9e06040bf81f103ce0aac19d8229072635ca0fdc00117f62e940d381b3192e31cc0318e1682c7009406c8162805300a41ea41638092058a05ec00117f602f463981a1192e06cc65d81bb19ea06dc6668dfd1c22054a05ec00117f6087c66680bd192e06bc0d381fa843f00045fd81bd038607ee65d8cf503e6101205ec00117f62e9405e8cbb038233d42a785730b1611242c740bd817a07cc0bf8d210a3614741558199043e003c0ca81d305c20cea0b1c05300531d7403840018002))) (q (ReplayFast.packedGroup 6 0xdf47924f718d960e9268cc5d106ea34646be4f6f86ea174410d4f658b0617ea744c34f1a4e376c7444d0986f63422557c37106ea2aba540c1b918f929b6540808f14d92eee5e68bbb03722f42792c6c51e492fe62b68bf898bb0ae47524c2184a20dd42e88c20989b178c7b24bbd8a023a9415c86a68eff2ef462e877f17b52ef65de81af037631322f3c5e71bf608c22e7c68b1dce02e42ba85ce9edb0c2450d4e7786e239da5f0cbe1190a06846314bbd977a068c5e54f4186b605d47a04f6b86f60e927b4c30114153d9e2bb85ea9ecb179431d4f63839e17aa7b0c00f03253d7e04d80889ebb06f40e081a71915128e16a8152887710ec2514f0980b63c22715ce2b02a93d6e1ad811d014e051a733c0731cce00d40a34f598f8e342c3894f5785aa05427aacf5115ae06fc56f4f5389ae10f27a8cad51682070c5a44f4f882210f25fcc56f0d752f565fc8bd49e9b2d9c5cf81b916513d2e2b786609e93102c2c84f4786ea33fa798c5d10b421efc2fb83190f56055c3918f309e8b0d6c0ba811d05793d0e39a82d89e8300cc0fe4f3f801204ea79ec1910465304e6098bd901b230ba037c06f15d13cee2848d7c9e73072c6b2c3851ac93cde1c1865d1e5538de71b8d131abe064c74c8e3b80ce38ea79ac00503253cce0ca8d5f0326019c2514bf99792068c5fc428d851a04ea3d4c3890f510a36146810505793cc605d821a9e5f0d1434c4f2d8cba1aea795c5dd0d753ca626886ae9acb17846b2432f865e0a34793c2d502ad39de3278e768d5b084435645cf9a66049a0e4c1c90b9e086a792c5dd0d71104e2da84129e47135426d842a91cf05bc78a42fd85fa239a11dc5e90475073e34881cf06753bce77982169e43016403b4dd58b46071c0f142d581a63752108c32304220b52067c0d1019d3aee08e8eba9e3f18fc15f4f1d80ce065a3d1c63f058116a63d185a89e37046c08e80209e3318fc1614f1785fe282a767c5590c7d1ea63d4806380c6055a54ec24d04c22a7219ac33506560afa452c3b91d9d18b60aa810d02750a3e147862c85d72284452853684770e1c77d81cb01aa3bdc175823a9e2b0a340104eef8cb63bba789c11b00413c3e0a58f0f029929c6126825714e13c4601e84049e1f00ec0594f0d829a052c01d8dc89dff0a3c19d451f8a3e146c3324e959d2a0b12155c35b1dfd087e1ad82ab043d3c2e00b813a9e13016416d4f0780ba064a782c323042d3c0e04381d29e03098412b8a7e9dff07fc77ec2ab06753bee1c486ba9ddf195c29b4e898b4e3a2276fc2e702a93b1e05d81569d6b0e0419d4d8f807a363a687c5a11a1e3a362d08e8c9d2b0cd41024e89812607922edc35d0295175e2eb85db0a6d39ae1ba8e88986f139473545cb8a0e30da003c0070b9504ae2ab812a9afb0dd46be4d2f86f63bba4c6c5051a5d0f56126898c809f013c1ea4e5d82c23b1a0fcc36303f100be0178e5c9ca7042c7294e138976384a389c3730e25019601880649ccb0d6474a4dff87da37fa140c02f0501349e1a78e648f2f01543cb42e1868a349a157c2af05c13a3e2ab8ede8faf0d6474745bb8a023ad22d7c06b0fad119634583650d4e16ec2d784e108ca14da77cc14d1d9202ca389c5090e2504ae1e484ff02553bde1c280d502b13bd63628d909c7b04e471e4ef39a161ac435684d1059e1cf2778c24f1b553bbe13883a69ddb1b2c6ae4eeb818e055a697c4a91a5d3ba61b785d1049e1ec2773c3890d6d3b962ee80b89dc70d145d2419b80c6066a770c4ff02990c762df841285b70e240ac42d985b60c7416c42e1820e0b8276fc04307a13b7628a86d0814b02942e04db7802a36da214c553007e10a41e84edb8a7e0f0a701c5491c053b661cf86d29daf10fc2c84d1f8aa60f22308c6110ae6347a1eac3e307a93b5630d81629c8f03ec723499f89ee0d4434d44d380d6134a4cac995131a261c122899e931b0904127898c932b260c4ca8259131d3b4e2b9858a9007200c25488009da3013c1eb47a5876a0edc20747598f4a1d641e142f189220bc2103c16b040d3b3e1db843c9d9b0eec1db849e9d9705b40b582309d93351c01d8ea49d8f057c4b34ec5826604dc0104ec38a0e1a2409e84eb0dc13b0626184a29d7f16c42d585368c7718ec31e85369d7b0e0409c8154956f14142838ab68c8b149c28d8644879f0e0409a81508257155c09583cf1d7702a40a74e3b9c7610f275cc37b07121b6275bc87102ba1fd275ac3650d45123624684e09cab140472a4eb38e920e42752c5011d491c6e182871a84730d041208eb2846b08e41988234884b139c62284249d67071c0f24eb18d863aae2ef8eaa9d5f192c177479b8d5e1e6c66ec30519b93ab632684889d570e1c35c4ea98f0634344c44ea78146351a752c36502953a8e1b28d47084e104a750c0a302913a3e27c8e8e832b15ec0ca4e9f89d21e22560c63515811ece0e382430f653a7631c82a89d370d646ac4e9980c6064a74bc63308c637466e887cc9d2b0df436083a49d2710540444e918b421ec20f3c55103ce1712747c6cd1ab13a36279869a9b8b1a2432782851b8a1aba313c1090c4e11a2745c4b714493a261228c969d0f36a468e4e7b811639ea742cc63197a05f62aa817c9d07061c10a4e818fb61f3438784c50d3539fe21184cf0a1d39f61ab8e7b8222) (q (ReplayFast.packedGroup 6 0x2f6e5ed8c5b034606ec5e74c5b978206bc6284bdb98da2fcc0d08c9097af142c72e86a512e12f2e1ad803f00863a52559cab318f231f40e18bca95672acc5ed81ad17ad2ace0d781ab19412ac625884b715651ce663d8bd90342316a107c739041d268e27484e71561263e1ae89879a823c5419d4787896e12ec4d1420f930e29bc12a898e8417083c1058c928e731ce43c34cb1842632c2293c5270a3618fa666c16902de333267dc0a31dc1333629a85231e3d31ce18882be8a5b0d742968f0318b92b0e27484e709ca2b0a623c451089201d255cc4b7142d2a5626d843c93070b0431086808f4712dc51e47879bde094c4c14739849a095c4e046819d6a1e8a007c00f1e1514762ee8efb0c961f2435e86c50a3a1a040b0896f12fe25dc7718633096e0bfc6d446818d8a1af428e8d43019a0d7434683890f1e05546b185dd1df6192c6a087c9152a3d6c500830102521a0418b8739062a0b5a39cc7390f0e04a441a8a171d8a263450c4681943e20d450b8ba51d8a18cc3e68a190dca1a02552c5330a52199254ac6bd0d8a2a524c3c249047e261a54ac9c713ba287c4b887b314292a0e1ae813b1e7e046c0a3451d871205540948d43019a38ac6b185dd1df6192c1ae868d1a821f2479b828b0cae0b9c098833b150614740e98f45106a0b5228ec52f0a3a373c7184a8382c225fc4bc89771dc635444c6474d86de1d3467f46ff8dfe39a253dc3811dd51f260638d428e8716ec7038e548dff1d0c38b46459afa351474645cf86f63baa2a8c5590c81109e085833a8247048c18ecf9101710ba61c4868d06ca35042e742df85ce0c32085c2e902150b4e173830e853321fc0ad88fa8433086414acc7305b108761be8e628217042c31482948247294c14c8123043a035c3528a4f0b7639546a382610aa2167c0458d6313ce0b4c18e8a351842131477442d3949e174413f8cbf0b2e109c2e241f9869207e214cc123143507e627886fe83d7061c1808f051999048e10e8a7b03f229ec3aa821d149e1f244f3837504a20b4c10e835906f60e9c5278a7b0eaa279c2e887c90d160c2c4fc812303d60cec16f815482470c2c1bd875506b21a840aa81230532191416f8f63188d29ee6b1821d06b20dec1d380d704f91f261ac8f6a8e1313546f144d189a233ea191c1470c72044467b422d8e9a1c4a10eca51149e1c2410e82511cb1087610e86a50f92341451a8d630b4213cc4f3822d0ba20c8a384ca4f043a1a943e48d05146a0e046b189e715721c2479847c99ac6087453d80d704fe27443e489e694db0d1417b8c270e0f34946d5421d843a2942191cc210f7e17dc06d83191a2908765278707043a1d541aa837b074e08f4536822d05a70dec17a8a0b13ce17440c382d30646085c39487dd1ced0b4e0aa8157025202ec1698c73043129b61bd8ebd061629b46828a9515062a941ba8f30952b0d2c68b86f51529345e1ba8f31146929b64fc89e706ea26e47c78d451ef51c1e10e83551ed5179e68b8218843b293c06b8a6d06f6035c10e89f906a61c1c1d3421d93a2179c06b82970e0e08722b2cf8b0f11078609e856503c2050a536cf950e0f358c13e46f58b0a343a0fcc1f91f291a5e1bd815485331c1c4dc421d82e23a1410e85a314d9075e1a381d705460a6434b417d8dea05f43504f9784263212154c33f05513ca62d182e08d5b342c3448f290d5934861a2869a89a30d2c6858d2109a21c3a388c5790e213e561ab8e5a8dbf07e413f429f9d4a3b2409241e38e321b7c14f81e28f1f350427f878f08220434793431d86c60c727c9c36306753e4621b8d428d03194425686808e070dc43814f8f9a722942315c62b08ce0a52765c38501aa3b2a690c2851a413e361a58e8c9e5b10dc0a84ab9953a094455c4e6386aa0e9a690c6890c9e1ab255dc6210cc12a7e1c18f2c951315c429b47439a1635f214dc0bb1c790786150829b1cc607822b2c3470ac91c261b6837515751c1e08b8a3e845b2abc5448373153d021e11680868acb1c1c384873d0e3a0c8c14c81e0822b0dcc3298dc30e25044e08981150ac91a5e3a187d30d2d087660d8d2118c5086610e831f04313e2e6a28cfe9d3b045c74e4f898a9619027c3c009002201ca04bc03d012d3e161af8229074935863608d609f070de41368eec9e7f3bdc79f80b29f030d040f24f4f8ca21222780c2c100820afa77bc00f000a02ca668c66319a1391600d800d015d38a60198e449b9f18fc6e74a29947e12e451445e981aa3bdc2f48e291e9e10fc7124a7b9e0229ec12d8ab89eff14b429286649e97168c34e47419e961dfa09ac1350e811f06340873b8e761f027bec5550b853bfe09a8e3080cf035477b823700ce08c262ec68f1dfd179e12a825f14fd08de2f38236845331742dd4087810e08a27bdccff148d173e2808e550b9e165c05c4f099e1201d275dc4ff06ba3aea7bcc6f909093c9e6998f269e270d7427f878f000e3c4a7bbc51d0c7d3c4e78985da9eeb35147a34ef389c2125c303843c9d6b0af42ac82c09b9f0d7408e82c3007a051a3e4c5d10f92373c65f47c98b46174465e87c9197d1a761a781e51bb61a72548c28b1d6929c65388ef315213dce0888ea4831713f40c54ef3849a090c53d418b8b6a1a9a0c4c3750e463bca001c18b0312000a356c3711a161ccc356873c9e4b) (ReplayFast.packedGroup 6 0xb262b682c887d3137c26c81f5195e10aa1f0c68b0d1a185c36843db87b601642bc8d2487b701642bc83dd025e0ef61f48adb07c22b62109c68b0d1a1b42101c613074d05e63528bd712f5016e07d80ff04050166199817900b2016c0ac418d89be10f20bcc3dd0801044e0d38b4880ff1a3c3468b6f00d638a45bb406b8ce619ac5ab82b716e901463358ae4808f15642aa853f075a10d4028804700d201ac02f8acf15a62b745708ae51596158c2198ae30b2a084c03f8e3715cd01fe0b3861f05a21464382818c80a3146c21a85590aaa14fc1d683bd09be0cb426c83db0866342401b8041007a05e456e8ae115ca2b2c5718acd029e2b24215820f0922157c2ca8471083601fc5678ae714ce2a8c49180510c3e044c28c4d098a360f6c2ac807915ba2b94248866b15cd2a260b4854f151115e621a833302ad0fbe5ae868f06661a2c19b82f105da3424347868d0af20fba178c7b905e216ba731c6071711039e348868f076e039a723c68f0d163b3a0f8c04103e138de347868d1c5138c61f082809c5315e4248865e9c3b2e14709c67716f9381e5c2866b170d37463358baa856f1a3c34582b68aa31a3c3458b870cd62e1415bc2b70aa134961ee8d249b9f19345d84a0394060bfc5094dc58c2e2ba2544c6910d1e0edc54440ef807a07cc0778dc883eb18540fa4db38d1e3636345863e9aa31a2c3468edd19bd34be20d83c283eb1a4434581f51ef919a62198ae287df124433443e987d20fbc5b54d25825e336a1f1cb7b07c62ba25b2cb6515ba2df41f18b6e96cb2d9456c83e716d52d961ef83ed15b52bd657a8b650cf22eb257ac67315e9345e5b38673176134265ce866f19cb3b3c5cd4ce38cfa2df266fc6730ce22d6a57ac66b16c5014e02981a915e9014e6d181a91672014c5984cdb96fe2dc41f18ade8a7b14fc29e8b74985f0d646174bc380ba2f0a66cc35504e60e9a5fbc0270a860f120b2c54702c92fc62048e46812f0adc04b4beb97d62fc466c83ed19c92fae5f58bf707c6337a5f5c3df07ce2faa17ec2fd11f532c60cf8c84995f07cc78847998ad636ca3acc41b005a1d643cc4c938836077c53a4c659482293c25a8a2a878f3c8421e416582ca0f1a61ac3590d4130be36686a2985b0d6436683a6883336a4797431b896e18cc279868708c6141473887910f261de468684730d321a5418d84190e7d304e12c839097ff0d64365841297b30bdc1c84bcf860a1d325e5cc270c7237425dcc0f91c512a2e1ab8f6a93230d5469744658a0211923cdc3731b8901860308e3089270dbc3cd420f8926083a48bc51d0da924461b7836d06d62a2a105c20b185a30d41068c2e8417082c6588c7a87970d3c34c42c38586245c2548910858712bc25a893681ab114406a420f80d20f6a073c57d0a6d037660980dd1772039c5ff40e197960f2a06ac50b0892130c06a86fd08920354221820f01c20b0c5e7861d0c2e3ce46578bd913222f345da4bcf8c3a035430b844901c2358c63281a4976b2f9c5e78bf281c3035464940dd81ba03845da420f8c26035410786fd1ac609e2669c5071c3931966af8e3d0b5d083e6328d090c2e1124632850b098603546b1820f17b232be3d181a51c7a3cca5ecccaf193e070c5ec4c9382ae32461c0831098cb035437e8bd701aa1474285835d02ae2ef41bd86d49567005c00480b2921f05a463247878fce058441a462d8a021a9a15dc1af16550ac67a88f55037a07045ae40d585760ac413984490a3a185c21a86250a160354066837b02aa130c74c862d121e384c3c38ab318db0eec29985290cc21272316c50b098618b262dcf1b02952ace7628f5b18b506960d28ab28577187415d4bcd979a336c1f18ce285770ac4285851d0daa16dc33380cd01a62f5c1ad85011d4a1a9c6998f1b057631960b681fe97db2f345f38bcf87c22fb25e6c3e907de334a158c61d08860ac428e8bcf0a162f32161c3cd079236342ab82c2979f0d7c3658a8317ad2f3668486d4950714046a380811df1140e2a5854f057d0ac6158839f17990ac628584490986147463283950616140c2218617086a3244158862d18b61e1a316cbcf18d90ac628584c3061632441a98a830f0e358c066852d1e1e135426c849d0cc2149478182b10c5a1dfa541cbcf1505324606a8e36979f2f3c0d381c119212f3e5e781a917e52a0e5ec8caf1ac6034c0c98a8298b7057462d4c6d97b232bc541c1af18f518b612482551381140e632830b072a1b2c28584490986384c221861708622a0c28180d30c5a2d1c56e81c117152a0e06680d3150605525e0cbc107953196285851d0daa2f5c1af8d471d923a946e4818b8572062a628ca430952292a5f1c4eb09ce13945334bcb808a2f2a5e8c6e50d052f3606a827897830d7408e803f028d06967ae81a5035206fc5e641a59eba2f440d28be28e7307b439c8c51179e06745e04c518366069c6284a8d8daa199c28084e09337148c29885c89323264412e8249151926464cd82471321316e4d884b51369243e25d84b7121d14763e4851c98a7017c5e1c03700ed1e8e25887a2977f00dc79042b185623bf2304c68d0516182228ec51d0d8a2f5a5ddcbc318a62efc0d181bb1775314e5e181c3035a2eea5dfcbbf035e313a5e1cbc318a6067c0db8bba98a7322c0d08be29787319462981ab1785)))) (q (q (ReplayFast.packedGroup 6 0xa40008b9d17161a3c199868d0226146c32f849502a906063058704822700a40008b9d00a22e2c5b880530d22137c34784d902d2044c020817f030215ec29b8db70a32065c56f879d03ea363c6b68269172e10ac5788b99086a106c495418196ba2cd40d58adf07821e72089cb5d0c5e1a44347832d066e05a41608181001a00dc29b8adf0af606ac59a405380021a3c345805319c903ce30e812e80a719cc028868f0d163b3c5b181c3035a06fc5728b3b04262d42028c0290002014415b805317362eb41e18b3b035e06a457283c116a1014e02880290002014c5ce806b15ce2ec4097861d03822d4a035c3330f2d014e028800100b211641e18053166a03cc58180bd056a05ec0cc855500d618740898ade81e707c45b8405387860adc1e980590a7a0614597853915f60a043a88b3f0c2618743038b3716562ce43ac81c100a62bac56980f101e514e60c283c3017a0ad40bd81990aaa01ac30e8ad303822caa1e1c68f0d1a15ec1728660830b01640c286130c3a0f0c0d48b431c622bf415a817b00d606bc56a43c386661a343a88da30f3211f476f8662830b061415b805903320f0c3cc847d0a82102425f445980a2000402c868f0d1a04bc0cc81f30ac214e432f866108fa12541728459165e2bec585828100aa37d229cc051025e15ec59f805100b20004097819903e6116602882b7025e015c02c8e3307871d7c6ab860283e72dc458181f185021d446d181f10af636d459a41f18d1e1a3432f866108fa0b943cc8b348333000402c868f0d1a02f415a817b0a72146c2aa830f0cbe0b9423e806b0a822dc456f8b97166a009c3cc81a70ebe2d246ab81f30786106c578406b8812016c03d405180520f4c02c868f0d1a13745b78b93056e2e440288b01017a146c32f8dbd0cc101461e9868f09ba1a343e58b330ea60a02027c037056a3e1c092402980020f4c29f806b00522e2c027840e805301ac29f8001056e1024014805115bd00a6014853f00d60adc22c800103e2066432583d309ba158c25284bc8ac702f428d82b502f6361459a831304e6044a0f8c0290a7e01ac2b182b708b215a4000805903e22e6c58182810ea2368c768847d097907c615b819880d714fc0148001118601ac15b8001124615e40f8866b15ca06660e0819883e3000449182b700b22e6c512847103e22c0a491c33302a9066633581990c3a2d42461c53f005200045c5804f15ba07045a3861d172914fe000853f19be2e2a339ce47172114fe29f802900021e7430e86728f3b0ccc15887978af20552339c001173d14fe2b18029000219cc0cc853f00b2184c30e860716be2d041588b610eb206a42048aed165a03ec5e14563800201ae0358b708427102407f8bc28053158c01482128be719ac09785f284270ccc0ab82130a2a10dc5c7404f8752013a382c6910d1a089c7b3466f95c207d456a4579806e10246f54563800206645cf454195d206bc59f41998c9605cc15b8d16805300a428d85630af215040cc4603975e2dec7188b08817b010405e45f3856e2e422bcc66b1b662e422b1c0010ac62e2a014c001005206642a08563825e2e7a2a0c2b70c96354468b41998002066228cc40900f110d62cf84df09b21a2c34685f1173e2d2428a86d704e207cc578842b01ca0f321edc12f174d0f062048e74833304bc0b9cb9f0cd62eba097c68b0d1a3b72014c64b00020f4c26e8b8b093a00a42ac804f8cd62e42014c6910d1e1a340b48537009e2e340fa8b470be600a2027c5ef005325843268948800300a42258029080e04bc2a78059009e05cc6d983db00022dbc5c88199160202fc3378b5a83330a043a88da30f2e0664586400182e619b409781730052101c325854f1b6619d4705875f1aae01645ba8b63000202fc2368b068003009c5fb83c10002105c24843db968e19b45a84199834e06f45998dfd16b505ce0278029080e04bc0b983d30d1e1a3426e8b4316ee1f2c0d38b2e82e700a420384dd0a9e36cc027812f07a61a4419c868f06661a340b481730ade198432f87cb0a6e162c76686030c2e0b9c11983db03322cec0d38b5087b72d1c0d38b32833311ac40088c30cf6092465241738a9e04bc5a981730b16185c5d841738ae6069c59e404f8052101c2a781f50c36162c2b78db3009e00065d18b8d0cda0002027c029080e153c6d9812f03ea186c0b9858b0ade06642ae8ed3075e16540278b7516de2cbc5bb854102ce382c30f879c809f153c30d8ed30d161a340278b9516661b4c1cf81ab16b5013e2a7861b0b1615bc2ae8ed3009e2cec1ed80bf03562d8a027cdff0ea2368c02743db87a6137424e8bad160e11fc2368a3c833301645b98b8f17422eac01385431c161d7c6ab8df1005e2ea40cc8b04879b20342d087fc805304bc13185910c2e00a42b98b3f034e2d52097c54f025e12443078ed6825f04bc2a783d309be102c1ff82c900b62efc21e405b86720cb402d412f8a9e37140978ae50b22162c203856f15ba19b4573412f8a9e36ca02cc3dd0af201641ed812f079a2d9421a83e107c51246348868b0c1e170221ac05907ba04bc1e6857907b62d940b1c3e1171104be1ee812f07b601642bc832d06662d941f48163086a0e9c1f0c51507c110d6345868d1712100630b86d282c70f6c02c857916ca100422a8162880301641ed83e107c5) (q (ReplayFast.packedGroup 6 0x3bd441a42c989d2139c49842c189fe34ca15dc30b07490ade27584e710f50ad627882818c6e34c2131c3630b6e1a82111c6cb0b6e3a6a0a7c365029d084e18583a2840f007c00a82e71c1907d627f8ea083e71b6409141f198c231540d38bc683870d146b941bf869634dc61341bd8d16140469941978c66065a0ccc37705d902de2978521001a006c41f8199103205040de80b70b9230a440f85a710b9066640c883f001a006c0de80b70332300a0dec85102ba057c3f389911069066604a881e817b02f469941978c6a235a05ec0bd0d1618cc42e40bd876a2dec2a28001065a0cdc00f800d032e235c16282bf024206640de83dd017906f623e83b516f6000459483b7171214a41dd802d0ea2368c3cc8b3f0786361425241998d1a250c2948533126e197c6e740bd876e2e241da832d002a00341f180bd00e9065e0008b29003e003414b82a7024a2c220c2c3b907762ebc270418182ba1f9a0bdc7930a1d05ce6c5850e82cb059407280eb182905965ee80e9176d058e0008b21172e06d45a7412f89f21a2c6994119823224ac2d388a8823316842d1889c8227111c079c0971071039e27d851681b30d546c04097801a005470f8096817f076c2f888a8812f0ed41db8097017e0f7429485210b120ed41db8097017e185c5f540bf979a0f9c1f883ed19a9025e04b80e70c2e02fc06c40e7876a0edc5f540bf876e0ed405f83df07ca2fa2018c03102c9037e49e863711c103661db83b51769025e290852907ba025c1da83b717da16245f940978a4214a41ee83b701b20f7c04b40d9876a0edc1ee85290a422f945f383e50b122fa205fcbe507d62fba04bc3eb0b122fba03fc807101a168c3f540798a4214cc31f406d8b2a16a2035c5290a42162202fc4f70dee267a02dc68d1a65016620582628093146c29285c4808f01747104045869e168c274869a806f092c64b402d80620f12014c4f9185d000600080450ab635d2013c2730c490006000802d0b3e00a4013803700be2dfa01bc54f15122b6c20583ff0592016c01b8b82804f00a4016800100b2009c5b58b7f075a150c2a78047017e0adc57f8b8505021d440248b89009f185c2c540498aba15b42b7857317062e1c59885950c3e059c36e404780022d640b18b7d008e15bc33a8b86808f00045ac802d02d21a3c348854f0a6e0034202801f003636dc0008b6b037a06ac5a28b3107d238446c7820715ee2bbc133841b01b21ff2013c02915122dc4023806b16ba06ac59a857d009e2a24269822515f201240b480e70ab22e6c01380591bfe1d6c37980de80d7011c5448029173e014e345868d00a3187476c404f97160fdc11183ee808f00a45448b49034e013c59a4029800200a40238b6b08662dca023c029008e0004029805115b62d640358ce280a7014c028c0510cd1014e15b800115b62e140358e12808f00a42bf800100b201b40238b8300a601fc15b8079170a2df4207846b1cc62afa03fc001012d01e6731812f1711014e01680010bda17d45c48b4503022cc402981ab16b1014e00082b7025e3872023c029008e0adc2198ba900a606bc59c40538f720b946e84047805210cc0e18b60805315fc0298079008e0ac40298047022601e401680f300fe355c0e1802d0a7601641998b57004e00a476d8aed082e03bc0ab407f8abe17bc2ca87a7035e070c03f8b2c81e72b5c33c8e4715c9011e0898079008d01fe2e984d2808f011c56a804f0575011e15b83b70d22137c26c8169023205cc33b80f30e2238dc1e18b33035e011c03f417395ca2eb40d783c31675046615b857f02e619c430e85f281e72e4c0798bb0822701e40008adb012e06bc59883c30aa1025e0e18b5880f300040288b4501fe00dc2048b7d00f219f45ac407980020ea433b8b84806f00dc2e684df078d0146199805080a701e4029809703822b6204bc079005a14ec02c875902260704564809715ca19ac57381a91aaa2b4a023cadd07ee011a089c23d0afe0ac203cc001037e06a40e08b591662046456d402d800200b45c081f5168a01e45bf811315b606fc0d48b591662046638a83a91c0d044e03c8b7f03ea07045a2407983ea2d142aa84910c1e3d2456d81a7166210fc6c3402d82d22a240168b970aaa07d40738b49166a069c02fcadf00a700dc02f83fb00f100b601681f500a607d40798ba680a72e3433b8e47174500b619c8333005a0ccc0298b2b035e01443374053866606a40e08ad300a30fec0298c52809f0ce4199802d9ade134a014c02d1a5d0006000805116e200a425383d3009e103c02c868b1c8e2e6c560867b08d619b45508b5d173a0ad40f94051809e00a425383d30d1e1a3426e86770ce2391c5728bad035e1f2c59d404f9c8e00a4000805116e22e6c027867b16b902f607d814c809f11ac2a284a707a6016434584dd009e2c0c01787570e0202f424f8b0f0902046431a8ac4817b00dc1998e7900a703d40ab4051805200dc02c83390666158429e805316ea044c2cc8b11017a014473c8b3b01fe06a45a840bd80a602f4014411380b21d7c6ab802f160e013c05ec67d16c5013e05e82b5009e155402d817a80a719dc014405180ba39e417180f501fe08dc783402980a2014c01481130cf22d6a089c02900a6014408980510a2a0cb4199868b0d1a1b44333861d0741044e33c8b668053) (ReplayFast.packedGroup 6 0x2e5423788d4825f3894491411396ce00045948113036e2ba2089cb6700022ca408981b116a90466006816b0d221a3c1f283df173e2dec2b9854d0a6d044e07f8b6700022ca419c84df065a136419b80471e9a067c58482bd167e0a845dc805d0c222bcc7378ba7040a10ac6498b7a81fb00d46cd404780022ca407e8b67036e067c02340fd80022ca407e8b551cea2ba40dd81a1173e042659f8dfd124503f60008b2903660674023cae9008e2cfa07bc00116523b5473a8b9f03762ba2079c109021a0c9c0a540e5801a3b2476240df86fa1aea05ec00d013e377a05bcab1143501e63198cfc80371dec3b7400d801a0614428400d803600343c3405b89062ec200dc01b10a204bc22885210036214402d85330c7e01e202dc113001a144c02d86d280f3044c28880bc8037142c1d4844b107100362e7800c802b09441ba8c96801b006c00a800d030a214405b852f0a4234141bd8857107e358c41281bd02aa170442e80790b42037c77d884506360f1c24a884a81bf005442b8185016e218c36885d119f102fe1858d7a80ff141c6be407798663e5c65f407186f209942c9401f814207f200ac015030a3af422484c101e500560c2885105ca0edc00f801506f6055409d8449098631b2036c1731b0501963608d90801b173c006801b830a0602006c1bd030a0ea400684491071003603282c100ee061422f800d003602cc08c80710a4214cc31f88510a5e170c1ab8529003e01fc3e2812500da2a2c3688397017e0bb43a78409198a33a433c8cea817f02dc00d83570d76003400f80b30f8a04940c28851071614bc0aa8d6305da074c3048aa5092a0f1430280e517e901b60c2800d003602cc08c88510a5e14842e180b7073e0c2c3cf8d9117fa30a4072806c80ef01c46a6844b00ed01c60c2852f0a42170c1ab8529002a003406f8d4d023201c4368826b017e084c65e8d69193205fc0ce8c7480e3037c0388e49076e02dc6a687c507da3d4a038c0df06fa0f0403280b70a5e14a400f8015001a006c0928625055a37ec03881d281bf061405b837b1f2a0f04368805b1df613fc0aa845f040e0ed205fc5210a6618fc29785c3016e00340c180df1a02330463b80bf19f901de0c280b7076e117c07b80fd00ed0ed62948521002a003403983e2856f2f540d081bb192908d6729833a82c736540b181b1036a06746454163856e067c540407f816e0edc00d8f531e1d01b603f806c819313a404bc7890962311203bcf531a9501c6064823480db204c40688010b961fca035c5a51cd50196345868d030a01ac032809710a201b421f8899123a248448c85070b4639ac6b188be80db1a2c346818500d614bc29085c3023201b2035c4490886019404b868b123a2264035852f0a42172448685a707dd01ae035868b030a14bc29083fb0b8601c421f811880e31a2c346806d8da22e9a035c065012e000444c806b0c2e186c3078b29174e076c5aa406589b214a4032840707c20fec03880bc80cb0cb4199868b0a5e14841de80650406170a032c3bd07d20f3426c83b7002a00341dc83b5085603c40b1806507ba01da032c417000202dc1da806516e62d0c58d8b710bde076c45484531131019605b83db0a8600045cc8b1f169217c403281db00d90f6e000801507b62c5c0dd8bf115a90f6e00081b503822fc456843bd87d20f3426c868b07720ed407b83db07ee10ac1de8e4487ef14bc29086150b850ef619684d9076e00541da814b1c120ef441c43db87ee0fa4345852f0a42114c2e183da87ef0fa421f83cd01ee0ee41da83e909b2167c2158e45065a00541fb8e0902950fde1da83e90d160edc1de8899123a168c221891887d30f34345852f0a420edc00683b50b920fa41fb83fb080a112479083fe880b1a2c1db83b501ea116c1ffc3bd121a22642d3891c87f70cb419986170c360e9a1fbc3ef0c2e2e9a1f7c1630c3a2e9a1f6c00d003603c405943e98a5e1a2c29085c902320f6a1e6c0b7114901de03b83bc830b044c28a818487470ce41f441858226144409781848593351471c41858a4214cc31f80bc816f02dc428844d079902f605e818485870dec66c42b798f2068c650427784ee0dec77640b7879a0b9405b82b7121211440b08812856f141c05b83ef079a181c2ff82b705ca17341db82c31d7a0b2435887df0ee6143c2538c6c85930dbc1b988e48587141c05b83ef079a181c2ff82b70592143c1d181611006116c16143a3896223e2164c3cd0b9a1e4468583ec816f02dc1a983f684270d4c10942b78592395415b40b7879a17fc30382e50b9a02dc1d18834816f0f34305860707de01f405b830e87ef0f3430586071cb502de285801f001a0ddc77683a706ae047c05b43f198c631bc0d48c568747218c283836f0d620e8c1f88e5510b90fc641587d91a1a309c42243ef88860f321f6c6b106de0dd42f088ba846f031411b41978d82357206fc19701bd046608c895d115e169449841819032060442843eb849634ea1f4c00103fd0ef61de8cda87c7162c3d243d39a1a1a521e6cf910a5e14a46b185ea878f12dc37743c5803620043fc8357078a14046738ef8878b044c42884b7100e14bc29085c100f220341e686ee87830d5c1d043bb868a3a321d4c3dd07510b9617287c902c21f9a1d4c4c3012d0e8e0af881885db12dc42242e58bba))) (q (ReplayFast.packedGroup 6 0x59631a83bc81d307c40d98c8103422f7a071cd4106a60d5c07180e90736173c0b242a182d605a41f841658fd21fbc291853502d219040b883ff18ed03a6074807d0a62148c0b5816902c601546338c8d033a328a074c16b02d2058c03e85310a4614d402a8f890016007408f80e902d2209c15082a518e103a60b48827187e310c1518c3881c735041ab800b0032035c057816b02d2038c0748165182a317c63f80db186210040d18cb48803002c2058f2081d314c429180e881c735041a983570802002c00c80d7015e14c429180e301d3170c221899a81c7038c0748c01086e05ac0748c0f02da08cc611820d118a057443444018016006406b80af0a4614d43208409085610a40748c25089a1002215c5310a4611342e144298812148c29a86410016006406b80af182a32e420083c70126023c22a88768813148c29a86410016006406b80af0a6217b42e18409182a32e41e3808f10da106e31a8884881314c429185ed0b8614d432080e904b60f1c612440582da05bc1aa833a8803237431a895a87ff202431a87ee87f70dec1ac8d40836706cc0ce8bd287f3209c08b8814863f1f3c3e9871d0dd63e0418f839087ef20c40ad881487df04a408a43ed8a62148c68283610b82243a1f4c16b02de37b21f3c8850b4621920ccc16b02de06621f2c00b0032312c20980b287c72194049887687c3209c17b883087bf1a2c1b28d4087b7148c29a8d8d0a46002c0b6801302de0064107833b06ca375a1e6c6d91ab10f1e448863511550f16413863510b10f0e1b682e0877b18cc46a43b98b561ae419383311ab2135c2ce43b7831a1ad21dac6590d650ea62ef86ba86730dec71586970dfa1a2c1ac87d70d9a30b41d2822104690cde0638152865f0e14062815085e30e1400642ed867e2f3a172c2411b550b8e6a98e7081ef03dc35b42d586ae13ec201812b0295018e32c865500c504ae34b80810df902b620883650b7e34f4056843f02563522168c37b0f1d0b1e21b80b885831b1c1be86b6801b055c0068154856313e435b80f70d710ab631a830508310a9e2f285e300c50206040803b001909ae0ab8327029908de27c83650296100c764815702aa020400640f78aea35642cb80f6805b151c236802c81e303c46e4403f807e10a41e885570d4d003600683f8844f003462d4225801a239a109c00d130d083e006898e840f003478d41c1801a3bfa0dec00d094506ee0068c4c8373003478941b1801a3d5a0d6c00d065d06a600682d4819f0034067418d801a3bba0c2c00d0b59060e0068464830300342eb412f801a3b12093c00d1d7d044e006863a80c300340304109801a36e207bc00d024d018e006853680430034010402f8da2048a012c02f004a03dc089802f0212000419683330d160cdc09782bf0a4e018c6b48ebd097d04be017802502261a2c32183331c56397c57a4113805e0424089812f004a15fc01782b082ff3e2c771412f8df601ea089c113044e08940c6411988c613bc5e541138afa0cdc199820f05e10426012802f0002042458e81b916b50426012802f0002042433e8b188213009401781091cea19f40dd8ad6821300940178109036a2d02084c67d004903de000810901ee2c62084c001037206b458a40f78372068c596406f80022d8c592819f1675014e029806f14ea168453b406f8b4e168c5534053955229e42d28aaa804b014c0128e3f004a00bc037805281eb0074092406f86660cb41d0868b0d1a100202ec54900ab18342e14053805e014c0008b1f16ba06c45a4405380022c7c0178b5d1cea06dc56f40518102055a017c025005e014c02880f715bd0146345868d00aa01445a44055800206cc58f405380a6011c0298055047a0ccc0aa805d06720ccc0974053804a0ce4199805302122cac0378ad500ba04bc03d805d01ea392a037c1bb00dd04260d1806e81ef0ccc0ab80f500f5014e029802480df0004345868d00a22c5a02dcb1703462caa02cc1b5033a2cd202ac1c1000206d45684047800206a40da8b14807300045958b1703422b52017c0250c2e1642012c001165201bc5c480f7173e011c584802516f6151c01c8b9507be00bc3a88da300aa2cfc02b87991bf211f40c08bb080ab044c0378b8901ee2e7c01c8b95008e2c240008b29004a2dec2a383df005e1d446d1805515d211b46fe817f0e2a2c4c02d8abc80ab000459481a11c162cfc1e18bb0807303dc5cf811300022ca401c8ae90342042201cc0f7173e044c0378001165239d45aa819d167e05fc25f402581ee2e7c0008b29007200942b98b3f033a3b545aa4039801a01bc5c480f7173e044c2a68e4d176215a40238b0900022ca4348868f09ba2e5424e847f00b2015448987630a6e37942b98b3f0342015c57480391bd62c4c1688e2680b32e5407b8b9f00de2e240008b2907ce04645748b3f033a01645aa41818d1e1a342b7865e82ff13740bf40558f320f5c59f80551bfa2c4a0bfcdfd07861292097c2e300f608dc78340f780022ca419981b503762d545748e0502ad01be089800116521374097806f173e06d40d18b55167e16bc71680f7094101be0238b09025e2ec40008b29065a0cdc2b88de9175e0b14153817f16f611c4550866d172a164422882c700de265a0bfc00d161200045948baf054e0cdc19682c50d221a3c2a680250a6e) (q (ReplayFast.packedGroup 6 0x8f40b68d648163243c0b6816903fa002c00c85b90162035c08f4071840603e411e83ed053e02941238071118e097c3f642479d96091a14fc23d07da0d54123823d1d95091e02e88b6840703e40b68169047a080c14f801f048e106411e82a500b9091e123823d01f20f9414f8203080223ec481840b02d205b400f8871121e053c2cf8907133e1f1c6858d8314f6238a1f2c36307c9100607c845d053f080c4188203053e1134106429f8412100447f829f0fe9106612588fe854b05b40b782a507f5102e1938eea840708f41aa890f08160dec11e820288170d5411e82bf014a09241258804880b05b40b7868d06fa0cea200c24d049e20121fdc68b1f25007e1b0801e81f308f402a889501f2091c3f481dd11190a86298852b06fa36ea052c5310a4605b40b481fd014a243a0dac58b033b05ac150819d190a068c65b419d833a06d464a42a5854a0afc64843f9880a015207ac0f50fc50fc62cf86d91ca907c668287fa81eb0afc41880f503e10f9e32786ac85530bdc14282a887cb16dc48742998532035c0b08eb685df141c00a429f84c2094445b40f984ba095444a40f581ae006427c82ef06ca03d462586c908263be207ac2ef07be0e1407c838b05de0d941ef85310a5614d407a814f070217ac184866110a6217c41083e70ba2340c667869f177a0c3207ac2ef07be0e04177836501f20e2c0b781691d4a31cc00580f481f303e4366883081f30bbc1b280d7053e03e46a3429f85de0a7c15f83df01ae0e1436f429f85de16ec005801d053e1cb46f9807c853f0bbc1b280d707ca03e41ef801d07e20a7c114805a87e323fc1288385116d0f966a382ee87c710041f14367812608e217ec8ff116e174448342ef87ee0afe34583fa81f31b241f24037872e0c9c0b68169006e081407c83810a56148c0b581690b160c445dd423390d222042e88888806f0e241c0859f04ce0e5c1b4823d046600dc22782bf05fa0bbc444815f12ad0bf6440815f12a10bbe2e88ee90bee141c3db887f05fa1bac1a18390857f21a40af88c4806f22dc47f8907089e00dc28388fa846714c42918ce11a0a170208fc52b02da05bc1aa80710fda0dec13889910676011e4878e03008d01c61aa816b00e209941bc890f080a395c02340fb85ea0bba02ec3f100ba148c005801d0a6a05a40908f1880bb08cc1f8838b0a46002c00e85350c82047c1b383f900ba0f1407d8b0707023502119c23307160afc2058ebd00b9102e1f8835b19990afe42c83f1046620541fc82bf06d20dac0aa813910590fe6291800b003a14d4320811f078a0fe21f8c2f5046620541c585230016007429a815b1d7a216441687e309ee0dac37d8821061a048431f884107e218cc40d8241038510261b48d408803023c048889a846708cc40a815b0f921f8a1fcc0fb18810fc60b781691c35069e04781a6857f13dc1a1816d02de05a41ad82bf057a18bc088869903861f4411e86e917f607f21f0c6eb1b5508ce40a82330a6a14ac32f816b02de0f8417a838105dd0f8642c885f108e0dbc1a1816d02d21d3467f823d0fb234344cf8d1d0b3e056c1e287e31a0e1bec40d8241104108ce18483e112c625344758651046624fa1f0c36f07c233fc42343e78c9e20b21f0c8150fb234340ad83e1018e20244c487fe87c3004c00e813b02a50ef63618ee4874f192c6f1423389de18cc2568418841b1f8c0f8c161109907760b5816d070a385a0edc5070d6106ce34481c70ba206220a7c68d0712350207dc3f91081038e280814e80bb0f84416405b82d605a46318cb11949016627483ca80ab0dec291853501c61a2c19680550c8201641d383c50d1614c40b48b2516a2076c5d1805d036a2e6a02cc16900aa148c29a80e30d1619041e38b2516a205ac0ce8b3a80ab038c19683a100b20c2c07180550d1a22c40b5816d00b6095411f880f1c2e233202ac5350d1a14ac33085230b1605ac0b4805b00aa2cfc0ce8b2880ab1a2c298852302d605b40b4860100aa08cc07d8b23162a2c9c106864f116903ee0b5819d167a2cdc32781db1125016e29585230b1605ac1de803880b3038c023c16b02d2011c02d8b48808f05ac0b4804700b22c7a074c1f11156229c2d0889a81c705b40b780e306b20cea071c5230a6a038c07481dd1a820d4c1ab8641001605a400c83c5036603ec05743bd8016004c623439b82ba0f9a0eec16d02de07741a9833a83bb07740b6816f06760e6c291816b0a6a05a432083c7198232740ce8c7683bb14ac29183a103ba0fc42c58353112222ac1ab8865077a0fc60b5816902c50ef60b5816d02de01f46e986c50c02228469c88b104661f1c283888d1a160dd46c186af1d5e224a0eec3a106ae0d4c19e816b02da14d40b4816300fa3e241528dd30d8a180411981dd11be23240b8823f060e31620eec82702e205a418381dd083631a2152c16902d6058c151c52b0a46162a0f8c1f112b6169449641f18b4e168c49441dd909a217c283813d02d605bc1e288211a3a071c1ba87c70f36342c4168eaf0d5d06ce0d981df03ba31820d9cc0703b63062074c0e3036603a40f841a782d605a46068bb303423012074c353034e148c0b5853502d2190407441a782d605a41e38be103b62f240d38c5683e30e9c0d9c16d02de0cec1cd835302d614d40b481631f1205a40b583c501d1) (ReplayFast.packedGroup 6 0x11c00f8310808f00040b5816902c614ac291804f003900b60058019015e000444a87f510e209540d3401f803a0004295805506aa011c00e8001072a0fe200ec01d000214ac29181b4803b0074000801f07ca0154418401d8002007c1f280550016007402b805b005a0c4c15c85bb0241015e1298070803f000402b805506aa243c0ea80a302d6002c0b6801302d201c40ce8be100e6007c05280ed016217f403b405780ae03d6000807104a6095411f80f50fe9015e02b800100b5015e016800102da2d54159402d800230f40b5800102d22f8402d819d190a318c2958523002600742c78e0107ba10341fe8cab196632b401680570ad61d446d1859907ae37e4624847d1c2a330a07fc3751a3503d60ee88b681d3147477240a3800205b40b4876100a901e61ae8cfa80df071c7b74037814613fc063826a804b022c6ee400180de0004298852302d6009403c8037057e09c41ce83970b86111407481ab1a8100de012806f006d01e6012806f073e00de0008d631dd600dc13d402580de0004295852302d605a407f844b0b1a0092037c4510001009615b8bd518ae06bc637400181ea148c0b5853500f200041cf839d072e35046668647078a01ba000c079000200940ae881506f6053a012c02500f209cc298852b0a4614d409d844d05d504ee03c837b0276053e1ab81a0827701e40128f2510be009403c82730016006405780f5000209b40b4814f06a604ec43488b3011e05960b88c0a829f0dec0d0413b84e608f4291853502d20e641a9813b10fe21b4220864102e2106c1f18c068277071c047813b029e237c46d844102ca3a24469414f838e0dd43448167183d04ee27b844d12a903ee2748c45184d01e612380f510b220c41a28025047a01e409d8381077a217c423852b02d614d40b7865f01f61d3209dc847068a004c00e813b105a37dc42f8d630e2620843f0830907c101e675e8841061220b4277863306d6070a012c853004a03d442c402580f20664012800101ea067c0ad881506c2053c369419f8332009400080f50a62148c6b188b7033e0d8468285c111de10ac2d084f3011630840a78906833f00941fb800080f3009400080f5047a01e414c805d10e20d446b181a30b9a067a0d1c0b905fa067e3df844111dd01e607a80250332341429185310b8201e41a2823d02d605a441d85a11a1e31d40d18c9880f323bc2d085230a6a23cc31f807883330a0c012c00101ea00941ce8d63063a0d54005801906ae02bc1a985230a62170c0cf81990245067e2918535088219041f18c2b1852168c1e341998a6214ac2f585230b860e6c67c815d046500966b1837b1a82101401285310a5617ac07a816b03c2067c0cc81ab0b4210fc49985d1118106662988523087e1702000c00103321fd41c9839903c30e7c0d0c16b0016350459f81e102aa068473c8ae88333000417a820d01ea08f40cc836b06da0dbc3f887ed101e350c6fb822b05ce36220ccc80510120d141c583910e92343414f8809068a3a343fd8d050fd2168c22a8d208003083440280f5047a00040cc8ccd053e1fd429185350fde19041ff81e3060a2d8c20441e38fde202422983ed09e607c43f44199841a201407a880900021fd411e85310a46002c0b6801300320c9c19681990b861fa413f85a3053e083c3f781e30fe20dac17041e38fde1fd440483e905c20e341ed83ff1995066607a800106c20a7a000c20d100a03d4150839d072e06643f7800104ca1fb40f18405101d078e298852b02d61aa42f585d11a82067e0f18b61033e2ce2000c805101214c429185c30fd2168c0b880011a8106661cb839d100a03d440485310a4605ac005816d002600640cc85c30fd2168c10981ab80022d7c0cf8b3683330e5c1ce88050a6214ac005816d0026006413287ed080a203c2f585d103322d8410941998fda05bc0b482bd100a14c429586a90ba217ac1bc8187033e06ac3f88bc5074606621bcc16b001605b400980191672084a150c20d100a05ac2198353074a0a841bb837d06f21fc440787ed0ba2061c64d44338fde0834402852b0a46162c2c283071991083607a820d04e61fa421984350fde05c43f785230a6a05a432083ff060e31a221ac43302d6002c0098169086a18640398bba886b08341a98f6b0867083413987e904da1fb40b5839307320e7c21981710fde0c2c3f88187167e3502219c1e11a81083611e80f5086a1fb43fa820d0fea2024758880f06de10cc22ac4ef0ffd114e40487ef07fe0c140e1443581ea0a7c3fa836d0412202411e82791a0a1fec279843390120c240e186330ffd10ae0b6816906c20812214c38507f510661348d3e882713a431a8da90f11102e1b2862c87bf0024002813a8773141c71a42b5822e0ad2152c24505490ea635e83b8874700d473c423787be08da1c3c387075102fe1bb80be869b0cb41d1400180022c820f1c001164507860008b2883bf0d1c0f141d783be075a0b3c34d03c1000e0b3800283d70dc40f541898d120622200c00f1e7d038668f80e0844f0d7411343ed84b23ca2158c3511d39019e1c28066843f000410f42a5869e3752108c371042106b60b781ac84070d641be80f78d8203dc032411f8d7a104a07cc6bf056101c611e80f900e20f9415240718406047c038429f80ba1fd208fc11f1041091e1068830823f))))) (q (q (q (ReplayFast.packedGroup 6 0xf442a9840a81d7006c0c188fc80d3061c16c405f9bee351c75280811a85006e00d8861033e03aa014c4371b25006e0758069003600a409e84f1035e12ac0d481628053110402f80eb005205b409680bd10f104b602f801b0a1203ac096876b0f0202f40758069088e0ecc1d788750956053a096c19901d60eb41d8841d083e16842cf85a70116159c441886706aa09cc0968cd882db06c407540298036066427c8029094e145a014c0eb005218bc2848069075a0ecc1d784730eee1e040a7c1a9090d017e00d80eb00d20eb41d784e309da13bc02f844110f224bc7248029022218bc0b687770f02053a02fc06909de13b40cc84470956246c43a8ea31215006e00d805f031a21f202fc06909e2006c223891501d60eb41d984b903e2252c014862f08e61df43b4805f089a251a0ccc0eb00d2006c22386cd031a06640d18914833306340cc80eb0d9a01a422381a710ea221c25584ef0339069e0c6819900d213c40d3419981d61b1c36680690036111c4a7891f12ca222c0ff84ab1312066402f41b1817a221a0d3c4ad033b067419081a6834721f40f8894a833334343b2406980d223d40cc8941033f364c21b86fc8333067c0d881a300361a5c05e812910fa06646a787db1ac63d1c43541b180d223d20d1c01b0a1202f443e419f80d223d40cf813d00361a5c09481a309ee0ce442d41a982521a5a0d1c68907660ec428487850331067e00d8934833b1a241d983af076214243268e2e82c71a242848162803703ac2e7801b0fc9017e1d683af0361006e0ce883d108603ac02f84a7075a0ecc00d84ed03461df423a81110e5a06d40cf81a8836b060444341a381d60eb41d88771083e022c0488567102d006e27680eb00be129c1d683b307621f5c014859f0c5e006a0cec84300be129c0d1819d034606a442d877d0ed203ac02f84a7088e2ffc1d683af106e06c442a41a989e203ac02f84a7075a0ecc239862f0052216a0d1c18d102d06061d683b30301063605e80eb80d220ca02fc05f017a01a40f1844d00d21104478844711da017c4808d631172094407589051d4a04440d488f481d701a46b188b909f613cc0d187b301d60cf444b88cf0806052c7ad809b0236008403940eb8696068a02fc069106611040f080eb089a215442d805f107903ae0da8441031a111c43a8879089a220c075859f0b421f5c44340eb8b060eb41d783b1083a1dbc3b687670f5a0fd40758f6483ff1b3c363895e83e312e40ce41e3889e1fda0f0c4f90d9a145a0c6c4e30a2e01a40c686cd10e613d4478418d831a221c27a892e82c70ecc1d7816283bb111c25f41a98b060eb41d784b907e61d943b387790f5e05b40d485fa80d301a4220883c838300840a940ed86c2359c04d814b014e03b20dec3ad0766309c31c8dae80d301a42268854837304a419b41a98b3e18bc205401b883a006c2394069835206e4223806910ea06ec4458d6310d6093c2e885830bf21eac6858e771e7621bc75e887c837706ec6a14069835208dc1c488610352351c0458237070a13e42f684170716111c03481bd049e113c7648ea51a8e0d9434583ad075e09fc77b8ab301ee3c3c0398dbf082a138424b803f194d06f61d688bd037a223a034c1a9046e0e1420b88231a8e026c11b838107123b2475284f9088e20bc1d683af0382046c0528bc100e604dc03486630c9e335a0e0c5d1049e0bfc73b87dd0fc21b9c37585f91de2160c19f88d0835306a40dc888703ba0704276893a83bb06a40dc888709f61dac3ba8d0b0e42077445685a5068207841358d63018e232c1b3880a83c322b40458e691ac6232a0eec4fb06c2359c04d814b014e03b400688cb07120e044b28e7711d107061d683b1083a107c2d2808b1ace22b20dec5a504b210847b287450f6906ee35f82c68373056c0dac44f0fc906c62c183f2835f111c41b41ab89f60d846b38081029506a61a284f30345069e1d983af0c9a33fc2848f7883470eb41d885a10dee3a320b1c1630f06121a0d0c9251a4e227a0cfc4f7075a0ecc3198472833b13dc1d683b3131218cc6d7405f875a0ec402f419987660ebc326848a831b13dc2798878830b16844cf405f8b42017a0c1c3ad076618cc2778daf1dc5060631984ef08e505be1a98db082db11e4263847a82d7072c194829103fe106401e801282d316dc35e8e5482cf0dc40c382490429058e1d883b30dc1053e26384c50c9a121209dc2ff05f627c2097c07702a904ae1a08c12824f13a460e8d8281e703cc270412186ae0b4207bc365150500061be835909fa000407b41138002080a040c001010103e600083b681eb000415340638002018a076c00105e10036000800c81cb000407c40cf800204aa05ec00105a902c600080e4815f000405e40a58002089a051c001040d01de00081c080e700040de4071800206ea030c0010371017600081b080b700047934057800206a202ac001019d013e000818c808f00040c240398002060a016c00103010086000812e803f0004093401d8002044a00cc00100c1004e00080208017056c4d44001803205a4009816d001605ac000801d008e007c027805500ae01cc3bf803905460c4c12383810d92083c295801d008e05a402a816b0002002c009805700e61dfc701816d003e0c4c683805d0059015e53d804e80ab011c00f80f4809f) (q (ReplayFast.packedGroup 6 0x17c4bf896b14da309c12787c712fa1ccc10141219d7a25bc1b0815702a60cc4099813712ee04840098ec9014e3d6c4bf814712da18e4088828505ee33da15fc5071d7a25bc0d3896d12ee193c25b8492857b18dc3de42538432058475e8a0104a6350c15e8a2084a73af450082bd14420e2402f8ab9034e287c28589f10276094c20942bd8a0e360c15bc7df0ee639c450b42b3821e3d6c0398057026e00840848120834f043c0d3428382e601fa10ccd63043109ee3278dc31b0508ae2e8824f04563bc210ccbd71d7a1bf41bd80bb1d3238ac0aa8129026609ec06c828312de25ac4be8301030e092c1598ee70172192c2e68218856725f42c2896f06021a340ea86c112fe00c41cf830f18fa2fe4701858b18fe0aac2a785a102120804055897485073af41bd86fd01760554094827b01b23a640ae89a9135a26ec12481870b0a0a0c163839f18fa16442038dcd18f50a0e0ae89bb0b0a3af44d68301191616442038dcd191109ee1aa8283056609cc1d082f5130225bc4b5864f04f6360a141c15d135226fc4d6864f0506360a13dc18704f50ace4c0896f12d625f40c38299849617442f3807e84bf358c10680590d9a25e402d8a470d961b040ae825f14d629a452e85d10dda01fa0fdcd8b00fd004600880050249041e2e68a94802f005c08381fa80b70164280820d0d160dec7248ec90097012c02d420d92f20acc02c820d0532351c22080f715663bdc6958152853325e414c82b39432056c4db429980b208341b1897900be00ec62582a7053229244f28a09149a174473b87dd0dce17e42c18447144d0a9e1c282368547029c009420d841a25e20f2c0930b4a0792150c7a3097a32ca106c20d148d076605581d8853f2b1c3278aac84bf092412f8a9885330a64547826115310a66126825115690a4627287250e561db43b98423099e39c2141c187060209ee7a187da84e3351473b41bf86de06fa136c78b04cb376c3d042558b420bba129c64b0331091e2c283070d0908ae18c80fe80b3292c0138979044e01642208a3280b313cc0ad89b700b2273c1b0801b007627941158a09049a0bfc0e18633147901663d9805881db1a3c6bf401b89f603b2001c01b000508ce05d8e6c84570db41b58a5d150e0d8401d42279ac6009c22680271432292422089e512f228cc37e80bb0426088c2e68d931499087e2d08422843b0d5410e83a505ce35c472982d31aee087c16242238ba2084e2d082510f7e17dc18c83151a29009e0138a4683bf34343438d211b4e132c0ef4027804e25e4106c161143106fe1b68a9a824310547af40599ac62792013ca471ac6292c2748979004e1a344f28f251492094402c89b7147a18cc0908a330b421614676405982ba25e2013ca4b12f22794526837502ba26dc0138a490ba2094417781bf0b460832013c50709d2009c4fb87890fa21dcc3d1850e804f141c51e86331ce21e443c98d0b1a1a1c3c02c8a09004e273a106ca331a0a273a030ce2b00c100c66458bf90b1615242a5854d0a9e32346478c87189e168431a8633006106fe2838e90825f0c140df40518e5a13ec3468d93058210bc31384e0807713ec201814b00760e04028812e840f3a940408d4684071e343258f2a832f0df40cb41ff808e05aa0fac501044507c65d281e39a8a360a072c36301c9076627e8d3d082216fc27086231e46155c6ba800908d106c61bd868b024203dc0ab419d868a093c3df401b803606c40af883303b2006c0d8815d06f606747758810833b06740d883b30762006c76187d91b0620bc75e8848833b006c0d884eb096206720ecc7c9003606c40ae87e4837b0e0c32b86ba836b17541d441a98db6048a00dc01b03610566010815882db34d4154414f813a02a400940438a961524205401b8086006a075c3a70d5d010e25b88428037053c40b80eb036206d4424801b0fca141c0b0883306f61bf47158155108604cc0b6882900c220f421281a88037006c021881d02c70d8465d4043803607d441e85070849006e28386a90d12173c00d8043108605b4414810f0182054c0ab813700420cc40578e9280370444421869300360eb40b186d516f106d640b81b50342216a0dac85b01d606c440b81b5106606f40b08ea70fc906f6283868900360eb41d983af076220f4273850f0f221e4c39f876d083a167c2058e8f16da0f645b441b59d4a205a0d8c01b109d058e1d983b109de07641d683b309de11d2075c14f102e03ac0b1885a835f022c73e41a18dfa0dec6a38ea5010205520b1c163102d060e28080c702a609ac764809900410606280811281d7006c0758945129e13a40c188f706fa38ac49a81810c6606f43bd88d90f9a01846d281a1124a168406c89468307060c49a40eb90c203ac0d7816d108506be42184e9030218cc3bd87cd0796350c6fb8133105206a640e81a79eb6015a0ccc6b70d76177436d40eb803625640cc80ea83470e1c36d41998036066479289528333006c0cc84ef1271066600d893900360604319877b0f9a0f2c34a88a30b423414493418d9c720904383410f88ce04cc08d810e81d703ac49c40c382a6030606180c1002505b627781bc829f006c427814f09ca210a0b1c05f10c1053e0ce88611bee04a400d884f0a0a0ecc1d784871a9e1e54287412d81860f3a01fc3650a0200fc07180431d1e) (ReplayFast.packedGroup 6 0x5744be43119ce226d217ec9bf02ba173c4c041598066056417e81a11352057413b896a85fb056415d80cb13d627b44e08507084a1124178425b9b3a25aa0f1c9ab02ba25b20acc03303c61b2c1bd81a104ee3af466c80b502b2096c15542d9937e05744c0425b85b20574049825b13590b664b3896f012a096a155c96902ba269a0f1c03305b23af42e781e313ae0bf452c41e389ce078c5078a43096e01b20f1c4e703c61ecc4e282ab00d90c1e4eb82fd8f66260217dc9bd02ba25fa0f1c96f03c625a2172c50702e61aaa16cc0cb0577173c01942ab896e2732149c6d107490a3e2bb8f1c84f316842d289d484b7061c608421f89763a2a0f2c25b03c902c6279821e808702c406b804280df091403742278d26089a0d8c5cf036105be1bb816e84d70dc41f341d78d0e075a12ac341063d08161a682aa83ff0db41b58a8480c71af40da835f0382007426a86a10b62007c031828e83f70db41b78a9683c7078c71c41c186be007435141a58b4234820c1c4e709ca28c209bc24113a503562e680d4820326a44f5818513d1038e1af863d0d4103562d280e28083007435040358b4a3ba2019c03302c23af40d2803513c225ac4ed84e71dd60cdc0c1809f064e04cc09b89eb13b2278c05782f7050a0c8a01ac1a51d7a00cc0b0803501aa25d42738ebd12de017c4c082c700d900d675e87c9018e3bac19b8183013e0c9c1988133026e02bc74981470042010401a8101047a112c22881c10a0e07ec1a281ff1dd219142cf85a3040a272a0ffca4113f629b450641fb8a0e290c5168a5503f6365a0e0ca1114b227fc5368a44834b00cc0af8bd70f9226fc4d984e71d7a26b46e6806c833700840aa418d86820b9206ac0cb12d625bc4b4897512fe0bfc061c345031903063758ef0813f043c061809f013203040e040c3821e03f40618021018201d2019cebd01aa00cc3e48a2081fb0d7408e814681c709142fb40d58066035427584e71346060c53040d581c62802019c03312e101b6283806c806700cc06a8a1514023b942738a2101c7141c6c187df0ee62ae428740d5819605844e38a1513ba28742d282ef1442350c5eb816101ee271c069ca1513ba1ecc50f40b181622a4c12d8a6e816309441218a7c81130bfc4ed407582ae0cc4044826a808709841ea825714e500ce01984490086142c06586db01ee2f5a021c0330a16112413c40338526142c05880430a3a035436a815301a601d45eb803304a9010e058829301fa038c306819b0d7a2f5c280840b0086132426d843905b212920cdc0b10a1637dc36a40e381fa02c40ff850b01c60bec0cd8ec081fb02c40a940e39abe0bea058c2930a16038c06680fd0a3a02c436a40fd81c6033414981ff061a185c058850b0daa1ea40d240e3826e0a4c28582bb0a3a035436a807501fa00cc0718bd685770a4c28581ff01960aec36a8607060e10f47a982fc860f142c24b842d151a2f5a17ec41517ae0d9478742fb861a069215dc30d0f52185c0d2c07b03490a4e2858eb902aa142c36d8279019a02c60588bd684f3350c36c41ff819609e20c7c1cb031d056674c815883230ddc15d41599c7a3d840ac418f831e0cec149819103fd056671e8f3502b10bce54f865d087506560aa813300ad064e6af8e991a26064c0ca8e3a85e3278c25a89de85d71374315833a85c317941da40f581723b9c32a80f485b315bc55d40e18792155c07042d59d7a25ba169c1cb08510b4602f86da83ef07dc20542c5849a09844f4413b85a204ec18289ee845f08bc16242d182762802163c4b712ed0b1614582f2857f18cc23b427b813609ea081c05708ce040c24f42a39af200d4207427b814e0082044c4d70111095601a80e284a7040c252421981360a8a103c4b7148904961b084d508ce1c2c0a580a70249080e2dd840b0b6e1b6202ac38502ae0554099805483fb193c0f541af824225da0d3cbf91c05048625b84e70c6616846d287cd0f9e1f443bd87710ee6143c26784cd084639ec61b40df860e161437840cb9d7a08641b08d0501be0e140e5815702aa032c1038021014e3d6c0a3870b008213640fe8205067609a4324832481bf086409080df0342069c6828ac312ea25fc4bb898101b225f42d084b70c661a543e687cf0fa21dec3b887731ce2133c2668423035e11da0d3c6a903423af42858255057e0c3a06fc2190242068437e820304a6296452184b7034e3af40d08a0f13d60dc4521837b02aa04a437e89fd05f618dc142843701be192c3e082d684a708640908d0503422b0c1bd815502661bf475e81a706f6341402b80a70f8a0444129827b13e627d44fd86330b4216144ec825119d909ee1a586350d321f343bd8de7140e12dc61b84cd01f5080e090837b02aa04a410c81a11d7a142c354825505ea0afc10189eb141e27f41ba828504f50afe0d386fc84ab0dec54583c104e61b42101c37b1d7a080c129c273061e0f02101cd05040627cc4fd825513b1080e283837b02aa04cc37e8ebd0406276c4f18373184e1f1c07d8d0b094e12d435789df00ae192c6f180a709aa352a101cd05040628c412a8a4084070dd4283837b02aa04cc37e850b184e1f1c685807f0d5e192c02b80fb014e129c63287091a95048612982191a0a3af44b8897512de139c09082bf1302080c0d3896c84070e244bb8df70252))) (q (ReplayFast.packedGroup 6 0x2722024c27f01c60734024800b007e278c223808313bd01262d2827f039a021405a80e7039630542e880491bb2305a042c5a509f21a2c11b836501ee351c0a983811e1e022c20080850472138438c84970f5a035454a40e3839a1afc17480b501ce306a060c74705fe04aa041c3bf097232ac28a8ca880cf019c09b8a1c80cf093c12289c6805b28d4033802d01062944060827301b2294c2e7897b1cb20dec1aa83a105ea13cc1ba815702aa02ec09480e31416193c26889f900d21cdc39a872902ce071418c82050b3e3a02071cebd0c4a291c2b289f88183020c5288a3513a20304071897a810700b41bd80671f06279c13b897b146a1b2c66c89d10166294c0aa812902ae02ec0e38359074a0bd40b580b50106282c0c3864f052a059a059c27d01d9020e4e8809306b20dec1d28ebd0616291c07689f902fa294c0b8864d1dbe3022016c067146a020c52884f3018205e40168a1b14160dac4bd8f69147e18cc12e81c2805b25ec50d8ebd148e04c452980e313a200b44f3824d016504c675e8a47070225ec2798df71c5604c407189d106c208640a38a3f02223b8c3198dad1a61038e3d98e588183114403340b394360d147b6874c8107286c03380830b6e11440bc897b02d23b24752840b14a618bc0d78a0b1e2e0abc16989e7049a044406087470e92342c39787130552291c15989f8810727443458a1b00ce28d4071817912f60d9407b8d471d921404752809304ae2acc77b80b30222020c04281b91caa16ec2cf862f0e3627e454882291e2e185465241b982a63bcc69540e39ac627443e48a5313ce286c7b6818d0e8e1ccc53d8a0b0c9e06e40344067946a019c071897b0246293c72c897b04a207dc0e98a5081b713cc2d0822301b630820e9c4f30b4216140e98cec83ef1b0452985d107d61eac685837b1e7639dc0fb815483a718cc51f419d8fba1ca43ed873503f9038e2e780679ac6019c0bc897b012b02540f940c19b560c5c19f89f90566046c52383ef00e50256168812280cf025451a87c91436293c4f38a5301c6293c52989e7143626e41a18a7b00ce3da406087e081c71744670819d14a102566b18a1b13a20d045278259146a279c0e3809501c6294c2e881d3031225ec53d8a0a81c7279c4e88a350f9205e44bd805f0f66294204aca1b0682293c2d287170f8e39a4071808b012a351c4dc4263935a194c4db4235941e194c52542318c9a273a101c64d136d074619581d11e1d02be1ae85db023602bc0a641f7948e04e450541d3812616940e986fe80cf286c1b78cff148e019c75e89e71cee282a0fac431091d005600a81d3898a30820e7c7231a16071c2e8818919fe01bc502829b1465073612c826112d1072e51081c1937e056c4c0418f86122772044c08913b9002e4ee800b12d505de0bb89dd058a25aa0bbc24f04a225c2073c0e7012602444d340e792ce02544b440518d8e0b046c9868d09f60144073842f091903e61ae896c81a7358c06940e3949e29441dd8a1a801f3b9c007866481a303440e9404f8d7a06d40e0851b01f1007e32b804f003e038a00ec68d06be2a44360806506163b9c2cd865b009e00740718555066903e62ec80f8802f1a2c670801682d71b2c0fa816a801f02e42ea8eab1dce0e2434686210c52098c19d81d31e06003a0b5c3650a021a2c1bd827715163e1407b8f0f1a8e0c3c70c80831c1d00b6134838106c2072c016404380862652007c00f05b504261aa80a106163982068c08701a103b61c48e2b1bee350c346835900ca3994043823481a33dfc77d40a18d1a0d6c54881cd07060a2c0e7817702ea013c03b8efb045e0b6a035c1d100d5011e05083611eb61c2c0a3812d09b2046c0848a90805b034407685b3008e00b479e40d184d2072c1c0836108320d3404d818f067608c4068816a835f0e0402540c58c5e080a025c68b0a023b240258ea48133033403b40179a8e3b2400b809900ee0cba052cd6314b5005e6a380991d4a0d942808381025a02bc05280170b5607da033c0c51c7a072c133806682b325a40b089c682430d0419f89848067358c019406b86fe36c2019c03300d60df409082bb019609f40aa86fd026627844ba8a391586272c0ae81c704860d3c4d98f25146e28c42d186331a2233b434e85cd032a15fc2c1808b0d7603f451187c5092a126c151412180d600cc15d830706ae0604792812113d605644f4412180661bf405d8ebd00d60aec1838f2503020d5c065831d0242071c2d281af12fe283c52180930522059a090c9cd024227520d7c7b3035d0c1e065827d04b6032c155830705f509f61be81550dfa1a341ac86c1032e019435b80870cb20cec085806304f90c1e273834f0b4e1a6c3d987cf12ce1c7404a8e6905fb3c9418942f1838e091434e41a7834e31f2075c2fd0e3e39a2035c0eb00d628ea075c06b00660aec0658ebd12ea28144e5815d1366068451c8a31069e07c2035c06b13da01ac01985070576032c75e86fd13b625ac4e0837302ba26a41ab81a11e1a27ac26a8e39084a1f1c25382f11a1603aa0acc12113c501ae0ac803300d6068437e80bb063e29642e780cb060d0c7e0d085cf01960c7403f87dd0e5201bc4b4822313a90c7652a897d0f66274a18ac12114890bf627387730e8a39fa035c03305fa056428382bb01960aac03583139376) (q (ReplayFast.packedGroup 6 0x2fa03dc35f0799008e280812d015e008a031c64d0f863d1a027c6bd05c2018a00fc1b50d7a013c6f0865b003d01361a282f703be3aca024c36f045900b60fc870d056900a61c18d7b009a0a3c35d40239caa079c2dd400b805a002c011844d009200a451b8975033e28ec75e8a051ac6034c4f04029809202f437e8ebd0052358c34b807d018604cc02b812901aa02c44dd8a0d13d20214048864f148226243e387d10e661ba40fc89fb088e03840ba8a2b00f616441df8587013601a2058c0db135204044ed80910f8e1f3c1b9864f1a161dc435784cf0161035652a8a0f13d6034e73b85d104a20672061c97d12ce25bc4bf896b0b4213d41a882710d3500a637e8697017a358c01489bf14ae26044f6807d14b20d441288d0f0b06111c517407d8d1613e40fa81e080a3094407f4049889a0ce40248a3900b228c402880bd01aa26ca028c04914620ce451c805914760df416086c700a2192c4d98351174a12b431987cd1d0e1dec17a82b5074a0d4c4f940498672016405e80c300fa25f452089bb14aa1a5c094804914ae0306284864d1d521222024ca551376290425680911b260b042ba837b1c561a5c6b1821d009101f619c80bd0186016403e86970252034c3aa85c7016a039c13c8c2880fb0ce405e80c30182138c02c837b0dfa358c05d80e300fa26044df89ed06a2094437a407d9b260b042e6864b00fa25dc10989e280fb1684319807c81c700a452c407d8d2a1f343728e4f05ea01f41d2823d067a1efa061c05901861b1c52b8a411376295406ac50908c612b4319864d1a3a1a5c3e381291a45030e06186971ac604a4069c5090c9a034c27985a101aa122431983d30f0503564bb80db13c5034e3268509148627ac24486f91af9030e363898114b226fc2d0899f0f9e1b9c67a40c183ba145a053c5d10339026e5f481b718d502261a8834f134d0056326801480a70d2c1a889aa8093012452089b5139a278c13c818506a239ca024c2c10c961b1c1be8633009218cc2e38e8713120bd43e883a50dd20d4c0fc864300a633f2024c9a909e626ec4d3827905e100fe23182be80770b2467f400b80161134016401b86de05fa00ac64f141100367ac8e38801700b400a800b146e285401f897502b626cc50a897504c213ec6b3801b13c20d8401d8a050296026c053800d071228ec0ff80ec807f28dc37d89e106da093c3e48a7b147603b4502400b805a00540058023143a00fc5108d6313ba05dc2e88049041a3af45008e770fba1b9c2fc8583088e284a024ca2106ea28742e88cff0fba1b9c1f5403f943a350c6fb8389035603944d78a1f0b4206143e786e71ac605dc060400b805a00540618023001625f452b815b137613ec00d8d6706c2052c4f482c5014e00ec50682ff007e292415989fb067e0a146d5826b0e8d00fe17f874d062e0cfc08a804913f5002e6b18177007e083475e891101a627b400589db011213ec6b382b30c9e09ec05389d902a6055419f83330722040c4f1874b094e1b9466e40d39ac63af448880d301c60354076c2ff1cee1f8437587dd0e521f6c39a864f1de20c6418b8f6f04660b5a071c4fb1ace09ec053815302aa01cc199843101e5034e75e81c1142213ec6b382b305fe09ec053812513fe054c0aa833f06663bc40818253148a1d2c253864b057900fe6b18177007e27b400584fb1ace0d84053803b0296276c044874d062e0cfc08a89d9009304a408d8072807f358c0bb836d007e33fc28487e10dd6012406940d592de056c4d640d386120db467f87e10dd61f6c6a785090c9a1d3411583170176054c09481150912281a024c5d10702055c0aa80bb035608ac07f838f060a071432280490d160d8c548896d02b626aa01fc47d1ac607041b0803b0cc6284432880d3068a2964223803f148a12fc3ae8a2e81a7284417f836d02ee111c06984b301a6160c3a6839114221d2c3288bd081a728bc501874c818700b400a8d431bee06ac1c48eeb018625f40ad89ba8187350c6fb81ab071203947758049068a358c0bb85a11d1a1f3c37380c19eca111c4b9409386123bc2024c9bd02b625fa00ac02d002a008c0248a37010b1a4c18e8d6313d1012600a86930092271c041c0d312e102066b189dc8093005434985c7039a01244e589750b46056c4d980811ac609fc3698cbc810313ec4e585a3039a350c786835d13e60f0c6b189e080930054040804913ae25a406d8d631381012634985c70091020600a83450b42073434985c71a8637dc024896902b61efc4d385cd09f63c3477d835d13860b7c31a83050c86332a024c0491ac60d1474685a1039a25ac049818f04a901261a28e8d0f9e1c742d081cd04120db43d980c304720a9413f808b01ce2d2c20181d701f1008e227802c802b005451b8a1d13a62954227897d02b6095c4dd82a704fe290401f8447010628aa00ac44f002a28544e58a3912ea07341a0815b13660a9c11b805f13c20da41c08a3b039e03045024015889e012450f89d504f225fc0ad8093137a008c52c8015007b358c4f5402389f6113c6a18f0d06ba113c50f81cd1a8637dc4fe8d63143e27541a085c704fe27ac5a58b4d182a0db40e38023010203c461d803d053a317a024c049138e25c42d28093037628846b1801513b901266b181cd04fe01244b4815b134e00fc4e684470106) (ReplayFast.packedGroup 6 0xb9201dc50513e200e468284b11e8e2b0c0b9402b8006078c0158003001a06c44f8402b800600ac0f1403997fe05aa015c003001a27c41ab80c300b627fc4e189fd06ea00ec4f9802986ae027a011c1291e9d00563288066800700543e480150712142c01c835301d2000c0658df71c5604a401189791ca225f42c2802b005225ba015c651060201a439d86828047350c05d83891c5637dc06580e906a6142c00c815d008e26ec4db8585004626b4014c30b01420424014807d097a0e8c72f8bda8047194418080670f7500666a180cd071238ac6fb80cb06a61a342858f5b0146399c25e87a3041e01dc3e287a903d21ce2001c01501d200e40598d431bee02ec06680230032010c4be897f12ce25a44b78245008a1a1c044813d038e0dc43e387cd0f9e1c8c39e86e50e3a072410a8289050e0b2c15287a1059e00ac04680030b0218c433f4043802a00e40598d431bee033400c8023008605744de40439a8602ec07482ab02ba071c4dd89ad008a1f1c391816680330d4c346828b061605bc00c8f01010e3c0c0de8f768047350c06683891c560d4c34680c30f1e028c053830b004500e600a800d0a1600e40658bd71a8603341c48e2b1bee0d6c346805f1eb6028c0cc81ad00ae083c00c81470a3e260c0f68d5b0fa900e6074827f008600e45eb850b00be1b6c150403997ae03a413f83890d1a142c019810f087e2ae475d841109fe01742618f0900ae00842708499013a066406e803880cf1ccc3918249060207ac1088166802b00340498014804f271c1ba8a1d00ce022a00ac015001a009c03d837b01a6012c4df40d380f6009c28381a101a600cc4d989b709ce3d1c023817281a7141c5ff89bb019f01fc3ef8773062101ee013850b135e25c45108501019e110c50e807b0b3e0bba067c5070066285410684e701a5009e0138a1f144213a428380cf00b2034e25880d0819f25c406589c704860352053c37b07820d4c37e81551c56033405187c501de3984146402786a6009c05380330196027c4d389bd069e26d40f88ebd1359029e1bd8059014e1e8c0678ac30a0e03460b98f46819f0dec03040a780b20dd42838cff0fb6353c0aa81291d5a26d2013c3530a1626fc52c8207014e009c061c09f0065029e52284e9014e0c6c51d40a7948a18cc68284ff13ae176c1e581111d2d027e27f8e49019e053200ac015001a024e00b85070b9e024c2218033143219347a387db1a9e0cdc0948489142d024e2838a1d056e01fa03cc7131401005e2e78a20802b04fc00a803302ba2f5c4bc898106f614140aa81291e8e1f6c6a78ead12ed005609f850b088605745eb898112fa0dec1a983750ba201fc0ab87dd01761ca403782ab04960a640c3821b12de0714145830b07f60a4a007c4a914890036007800d13b1003e00787c9002e0034007815f002a00cc4f989f713fe27ec27384b1006b193401a401781260034007838b02be005401989f313fe26ac4fb80791e8e27f43f0801719c21bac09d818d1385024e3e4800e8117141c2e885a50f6101e628383450c8a11444fd4015806e26aa006c00f001a01e401989e513c600543e489ec802b14143268015077101e603c815f135101c64f184a913c90036006800e808f12c44db400d8f920032011c3891c5637dc1ef82251a860d7429680a70d0100360068451088a00cc3d1802319c202bc5f1815f040626ec01ac5d105c9008e285800d0716114436c8445006612f43d1808b02be00d401187430cc633c467985d10c9a0a7a00ac7db1a9e390419b400d88a200341ad809302be005451d89bf14b20c5452b4015801a057c019838b0a161b542838071068a027c02386630f4612f400a8cf2812711440068d0502be26f44df89bb068a141c6be87e10dd6024a006c38b0a161b5422280330b8e057c53d8663097a1e8c6778cf3001a28ec4eb85a714b100360198231001a01c205ec3891c7a2a7c32e8139045d02be0af89be8117057c22280331476275c4df8a57149a0d042d28d47148a022c25480ea806b141c4d989a7006a26ea04fc9bb0c8a26ca006c03314f60cdc094809f0ba211445248a37001a283204fc033038e09041a0836d03b61f643ed87dd0fc234346a787290dd638e410b8dab140a28cc0688a3080e326f404f8a43149629ec19b8a0f046a04a4061400f82c225ac00780ae80371a2c0ec400f82c2006c1b6838b1cba003c065820d0a0a25dc73887911a1633fc02f8980801f003c1c5850b04fe010c01c804b1d720a8201cc04304fe142c0878033087e0b1c75d84110986015c0698e3d0db21ea410580710bca00e2007c38b001e110c019820d130214141dc87db1a9e3a947648977023601cc0948eac803739740b0850b0036032c682802712fe25dc18d897480370e2c285815912fe25dc05880bd01aa25f401380e90036260206ac50b01a6245c36d40d38066142c21f84c3043e32cc221827e81a30b344c640c38e261be44c640bf988a069205ec35d008a168c3e387cf1a161c7403f82391302022c6fb8d4301fa051c08280568173139452140b1849a37ba057c16112d9029e3468e5301a20cea04dc68d071202e47738d431bee021c213404f9cee092c053401f888a002a007c6bd003e0d7c05c804f0bb2003a048c0a31d4902167528ec91b960cda03ec30b0516140c2c58ed30ade)))) (q (q (ReplayFast.packedGroup 6 0x1e400180110066013434980c900b100d60018a170076141c0138ab901f5009e021802701ae00d401c82fb0086009c01a803901ae142c3528bff1f060d6436589b3013a000c16180b5007b0aac073817d02c900e601c8a1f007a00a406b80a700b6141c04f8c5101a100e601c84430066285406b805b0a0e0044273804b070201743ef87731562143a01ac02701ae010c02382fb143e295401e80a70052035c02d809f18a200d2023c043008e358c4dd8507019e26a2023c1a1004e035c0218bd701022874008850b07e20bba013c027008e173c4b34047935e009e023802700f225fa013c047004e2682023c1a1008d014e4be806f12d1011e04289708087004402189be808b11144b84043802200ec1bd804b14b100ee5108011802201b2015c50500f500463e4802b00222f5a015c05f052e0044285803b005613a41a580431a0a003c019820d071237dc09486430f4612f431a86990f8e1e040cc864b05be26346638305142d010e00887c917ad00ee3e4802b09d2004428581590076058474f83050fa61bac0c6896b00ce192c16382ac807700440ac8bd70056020c2088e9f0f9a1dec27f8635071238ac008868d09c203cc230814f0292044461b8a168057004450f81611a86031c4bf40119ac6000c00886c106fa0d6414b806500023b9c00785751cca065c6fb8d4301360b9c08580cb1ae20fec1108c348023173c001802b1e4a032c02c85050076341404f87a3011a143c3c987951a1a1b940218f8d0021010e282809714a900ee01580cb007601640018505008e057406e403b85fa000c015897f0196394474f863501bd00ae7928003005601e4053805b00861e8c282803b069618d46228698807701e4053805b0a0a1e8c0018a5513aa27ac4bf8a43068e071c0448e7102221e4c724871909fe0794046402b805626a40ae80868057173c00180a100ee01c402982ab048a00ac073804502ba26cc01d8583087e26c2022c0450f8e071c3438967027a1c0c4b78ebd00b201f44bb407780e2014c3438f2513a626ec0e3813d02ba25f401b8a491d7a283403b8d388143173c17d40878b9e25aa03ccd4d001d01de38187c6809b14142838a4c80933af402c4037801e00dc0248071009a173c4f8404d809201c40af89aa80931f2414b85cf004a11f406a4027806e003a012c457001d004612386371485003e2e78d630f92000c0128077010e08f401980490022003c5198a7b016d003e013833f00660284026850d001e31446cc80af14910136019802701420cdc53d8129009a01e40598505084902864f189e513d227ac2548505017d004604e803300223a92024c09d0066058c008c011018e36fc19b40258f92021c137800300ee02841378275047a00cc04280c30092009450c8a4b147a06fc0974049946228e450a81fb025d00960388033066e3bac53d83df064e012403c8dcb068e071c71c85a7004a051a061c9e313ba27b44f5836f060618e40e1408580e20212024c9d7138e01244e240b7947628540248a0480ef358c03b40af806631441a5808d0952290432289e2810f173c6b180770f92021a046ca3100f628e2043c003013a00cc0438451066e29ec09483df011a372c0b1407980f22962043c09d010901de3e48033016e021c05080770066036c2828d2d050602ba05bc0db0a1602dc254815f136902362e3850b0dae00cc06980b3011a01142d187c7197a342c12c80c2811b292450e8a57011a283206ec0971379009e01389dc81b728640af89b681ab142c53d86d9061a04ec6e08cd0815f02bc51040c380ba030a069ca0f14b2287c0468a4a8167275c4e789c7011a2712043c9a902be277203cc9d5141e287c1a08086809b00cc4f28a19139e292c05981bf1412071c2d38241009901de22d8be3006601e40af8a1301862adc03b850f0f22342c53d805c80f32f8c01989bf136e26c44d78507095e143c3c88d0b14f601e205fc4f3017d030e0198a18807f13bc01f40b989de35aa059c0331465008e1b88022814f0d5c06140a3843e28a2050c1830015027e561800a813b0a5c001408989ca1414044817a80fb045c03e409382da0dac5ec408d850a0bdc08a408b9eea3a7a024c33f009102263bc8280810f0904024c2f7009101f6254811880f712a407d407982be01e466989be80f3057c13189be80ef12bc50c4071852e01b66b1800280cf068c773400f801e293202ec0791441011e27484eb1379010e27480b880830d4c0c84027942a009c51040318b0a00c201dc6e3008900ae0e3824504ca0112011c1c7047e3a0a00cc35f023d00361af83ab0081000e00680030032173c4ee401980062764015803b00060064021803313c227944b589ed09ce12c403689db0616029c6ce401986f6010c01989e113ca01c427385050a1e1e443c987811a1a011c00c8101003a01944f189db00463cb2023c9c104b610940c089ea807700ec2e7802a8077000c01589d9007600cc4f0896b13ca367401c89e3063627aa021c02904b500ee1a9809f04b500ae001800d13b9000e01585cf000600344f8402b80060034015803b03c6032c02d89f11a0a06044f989fd063627d201dc00303c60034001802b13e2270c1ab80c303023c9402d89fd13f627d428282e3008900ae001800d0056078c065805b13fe00ec4fd8d05096219342e889f309ce) (q (ReplayFast.packedGroup 5 0xacc0108007006205e4360802305c20032018c021000e02f411d87a903aa0e240bc8079006e01dc024839f030e019c01f80311b8d00de0108038806b350c00340238d8216f407a40218f92001e001800706f600e437e8d631d7a055405d8129008e00840148d9f0092017c01187270e6a019c32780688043001c01480391ac6367c75e80490072001c75e8d6306f6064c37e819502aa04a405d8029008e0dec033818704920d4c327804f00d21cdc3948167038a317401082731b8d00860ba8c831e821d02003cd6300ca0204003803700b601540bc8ebd021e0474159805d00e6015c0108035007a055c20a80750682071c0c68333028a1d1c2708189092e041a003c0810d4a043c08e80730042001c005408181020d740bc408180721a940a584ff001501fe15986a480fb1104005402f8d5200ba03dcd630b9e01e60148da080ef0b0c036403b84a2090c01d40298052002a007c059008a00e4023800f00bd01c66828178803f102c1b281ef1a8d000e001801e8017000c005402f800600ba037c00303e501b6001812280cf000c7b4406580063db2031c003155d017e00189d080bb000c4cc405b8006264a02cc00313cd0156001899c80a7000c51f40518006286a026c00313f1012e0018a468093000c50540478006294a022c003149d010e00189b8807f000c528403d8006262a01dc00314fd00e6001897a806f000c4d24035806a000c5384035800626744c58241132500ce0018a9c80570cfc0494027800606a2012c4ad1b5a00fa00bc003012900460e38f4a801f071c0284003800611140074003802e05841c58bd70006016c0198ebd00e225bc4b682f7002225ac02a80a91d92390c4bf8111017225da008c01702c20e2c5eb800300b600cc038896d1d7a25bc17b80cb024205640088981016206343a381b3088625f2001cd63002e05844bb801702c200944bf802b0005009600b816112d6000c23e801113020e2c5eb850b1ca20bb418280b1018a018a00bc0170df600d200bc003006a005c01b85cf004e009409f80db1d7a049c5004037806e00d200bc0350022005a01acd63004a05744b5813f0006004416c80270116049c16a8226804f00d401285cf004d00d60128027001e05740224027827e0bec6b1813f17ae0d640ae809d0006009c3658bff058602d401e8974804f05744b58011027e0b644be807f0fba1ca43ec877900062f5c1bd80271d8e014a013c15d019625e415a8976804b009c01a80251ac6173c0018011137e26a43498127011601244d64025806a029401a8bd7004a009c01a807114be0044532850709d2298c60e8d7c806b358c01a80270052) (ReplayFast.packedGroup 4 0xe4345800506161a9475282b9003d0016345835f152207141c080391d7a008400480051d9205e46cf801d0c4a010400c8047047a097c02285091a3202ec695815080430e040ab809902a900661ac8f708023110c0054007808a003406b803f00162ffc0288007003201c4033804700be0d0412b874d0002012a003c00b17fe014406b800704ae01c402f400780162ffc028804d009216d40038043081618bc7b9802a800f002c5ff815b00a10006005843f000200a40038021061a019400680d70986028c0088051088617a40138033015a09fc64f4021800200a40068e3d0272130c1798011888601ba000cebd000200440298c270f9a0124398828500860be41584011800e0132000c043001a035c003813d02f200fc6b18ebd0dfa0dec1ac868b0016013402c8049017613f422180010692018c1428e23008a011c17582510ba21a240e282dc801b000c01c4007800e00840088003001a001c6b0827c8023008c0068031005200dc01f8d631b3e00ec021804509ee017c029808f0c660042018c00700430e2401087c90071008606b80208047001c1c48f2508a200860bc8061001500360038021001a3c9403f8038801b003401a80cd000e02f411d87a907120acc01b8d9f00da01240cd8175030e09240058045015616140d38200801b))) (q (ReplayFast.packedGroup 3 0x2603e803f0072012c00f837b0052358c021805902ae0d4427b80bb003a017c01080090046006401287c70fa2005437480490286044408440258052010c4c48052804700bc01c4009807e00a4021814106a200240294021807e00a4021804d1a721f343bd82b500a50076047801c803f01f4022401d838e09141364019801611040234009804a2e92003c6cb0585001600186930072001400385ed0012005e00b86a480131a4c00385ed00da00a43608049008e358c0278d9e800b0a2c1af868b000a08240358009026a024403d817880131a2c0028d2906be2a4401c830b0d4a1404752801703160742002c3810516) (q (ReplayFast.packedGroup 2 0x403e80050096002c682804306f60554094800301b2001c023803f0182014a002c5cf00fa017c014807d00a600e40258043011e00b40268005007e0dec0aa81290006030479280188007000c005807d0096104400f80090d1613f408980470a120dec6b1805902ae38ac08685d101760334009801b001d) (ReplayFast.packedGroup 0 0x1611040068011002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21822 : (runProg 6 (evenMask 217) (s21822,get4 s21822 0) p21822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s21822 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4024 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1144,(R (R Z4991 u12 12) u76 76),Z1144,Z1144⟩,⟨(R u104 Z1857 104),Z6896,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2871⟩,⟨⟨(R u65 Z221 65),Z4174,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1252 u84 84),Z5501,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2198,Z7575,Z2198,Z2198⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z400 u80 80),Z4539,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6208,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u109 Z2365 109),(R Z7850 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3417⟩,⟨⟨(R Z933 u84 84),(R (R Z4750 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6584,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u60 Z2639 60),Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4066 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1177,(R (R Z5011 u12 12) u76 76),Z1177,Z1177⟩,⟨(R Z1947 u40 40),Z7017,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u113 Z2921 113)⟩,⟨⟨Z287,Z4350,Z287,Z287⟩,⟨Z1321,(R Z5610 u106 106),Z1321,Z1321⟩,⟨(R Z2238 u111 111),Z7637,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3206⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4588,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1475 29),Z6384,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2509 113),Z3534⟩,⟨⟨(R u20 Z992 20),Z4857,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1653 u80 80),Z6676,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2748,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R (R (R Z5038 u12 12) u76 76) u106 106),Z1203,Z1203⟩,⟨(R u104 (R u103 Z2058 103) 104),Z7245,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u79 Z328 79),Z4386,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z5772 u106 106),Z1356,Z1356⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7686 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3294⟩,⟨⟨(R u16 Z682 16),(R Z4671 u106 106),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),Z6452,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2527 49),Z3594⟩,⟨⟨(R u20 Z1008 20),(R (R Z4952 u12 12) u76 76),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1734,Z6799,Z1734,Z1734⟩,Z2781,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4119 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1221,Z5139,Z1221,Z1221⟩,⟨Z2083,Z7509,Z2083,Z2083⟩,(R Z3047 u124 124)⟩,⟨⟨Z359,Z4464,Z359,Z359⟩,⟨Z1391,Z6012,Z1391,Z1391⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7761,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3327⟩,⟨⟨(R u16 Z797 16),Z4720,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1534 93),Z6520,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2578 49),Z3645⟩,⟨⟨Z1116,(R (R Z4970 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1821,(R Z6828 u64 64),Z1821,Z1821⟩,(R u103 Z2823 103),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,(R (R Z4996 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u104 Z1862 104),Z6957,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2875⟩,⟨⟨(R Z244 u77 77),Z4186,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1267 29),Z5527,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2212,Z7581,Z2212,Z2212⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u65 Z441 65),Z4552,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z6232 u64 64),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,(R u45 Z2394 45),Z3455⟩,⟨⟨Z953,Z4803,Z953,Z953⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z6600 u64 64),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R Z2675 u124 124),Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4071 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,(R (R Z5016 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1969,(R Z7030 u64 64),Z1969,Z1969⟩,(R u113 Z2934 113)⟩,⟨⟨Z291,Z4356,Z291,Z291⟩,⟨Z1330,Z5623,Z1330,Z1330⟩,⟨Z2243,Z7645,Z2243,Z2243⟩,Z3211⟩,⟨⟨Z512,Z4606,Z512,Z512⟩,⟨(R u93 Z1485 93),(R Z6400 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2513 113),Z3540⟩,⟨⟨(R u20 Z996 20),(R (R Z4907 u12 12) u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1657 u80 80),Z6692,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2757,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4099 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1207 20),(R (R Z5043 u12 12) u76 76),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z7342 u64 64),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨(R u103 Z336 103),Z4414,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1360,Z5956,Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R Z7722 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3304⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4680,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z6472,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2549 113),Z3615⟩,⟨⟨(R u29 Z1057 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1759 u106 106),(R Z6805 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2785,Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1231,Z5179,Z1231,Z1231⟩,⟨(R Z2133 u106 106),Z7519,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3051⟩,⟨⟨(R u16 Z367 16),Z4507,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1402,(R Z6028 u64 64),Z1402,Z1402⟩,⟨(R u45 Z2332 45),Z7818,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4736 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z6533,Z1553,Z1553⟩,(R u49 Z2589 49),Z3656⟩,⟨⟨Z1124,(R (R Z4975 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1828,Z6842,Z1828,Z1828⟩,(R u103 Z2833 103),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1161,(R (R Z5001 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6970 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2879⟩,⟨⟨Z262,Z4318,Z262,Z262⟩,⟨(R u93 Z1292 93),Z5537,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,Z7612,Z2223,Z2223⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z459,(R Z4564 u106 106),Z459,Z459⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6284,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u104 Z2472 104),Z3495⟩,⟨⟨Z980,Z4816,Z980,Z980⟩,⟨(R Z1628 u64 64),Z6644,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R (R Z2679 u84 84) u124 124),Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4078 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1195,(R (R (R Z5022 u12 12) u76 76) u106 106),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2007 103) 104),Z7113,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u60 Z2957 60)⟩,⟨⟨Z295,Z4366,Z295,Z295⟩,⟨Z1344,Z5723,Z1344,Z1344⟩,⟨(R u60 Z2248 60),Z7669,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z550 79),Z4616,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1490 93),Z6416,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2517 113),Z3566⟩,⟨⟨(R u20 Z1000 20),(R (R Z4911 u12 12) u76 76),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6712 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2771,Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4104 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1211,(R (R Z5049 u12 12) u76 76),Z1211,Z1211⟩,⟨(R u104 (R u103 Z2066 103) 104),Z7494,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u79 Z343 79),Z4431,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1380,Z5976,Z1380,Z1380⟩,⟨(R u45 Z2305 45),(R Z7732 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3311 u124 124)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4694,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1510 29),Z6484,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2553 113),Z3632⟩,⟨⟨(R u93 Z1082 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1763 u106 106),Z6812,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2796,Z3878⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4146,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1241,Z5426,Z1241,Z1241⟩,⟨Z2156,Z7558,Z2156,Z2156⟩,(R u60 Z3060 60)⟩,⟨⟨(R u104 Z383 104),Z4519,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1409,Z6080,Z1409,Z1409⟩,⟨(R u45 Z2336 45),(R Z7829 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3352⟩,⟨⟨(R u20 Z894 20),(R (R Z4740 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1564 29),Z6548,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨Z1132,(R (R Z4980 u12 12) u76 76),Z1132,Z1132⟩,⟨Z1838,(R Z6855 u64 64),Z1838,Z1838⟩,Z2844,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4052 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1171,(R (R Z5006 u12 12) u76 76),Z1171,Z1171⟩,⟨Z1930,Z6979,Z1930,Z1930⟩,Z2884⟩,⟨⟨Z275,Z4332,Z275,Z275⟩,⟨Z1309,Z5573,Z1309,Z1309⟩,⟨Z2231,(R Z7626 u64 64),Z2231,Z2231⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z483 u12 12),Z4576,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),Z6360,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2505 49),Z3528⟩,⟨⟨(R Z986 u84 84),Z4844,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1643,Z6660,Z1643,Z1643⟩,(R u113 Z2714 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4084 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,(R (R Z5027 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u103 Z2016 103),Z7210,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2965⟩,⟨⟨Z299,Z4379,Z299,Z299⟩,⟨Z1349,Z5743,Z1349,Z1349⟩,⟨(R u60 Z2256 60),Z7679,(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u79 Z557 79),(R Z4655 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1497 93),Z6436,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2522,Z3578⟩,⟨⟨(R u20 Z1004 20),(R (R Z4916 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6741,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2776,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4114 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1216,(R (R Z5056 u12 12) u76 76),Z1216,Z1216⟩,⟨(R u104 Z2073 104),Z7501,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3042⟩,⟨⟨Z354,Z4447,Z354,Z354⟩,⟨Z1384,Z5992,Z1384,Z1384⟩,⟨(R u109 Z2316 109),(R Z7740 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3315 u124 124)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4707,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1530 93),Z6500,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2557 113),Z3639⟩,⟨⟨Z1107,(R (R Z4966 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u103 Z1796 103),Z6822,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2818,Z3882⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4155,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1248 u84 84),Z5441,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2160,Z7567,Z2160,Z2160⟩,(R u60 Z3067 60)⟩,⟨⟨Z391,Z4532,Z391,Z391⟩,⟨(R u20 Z1415 20),Z6148,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2358 109),(R Z7845 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3376⟩,⟨⟨Z929,(R (R Z4745 u12 12) u76 76),Z929,Z929⟩,⟨(R u93 Z1581 93),(R Z6565 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2615 113),Z3708⟩,⟨⟨Z1137,(R (R Z4986 u12 12) u76 76),Z1137,Z1137⟩,⟨(R u104 Z1850 104),(R Z6873 u64 64),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2865 u40 40) u64 64),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4028,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1145,(R (R Z4992 u12 12) u76 76),Z1145,Z1145⟩,⟨Z1858,(R Z6916 u64 64),Z1858,Z1858⟩,(R u104 Z2872 104)⟩,⟨⟨(R u65 Z226 65),Z4175,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1253 u84 84),Z5516,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2209,Z7576,Z2209,Z2209⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4546,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1424 20),Z6212,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2381 u106 106),(R Z7851 u64 64),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3422⟩,⟨⟨Z934,Z4799,Z934,Z934⟩,⟨(R u93 Z1592 93),Z6588,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u60 Z2645 60),Z3718⟩⟩,⟨⟨⟨Z35,(R (R Z4067 u12 12) u76 76),Z35,Z35⟩,⟨Z1179,(R (R Z5012 u12 12) u76 76),Z1179,Z1179⟩,⟨(R Z1948 u40 40),Z7027,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u113 Z2927 113)⟩,⟨⟨Z288,Z4351,Z288,Z288⟩,⟨Z1322,(R Z5618 u106 106),Z1322,Z1322⟩,⟨(R Z2240 u111 111),Z7638,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3207⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4593 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1477 29),Z6388,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2510 113),Z3536⟩,⟨⟨(R u20 Z993 20),(R Z4861 u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1654,Z6680,Z1654,Z1654⟩,Z2749,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1204,(R (R (R Z5040 u12 12) u76 76) u106 106),Z1204,Z1204⟩,⟨(R u104 (R u103 Z2059 103) 104),Z7284,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u79 Z331 79),(R Z4396 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1357,(R Z5800 u106 106),Z1357,Z1357⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7687 u64 64),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3298⟩,⟨⟨Z696,(R Z4672 u106 106),Z696,Z696⟩,⟨(R u29 Z1503 29),Z6456,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2528 49),Z3596⟩,⟨⟨(R u20 Z1009 20),(R (R Z4953 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1735,Z6800,Z1735,Z1735⟩,Z2782,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4120 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1225,Z5144,Z1225,Z1225⟩,⟨(R u45 Z2084 45),(R Z7511 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u16 Z361 16),Z4470,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1394,Z6016,Z1394,Z1394⟩,⟨Z2329,Z7776,Z2329,Z2329⟩,Z3331⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4730,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u93 Z1535 93),Z6524,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2579 49),Z3647⟩,⟨⟨Z1117,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1117,Z1117⟩,⟨Z1822,Z6833,Z1822,Z1822⟩,(R u103 Z2827 103),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R (R Z4997 u12 12) u76 76),Z1154,Z1154⟩,⟨(R u104 Z1863 104),(R Z6958 u64 64),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u104 Z2876 104)⟩,⟨⟨Z247,Z4187,Z247,Z247⟩,⟨(R u93 Z1281 93),Z5531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2215,Z7582,Z2215,Z2215⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z446 65),Z4555,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z6244,Z1440,Z1440⟩,Z2435,Z3456⟩,⟨⟨Z954,Z4808,Z954,Z954⟩,⟨Z1606,Z6632,Z1606,Z1606⟩,(R (R Z2676 u84 84) u124 124),Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4072 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,(R (R Z5017 u12 12) u76 76),Z1184,Z1184⟩,⟨Z1975,(R Z7035 u64 64),Z1975,Z1975⟩,(R u113 Z2939 113)⟩,⟨⟨Z292,Z4362,Z292,Z292⟩,⟨Z1335,Z5648,Z1335,Z1335⟩,⟨Z2244,(R Z7651 u64 64),Z2244,Z2244⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4608,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1486 93),Z6404,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2514 113),Z3542⟩,⟨⟨(R u20 Z997 20),(R (R Z4908 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1658 u80 80),Z6696,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2762,Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4100 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1208 20),(R (R Z5045 u12 12) u76 76),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7390,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z2999⟩,⟨⟨(R u79 Z340 79),Z4415,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1362,Z5960,Z1362,Z1362⟩,⟨(R u45 Z2301 45),Z7724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3305⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4687,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z6473,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2550 113),Z3616⟩,⟨⟨(R u93 Z1070 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1760 u106 106),Z6806,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2786,Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,Z5182,Z1235,Z1235⟩,⟨Z2150,Z7525,Z2150,Z2150⟩,(R u60 Z3054 60)⟩,⟨⟨(R u16 Z370 16),Z4510,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1406,Z6052,Z1406,Z1406⟩,⟨(R u45 Z2333 45),Z7824,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4737 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z6536,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2591 49),Z3671⟩,⟨⟨Z1125,(R (R Z4977 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1832,(R Z6847 u64 64),Z1832,Z1832⟩,Z2835,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R (R Z5002 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6975,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u104 Z2880 104)⟩,⟨⟨Z263,Z4322,Z263,Z263⟩,⟨(R u93 Z1293 93),Z5538,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,Z7614,Z2224,Z2224⟩,Z3158⟩,⟨⟨Z465,Z4566,Z465,Z465⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z6292 u64 64),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,Z2473,Z3505⟩,⟨⟨(R Z983 u84 84),Z4821,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1637,Z6648,Z1637,Z1637⟩,(R (R Z2680 u84 84) u124 124),Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4079 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,(R (R Z5023 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z7117 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u60 Z2958 60)⟩,⟨⟨Z296,Z4370,Z296,Z296⟩,⟨Z1345,(R Z5732 u106 106),Z1345,Z1345⟩,⟨(R u60 Z2250 60),(R Z7672 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u79 Z551 79),Z4618,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1492 93),Z6424,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2518 113),Z3572⟩,⟨⟨(R u20 Z1001 20),(R (R Z4912 u12 12) u76 76),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2773,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4106 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1212 20),(R (R Z5050 u12 12) u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u104 Z2068 104),Z7495,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3018⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4434,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1381,Z5980,Z1381,Z1381⟩,⟨(R u45 Z2312 45),Z7734,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4695,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1527 93),Z6488,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2554 113),Z3633⟩,⟨⟨Z1091,(R (R Z4962 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1765,Z6815,Z1765,Z1765⟩,(R Z2810 u39 39),Z3879⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4147,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1242,Z5427,Z1242,Z1242⟩,⟨Z2157,Z7559,Z2157,Z2157⟩,(R u60 Z3061 60)⟩,⟨⟨Z385,(R Z4526 u106 106),Z385,Z385⟩,⟨Z1412,(R Z6100 u64 64),Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R Z7832 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3359⟩,⟨⟨Z908,(R (R Z4741 u12 12) u76 76),Z908,Z908⟩,⟨(R u29 Z1566 29),Z6556,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2605 113),Z3677⟩,⟨⟨Z1133,(R (R Z4982 u12 12) u76 76),Z1133,Z1133⟩,⟨(R Z1839 u40 40),Z6863,(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2847,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4062 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1172,(R (R Z5007 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1943,(R Z6981 u64 64),Z1943,Z1943⟩,(R u104 Z2885 104)⟩,⟨⟨Z281,Z4334,Z281,Z281⟩,⟨Z1310,Z5576,Z1310,Z1310⟩,⟨Z2235,(R Z7629 u64 64),Z2235,Z2235⟩,(R Z3182 u64 64)⟩,⟨⟨Z491,Z4583,Z491,Z491⟩,⟨(R u29 Z1471 29),Z6364,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2506 113),Z3530⟩,⟨⟨Z988,Z4849,Z988,Z988⟩,⟨Z1645,Z6664,Z1645,Z1645⟩,(R u113 Z2720 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4086 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R Z5028 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u103 Z2022 103),Z7233,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2979⟩,⟨⟨Z300,Z4380,Z300,Z300⟩,⟨Z1353,Z5746,Z1353,Z1353⟩,⟨(R u60 Z2259 60),Z7680,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z562 u76 76),(R Z4667 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6440,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u49 Z2523 49),Z3579⟩,⟨⟨(R u20 Z1005 20),(R (R Z4917 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6793,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2777,Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4115 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1217,Z5104,Z1217,Z1217⟩,⟨(R u104 Z2075 104),Z7505,(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3043⟩,⟨⟨(R u16 Z355 16),Z4450,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1385,Z5996,Z1385,Z1385⟩,⟨(R u109 Z2322 109),Z7748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u16 Z791 16),Z4714,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1531 93),Z6508,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2558 113),Z3641⟩,⟨⟨Z1108,(R (R Z4967 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1815,Z6823,Z1815,Z1815⟩,Z2820,Z3883⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4156,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1249 u84 84),Z5459,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2162,Z7571,Z2162,Z2162⟩,(R u60 Z3068 60)⟩,⟨⟨(R u104 Z392 104),Z4534,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u60 Z1417 60),Z6184,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2359 109),Z7846,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3382⟩,⟨⟨(R Z930 u84 84),(R (R Z4746 u12 12) u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6568 u64 64),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,(R u113 Z2616 113),Z3710⟩,⟨⟨Z1138,(R (R Z4987 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u104 Z1851 104),Z6876,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R Z2866 u40 40) u64 64),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,(R (R Z4993 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1860,Z6947,Z1860,Z1860⟩,Z2873⟩,⟨⟨(R u65 Z227 65),Z4182,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z5523,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,(R Z7577 u64 64),Z2210,Z2210⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4547,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z6220,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2383 45),Z3427⟩,⟨⟨Z936,Z4800,Z936,Z936⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6592,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u60 (R u20 Z2646 20) 60),Z3719⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4068 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1180,(R (R (R Z5014 u12 12) u76 76) u106 106),Z1180,Z1180⟩,⟨(R Z1950 u40 40),Z7028,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2928 113)⟩,⟨⟨Z289,Z4352,Z289,Z289⟩,⟨Z1323,Z5620,Z1323,Z1323⟩,⟨(R Z2241 u111 111),(R Z7642 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3208⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4599,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),Z6392,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2511 113),Z3538⟩,⟨⟨(R u20 Z994 20),Z4897,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1655 u80 80),Z6684,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2750,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4096 u12 12) u76 76) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,(R (R (R Z5041 u12 12) u76 76) u106 106),Z1205,Z1205⟩,⟨(R u104 (R u103 Z2060 103) 104),Z7285,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u79 Z334 79),Z4402,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1358,(R Z5841 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z7713,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3299⟩,⟨⟨Z715,Z4675,Z715,Z715⟩,⟨(R u29 Z1504 29),Z6460,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨Z1042,(R (R Z4954 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1736,Z6802,Z1736,Z1736⟩,Z2783,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1229,Z5147,Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z7516,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u16 Z364 16),Z4472,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1395,Z6020,Z1395,Z1395⟩,⟨(R u45 Z2330 45),(R Z7781 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4731,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z6528,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2587 49),Z3653⟩,⟨⟨Z1119,(R (R Z4973 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1826,Z6839,Z1826,Z1826⟩,(R u103 Z2830 103),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R (R Z4998 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1864,Z6959,Z1864,Z1864⟩,Z2877⟩,⟨⟨Z255,Z4314,Z255,Z255⟩,⟨(R u93 Z1286 93),Z5532,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2218,Z7583,Z2218,Z2218⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z447 65),Z4556,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6268,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u16 Z2442 16),Z3458⟩,⟨⟨Z962,Z4809,Z962,Z962⟩,⟨(R u16 Z1612 16),Z6636,(R u16 Z1612 16),(R u16 Z1612 16)⟩,(R Z2677 u84 84),Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4074 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,(R (R Z5019 u12 12) u76 76),Z1190,Z1190⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7100,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2942⟩,⟨⟨Z293,Z4363,Z293,Z293⟩,⟨Z1336,Z5694,Z1336,Z1336⟩,⟨(R u60 Z2245 60),(R Z7659 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4614,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1488 93),Z6408,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2515 113),Z3550⟩,⟨⟨(R u20 Z998 20),(R (R Z4909 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2764,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4102 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1209,(R (R Z5046 u12 12) u76 76),Z1209,Z1209⟩,⟨(R u104 (R u103 Z2064 103) 104),Z7489,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4418,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1369,Z5964,Z1369,Z1369⟩,⟨(R u45 Z2302 45),Z7725,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3306⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4690,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z6475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2551 113),Z3619⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z6807,Z1761,Z1761⟩,Z2787,Z3876⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,⟨Z1236,Z5185,Z1236,Z1236⟩,⟨Z2151,Z7546,Z2151,Z2151⟩,(R u60 Z3055 60)⟩,⟨⟨Z380,Z4515,Z380,Z380⟩,⟨Z1407,Z6060,Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z7825,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3341⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4738 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z6541,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2602 113),Z3672⟩,⟨⟨Z1127,(R (R Z4978 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1833,Z6849,Z1833,Z1833⟩,Z2840,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4050 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1169,(R (R Z5003 u12 12) u76 76),Z1169,Z1169⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6977,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u104 Z2882 104)⟩,⟨⟨Z267,Z4326,Z267,Z267⟩,⟨Z1304,Z5554,Z1304,Z1304⟩,⟨Z2225,(R Z7622 u64 64),Z2225,Z2225⟩,(R Z3179 u64 64)⟩,⟨⟨Z476,Z4567,Z476,Z476⟩,⟨(R u29 Z1468 29),Z6352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u104 Z2478 104),Z3506⟩,⟨⟨(R Z984 u84 84),Z4822,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1639,(R Z6652 u64 64),Z1639,Z1639⟩,(R u49 Z2682 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4080 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1197,(R (R Z5024 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7154,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u60 Z2959 60)⟩,⟨⟨Z297,Z4374,Z297,Z297⟩,⟨Z1347,Z5739,Z1347,Z1347⟩,⟨Z2253,Z7673,Z2253,Z2253⟩,Z3259⟩,⟨⟨(R u79 Z555 79),(R Z4651 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1493 93),Z6428,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2519 113),Z3575⟩,⟨⟨(R u20 Z1002 20),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6724,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2774,Z3831⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4107 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1213 20),(R (R Z5052 u12 12) u76 76),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u104 Z2070 104),Z7498,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3037⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R Z4442 u106 106),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1382,Z5984,Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z7735,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4702,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1528 93),(R Z6492 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2555 113),Z3635⟩,⟨⟨Z1095,(R (R Z4964 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1788 u39 39),(R Z6817 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2815,Z3880⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4151,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1243,Z5434,Z1243,Z1243⟩,⟨Z2158,(R Z7560 u64 64),Z2158,Z2158⟩,(R u60 Z3062 60)⟩,⟨⟨(R u104 Z386 104),(R Z4527 u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1413,Z6120,Z1413,Z1413⟩,⟨(R u45 Z2338 45),Z7835,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3372⟩,⟨⟨Z926,(R (R Z4742 u12 12) u76 76),Z926,Z926⟩,⟨(R u29 Z1568 29),Z6560,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2612 113),Z3679⟩,⟨⟨Z1134,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1134,Z1134⟩,⟨(R Z1841 u40 40),Z6864,(R Z1841 u40 40),(R Z1841 u40 40)⟩,Z2853,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4063 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1173,(R (R Z5008 u12 12) u76 76),Z1173,Z1173⟩,⟨(R Z1945 u40 40),Z6987,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u104 Z2886 104)⟩,⟨⟨Z282,Z4336,Z282,Z282⟩,⟨Z1315,Z5577,Z1315,Z1315⟩,⟨(R Z2236 u111 111),(R Z7631 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3183⟩,⟨⟨Z502,Z4584,Z502,Z502⟩,⟨(R u29 Z1473 29),Z6376,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2507 113),Z3531⟩,⟨⟨(R u20 Z990 20),Z4854,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1647,Z6668,Z1647,Z1647⟩,Z2731,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4087 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1201,Z1201⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7237 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2990⟩,⟨⟨(R Z321 u15 15),Z4383,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1354,(R Z5768 u106 106),Z1354,Z1354⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7681 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3292⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4668 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z6444,Z1500,Z1500⟩,(R u49 Z2524 49),Z3589⟩,⟨⟨(R u20 Z1006 20),(R (R Z4919 u12 12) u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1712,Z6794,Z1712,Z1712⟩,Z2778,Z3860⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4116 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1218 20),Z5109,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u104 Z2076 104),Z7506,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3044⟩,⟨⟨Z356,Z4454,Z356,Z356⟩,⟨Z1388,Z6004,Z1388,Z1388⟩,⟨(R u109 Z2323 109),Z7752,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R u16 Z792 16),Z4716,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1532 93),Z6512,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2575,Z3642⟩,⟨⟨Z1111,(R (R Z4968 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1818,Z6824,Z1818,Z1818⟩,(R u103 Z2821 103),Z3884⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4167,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1250 u84 84),Z5460,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2189,Z7572,Z2189,Z2189⟩,(R u60 Z3072 60)⟩,⟨⟨(R u104 Z395 104),Z4535,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u20 Z1418 20),Z6188,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2363 109),(R Z7847 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3385⟩,⟨⟨(R Z931 u84 84),(R (R Z4747 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1583 93),Z6576,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2617 113),Z3712⟩,⟨⟨Z1142,(R (R Z4989 u12 12) u76 76),Z1142,Z1142⟩,⟨Z1854,(R Z6877 u64 64),Z1854,Z1854⟩,Z2867,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1147,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1147,Z1147⟩,⟨(R u104 Z1861 104),Z6956,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u104 Z2874 104)⟩,⟨⟨(R u65 Z232 65),Z4183,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1266 29),Z5526,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2211,Z7578,Z2211,Z2211⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u65 Z440 65),Z4550,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6224,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,(R u45 Z2385 45),Z3451⟩,⟨⟨(R u20 Z941 20),Z4802,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1594 93),Z6596,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u60 (R u20 Z2648 20) 60),Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4070 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,(R (R Z5015 u12 12) u76 76),Z1181,Z1181⟩,⟨(R u104 Z1966 104),Z7029,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z290,Z4354,Z290,Z290⟩,⟨Z1327,Z5621,Z1327,Z1327⟩,⟨Z2242,Z7643,Z2242,Z2242⟩,Z3209⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4603,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),Z6396,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2512 113),Z3539⟩,⟨⟨(R u20 Z995 20),(R (R Z4906 u12 12) u76 76),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1656 u80 80),(R Z6688 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2754,Z3820⟩⟩,⟨⟨⟨Z88,(R (R Z4098 u12 12) u76 76),Z88,Z88⟩,⟨(R u20 Z1206 20),(R (R Z5042 u12 12) u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z7289 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4406,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1359,Z5859,Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z7715,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3300⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4679,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z6468,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2532 49),Z3614⟩,⟨⟨(R u29 Z1044 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z6803,Z1737,Z1737⟩,Z2784,Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1230,(R Z5158 u106 106),Z1230,Z1230⟩,⟨(R u109 Z2122 109),Z7517,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z365,Z4494,Z365,Z365⟩,⟨Z1396,Z6024,Z1396,Z1396⟩,⟨(R u45 Z2331 45),Z7789,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4733 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,(R Z6532 u64 64),Z1552,Z1552⟩,(R u49 Z2588 49),Z3654⟩,⟨⟨Z1122,(R (R Z4974 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1827,Z6841,Z1827,Z1827⟩,(R u103 Z2832 103),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R (R Z5000 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1868,Z6966,Z1868,Z1868⟩,(R u104 Z2878 104)⟩,⟨⟨Z261,Z4315,Z261,Z261⟩,⟨(R u93 Z1287 93),Z5536,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2219,Z7585,Z2219,Z2219⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z455 u77 77),(R Z4562 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6272,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R (R Z2456 u40 40) u64 64),Z3472⟩,⟨⟨Z979,Z4815,Z979,Z979⟩,⟨(R u16 Z1618 16),Z6640,(R u16 Z1618 16),(R u16 Z1618 16)⟩,(R (R Z2678 u84 84) u124 124),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4075 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z5020 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7111,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2946⟩,⟨⟨Z294,Z4364,Z294,Z294⟩,⟨Z1343,Z5701,Z1343,Z1343⟩,⟨Z2247,Z7667,Z2247,Z2247⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z536 u12 12),Z4615,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1489 93),Z6412,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2516 113),Z3564⟩,⟨⟨(R u20 Z999 20),(R (R Z4910 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6708 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2768,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4103 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1210,(R (R Z5047 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u104 (R u103 Z2065 103) 104),Z7490,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u103 Z342 103),Z4427,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1375,Z5968,Z1375,Z1375⟩,⟨(R u45 Z2303 45),Z7728,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3310⟩,⟨⟨(R Z722 u77 77),Z4691,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1509 29),Z6476,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2552 113),Z3620⟩,⟨⟨(R u93 Z1077 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1762 u106 106),Z6811,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2791,Z3877⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4143,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1237,Z5420,Z1237,Z1237⟩,⟨Z2152,(R Z7556 u64 64),Z2152,Z2152⟩,(R u60 Z3056 60)⟩,⟨⟨Z382,Z4518,Z382,Z382⟩,⟨Z1408,Z6068,Z1408,Z1408⟩,⟨(R u45 Z2335 45),(R Z7826 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z6544,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2603 113),Z3674⟩,⟨⟨Z1131,(R (R Z4979 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1834,Z6850,Z1834,Z1834⟩,Z2841,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4051 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1170,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1170,Z1170⟩,⟨Z1924,Z6978,Z1924,Z1924⟩,(R u104 Z2883 104)⟩,⟨⟨Z268,Z4327,Z268,Z268⟩,⟨Z1307,Z5558,Z1307,Z1307⟩,⟨Z2230,Z7625,Z2230,Z2230⟩,(R Z3180 u64 64)⟩,⟨⟨Z478,Z4568,Z478,Z478⟩,⟨(R u29 Z1469 29),Z6356,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2484 u80 80) u111 111),Z3527⟩,⟨⟨(R Z985 u84 84),(R Z4831 u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1641,Z6656,Z1641,Z1641⟩,(R u113 Z2708 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4083 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1198,(R (R Z5025 u12 12) u76 76),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7165,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u60 Z2962 60)⟩,⟨⟨Z298,Z4378,Z298,Z298⟩,⟨Z1348,Z5742,Z1348,Z1348⟩,⟨(R u60 Z2254 60),(R Z7677 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u79 Z556 79),(R Z4652 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1495 93),Z6432,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2521 113),Z3577⟩,⟨⟨(R u20 Z1003 20),(R (R Z4915 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6726,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2775,Z3832⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4108 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1215,(R (R Z5053 u12 12) u76 76),Z1215,Z1215⟩,⟨(R u104 Z2072 104),(R Z7500 u64 64),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3038⟩,⟨⟨Z353,(R Z4444 u106 106),Z353,Z353⟩,⟨Z1383,Z5988,Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z7739,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3314⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4706,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1529 93),Z6496,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2556 113),Z3637⟩,⟨⟨Z1101,(R (R Z4965 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1789,Z6818,Z1789,Z1789⟩,Z2817,Z3881⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4154,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1247,Z5439,Z1247,Z1247⟩,⟨Z2159,(R Z7565 u64 64),Z2159,Z2159⟩,(R u60 Z3066 60)⟩,⟨⟨(R u104 Z389 104),Z4531,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1414,Z6136,Z1414,Z1414⟩,⟨(R u45 Z2339 45),Z7844,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3375⟩,⟨⟨Z927,(R (R (R Z4744 u12 12) u76 76) u106 106),Z927,Z927⟩,⟨(R u93 Z1580 93),Z6564,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2614 113),Z3707⟩,⟨⟨Z1135,(R (R Z4985 u12 12) u76 76),Z1135,Z1135⟩,⟨(R u104 Z1849 104),(R Z6868 u64 64),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R (R Z2864 u40 40) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4064 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1175,(R (R Z5010 u12 12) u76 76),Z1175,Z1175⟩,⟨(R Z1946 u40 40),(R Z6991 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z284,Z4347,Z284,Z284⟩,⟨Z1316,Z5580,Z1316,Z1316⟩,⟨(R Z2237 u111 111),Z7636,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3195⟩,⟨⟨(R Z506 u76 76),Z4587,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1474 29),Z6380,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2508 113),Z3533⟩,⟨⟨(R u20 Z991 20),Z4855,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1650,(R Z6672 u64 64),Z1650,Z1650⟩,Z2734,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4088 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1202 20),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z7243,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R Z323 u39 39),Z4384,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1355,(R Z5770 u106 106),Z1355,Z1355⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z7684 u64 64),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3293⟩,⟨⟨Z671,(R Z4670 u106 106),Z671,Z671⟩,⟨(R u29 Z1501 29),(R Z6448 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2525 49),Z3591⟩,⟨⟨(R u20 Z1007 20),(R (R Z4920 u12 12) u76 76),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1723,Z6795,Z1723,Z1723⟩,Z2780,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4118 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1220 20),Z5116,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u104 Z2082 104),Z7507,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u16 Z358 16),Z4462,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1389,Z6008,Z1389,Z1389⟩,⟨(R u109 Z2325 109),(R Z7753 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3325⟩,⟨⟨(R u16 Z793 16),Z4719,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1533 93),Z6516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2576 49),Z3644⟩,⟨⟨Z1114,(R (R Z4969 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1820,Z6826,Z1820,Z1820⟩,Z2822,Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4170,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1251,Z5499,Z1251,Z1251⟩,⟨Z2197,Z7573,Z2197,Z2197⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u104 Z398 104),Z4538,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u60 Z1420 60),Z6200,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2364 109),(R Z7848 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3388⟩,⟨⟨(R Z932 u84 84),(R (R Z4749 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1590 93),Z6580,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2628,Z3715⟩,⟨⟨Z1143,(R (R Z4990 u12 12) u76 76),Z1143,Z1143⟩,⟨(R u104 Z1856 104),Z6894,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u104 Z2869 104),(R Z4022 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21822 ok21822)
