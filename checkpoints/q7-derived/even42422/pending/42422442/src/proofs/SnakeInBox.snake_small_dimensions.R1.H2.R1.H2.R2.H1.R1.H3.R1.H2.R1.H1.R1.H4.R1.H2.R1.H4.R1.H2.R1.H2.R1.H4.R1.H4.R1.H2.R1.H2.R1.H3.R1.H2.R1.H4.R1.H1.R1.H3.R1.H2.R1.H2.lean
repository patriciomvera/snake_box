import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s38106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 1152999579327774732) (lf 57349)) (node (lf 57728185999397) (lf 109956397858883) (lf 140750642413636) (lf 57728185999397)) (node (lf 48933703852041) (lf 1117002670293975084) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960523) (lf 1071941932593037320) (lf 7449960523) (lf 7449960523))) (node (node (lf 9740205152082650513412) (lf 3260783) (lf 891790797451083790) (lf 9740205152082650513412)) (node (lf 4362461225) (lf 7084306415907579953182) (lf 4362461225) (lf 4362461225)) (node (lf 16309215443) (lf 1117009267498057774) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 137998642118676) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5704687637) (lf 878296496611885096) (lf 747680007421476886) (lf 5704687637)) (node (lf 35737953558581) (lf 9298113863140357341214) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1117002670965063734) (lf 1810587) (lf 1810587)) (node (lf 17181909238) (lf 138004547862584) (lf 17181909238) (lf 17181909238))) (node (node (lf 1335331) (lf 963877534318641198) (lf 1098968476817358884) (lf 1335331)) (node (lf 17114325167) (lf 1117002670025539624) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 9371954905720602493000) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 138004682096744) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3457359) (lf 936825694213242892) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 123151745400899) (lf 1098987168514900038) (lf 90068884478223274941366282)) (node (lf 12175328513094792527882) (lf 9371909854331165917228) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941733) (lf 882790748511567884) (lf 1941733) (lf 1941733))) (node (node (lf 11476787339) (lf 3375485) (lf 675621313871790100) (lf 11476787339)) (node (lf 16308920467) (lf 1116987276191432734) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 7896026217641687826484) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 1130534358420930582) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777031044682629126) (lf 963877533915988008) (lf 8707754997987748134934) (lf 10256777031044682629126)) (node (lf 1564851) (lf 7379472340983537303592) (lf 1564851) (lf 1564851)) (node (lf 761941) (lf 9298167919530025418806) (lf 761941) (lf 761941)) (node (lf 9445872513900345131196) (lf 1130533261996294212) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 963869282075574307) (lf 91266445148198) (lf 99517413531813)) (node (lf 1728707) (lf 9298122875837170237480) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1144052852273938510) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 7674476113383164837896) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 7305586271203111387150) (lf 10000343173)) (node (lf 59926403915789) (lf 1135023662652096579) (lf 1098992666073170000) (lf 59926403915789)) (node (lf 990906280788394124) (lf 9371756733043346669614) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13503516619794991923246) (lf 1130485979371716622) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5301985295) (lf 16644333635) (lf 81370840236052) (lf 5301985295)) (node (lf 103915996881045) (lf 7822230222052832739358) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 1117002670830846004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386390102) (lf 137999715860516) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615985488007) (lf 900827139401121836) (lf 7305658340891777351716) (lf 100615985488007)) (node (lf 4094074925) (lf 9297942731852075089960) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 1135012667535769664) (lf 8523604047) (lf 8523604047)) (node (lf 17249067261) (lf 1071965573368102982) (lf 17249067261) (lf 17249067261))) (node (node (lf 88859811120685952419553314) (lf 900827140072210486) (lf 108858631045176) (lf 88859811120685952419553314)) (node (lf 56630687948871) (lf 9297942734051098345516) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 9372081014206750490710) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 738665112659066888) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3342691) (lf 747675610448707598) (lf 4764852231)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 9298023799943902789678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753462198480) (lf 1062934733740933134) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5435924489) (lf 89620801503262) (lf 1062930883168501780) (lf 5435924489)) (node (lf 65424633258007) (lf 9298023791147809767454) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348809) (lf 1117015864970575924) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 137999850078246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825651212) (lf 1135014320024813612) (lf 891802892078989348) (lf 156136825651212)) (node (lf 4362592287) (lf 8264961092519480180776) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348688) (lf 9372081002112122585152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248821441) (lf 1130534362313244752) (lf 17248821441) (lf 17248821441))) (node (node (lf 8486322024707295297670) (lf 105558351306816) (lf 7674737355146901635140) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 7896026213243641315372) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 1130494775062216712) (lf 16040911047) (lf 16040911047)) (node (lf 3178809) (lf 891787498916200456) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 7305649320498383061004) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 963880277192015907) (lf 1107993268392362052) (lf 7046766601)) (node (lf 114912455614661) (lf 963864884029276204) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 1107970729612066824) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490004101) (lf 3482023) (lf 936826794798612494) (lf 13490004101)) (node (lf 532525) (lf 8264898036627138740254) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 1117010367009701934) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 1130537656821645332) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117110136283283) (lf 819747502097350696) (lf 891795194289520662) (lf 117110136283283)) (node (lf 11511056563710617616424) (lf 9298122870339612098590) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1826971) (lf 136351656296502) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 138005219033144) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 136351120121902) (lf 91265371144230) (lf 417827)) (node (lf 1441187619047702584) (lf 963862685006020648) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 136353669611598) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 17181925480) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3424597) (lf 1153035863212032012) (lf 1089541)) (node (lf 11745452171) (lf 138546787237955) (lf 1098987168515031110) (lf 11745452171)) (node (lf 14027415749) (lf 1135043457082949676) (lf 14027415749) (lf 14027415749)) (node (lf 1941677) (lf 936833944040112140) (lf 1941677) (lf 1941677))) (node (node (lf 106507) (lf 3506557) (lf 7305649324896429572116) (lf 106507)) (node (lf 64324987412501) (lf 6715398556030482104350) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 9371765743541136310324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513076) (lf 140754333909014) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10671546515) (lf 136350717468712) (lf 1153035863883120662) (lf 10671546515)) (node (lf 1466539) (lf 8264916056523206393896) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 9372080996614564446262) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 140750642962500) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 1008905279020490804) (lf 1071947978162110502) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 9371954888128416448552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 9371909876321398472788) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 6124958618387998687240) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 9076473702282449567758) (lf 11074117765)) (node (lf 130303739076749) (lf 1008923977362178134) (lf 130849266532440) (lf 130303739076749)) (node (lf 1062970472298741900) (lf 7822239238048180518958) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040911023) (lf 1130494775464869902) (lf 16040911023) (lf 16040911023))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 882786896731209748) (lf 783713206178758790)) (node (lf 846776247694688404) (lf 7084369466302363254814) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118211661586583) (lf 963869282075787316) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798732086115580952630) (lf 1130533259848810532) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026205551422750854) (lf 954857689941966892) (lf 9002758795676143108132) (lf 7896026205551422750854)) (node (lf 8389107757) (lf 7379508369780556333096) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 1117009268706017344) (lf 17114603743) (lf 17114603743)) (node (lf 141304358969569) (lf 1107994368239648838) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100617059377319) (lf 963870381587324982) (lf 114355115524152) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 7379508371979579588652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1144052860461236348) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 747672311913824264) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9597689991) (lf 3260777) (lf 891790796243009550) (lf 9597689991)) (node (lf 105015105872015) (lf 138555109433468) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223439) (lf 7896107279136445759534) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 1130538755930636302) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 963857187447791646) (lf 6125057705276382412822) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8265042151815214858270) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854937160) (lf 1144050656874577972) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135805189939383) (lf 1130533259983028262) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1288081174635470870) (lf 810743601377476654) (lf 9076689887159191650340) (lf 1288081174635470870)) (node (lf 8523341879) (lf 7379562412976084877352) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 136352864256072) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 16845176920) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 963875879145463872) (lf 8781541999571487998020) (lf 22542605918217)) (node (lf 57729796874311) (lf 9371765739143089799212) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1130511267736879112) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 936823496263729160) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 882782497342423052) (lf 1335429)) (node (lf 11342758052) (lf 136352864206915) (lf 936857581124190278) (lf 11342758052)) (node (lf 114362699792580) (lf 1144008871808450604) (lf 114362699792580) (lf 114362699792580)) (node (lf 1639370194860933164) (lf 140754333794312) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1006739467) (lf 3228023) (lf 1098956382189322254) (lf 1006739467)) (node (lf 3691421747) (lf 6420241643651337650206) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 9298167915131978907694) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 1130494776001740822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283269) (lf 900812295390167080) (lf 140747555143702) (lf 117110136283269)) (node (lf 1007677) (lf 9371954882630858309662) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 1117009268034928694) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 936856485035114564) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1135014320159031342) (lf 882796792335859750) (lf 1466531)) (node (lf 1597507) (lf 1144006672785195048) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 136353803845710) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 1108015261108060268) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 666610813934665742) (lf 4630585349)) (node (lf 1417261) (lf 963886881576763476) (lf 9076897071433748742214) (lf 1417261)) (node (lf 15906513093) (lf 7084360467899201519662) (lf 15906513093) (lf 15906513093)) (node (lf 16980484269) (lf 137998105378828) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988677) (lf 3408255) (lf 7305658332095684329492) (lf 11610988677)) (node (lf 64324987297813) (lf 7895990176750040891422) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 7896071253637961613364) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 882795697320525860) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12282224791) (lf 1144006675268616232) (lf 1098960780235833366) (lf 12282224791)) (node (lf 2056363) (lf 6641611585233067819048) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 8265042170506912530496) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1130517868967493702) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692565637) (lf 136351521988660) (lf 936856480001851448) (lf 125905692565637)) (node (lf 13490495621) (lf 6641611587432091074604) (lf 13490495621) (lf 13490495621)) (node (lf 7315693637) (lf 1135043459767304276) (lf 7315693637) (lf 7315693637)) (node (lf 3473695) (lf 639585920856735752) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 7305649321597894688782) (lf 13221798021)) (node (lf 1062952877763674252) (lf 1135024762163740739) (lf 1071986461069115480) (lf 1062952877763674252)) (node (lf 44535523106831) (lf 9297978763947629002798) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712696983726) (lf 891797947900542990) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95668115988614) (lf 810737553727979550) (lf 9002902902068126203924) (lf 95668115988614)) (node (lf 9002857884217955877012) (lf 1116992773749653534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 1144013269854961716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672231) (lf 140754334023716) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220745) (lf 963877534184423468) (lf 90166933258276) (lf 1220745)) (node (lf 16980123837) (lf 8264952085320225423400) (lf 16980123837) (lf 16980123837)) (node (lf 17114587295) (lf 1117010368217661504) (lf 17114587295) (lf 17114587295)) (node (lf 17249050873) (lf 140754334302278) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875314855) (lf 136351656206390) (lf 129749620555832) (lf 127005875314855)) (node (lf 127008023044231) (lf 8264952087519248678956) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 1130481580922486792) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 74772696727560) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 1107963581578018830) (lf 10134610055)) (node (lf 1071961176664260774) (lf 139654620758083) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712329) (lf 9371846805035894243374) (lf 1712329) (lf 1712329)) (node (lf 16577880275) (lf 738675560972320788) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 136350381883422) (lf 7674584207470803320854) (lf 14161191059)) (node (lf 135802505322663) (lf 954849988058923038) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 7822284278442500816950) (lf 761931) (lf 761931)) (node (lf 9150697582724241866934) (lf 1130538757541249062) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12819095695) (lf 864786790463569966) (lf 8781587017975575740452) (lf 12819095695)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 9298113886230101524552) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 138005084799064) (lf 3293443) (lf 3293443))) (node (node (lf 7046766631) (lf 136352328081472) (lf 936856481612562500) (lf 7046766631)) (node (lf 57729259986953) (lf 7896071249239915102252) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760168) (lf 1130517864806744072) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3350935) (lf 140746615881736) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 882782498684698636) (lf 1335431)) (node (lf 11342741640) (lf 1144024269602144328) (lf 1153035867104346182) (lf 11342741640)) (node (lf 114362699776136) (lf 9371900847131911159852) (lf 114362699776136) (lf 114362699776136)) (node (lf 16980484331) (lf 738675560435449868) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033517067) (lf 3342711) (lf 1153056754067488782) (lf 5033517067)) (node (lf 12148170899) (lf 774706002561171486) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 9372080992216517935150) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641205973) (lf 137998776336406) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 47830836371463) (lf 107213658636328) (lf 1153029266813255702) (lf 47830836371463)) (node (lf 1548467) (lf 6420241649148895789096) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1117010367546572854) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 138001863344196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044227608610) (lf 900827139937992756) (lf 9002902911963730853926) (lf 88255274414894044227608610)) (node (lf 680003) (lf 9298113868637915480104) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1135030259721961550) (lf 1990891) (lf 1990891)) (node (lf 3211543) (lf 140754334679156) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 9002677718788222386190) (lf 2483200005)) (node (lf 59926403964941) (lf 136353670258772) (lf 1098992666073038928) (lf 59926403964941)) (node (lf 15906611397) (lf 7896017207143898185774) (lf 15906611397) (lf 15906611397)) (node (lf 69826438291535) (lf 1130537656284774412) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5301723147) (lf 3539327) (lf 882786895388934164) (lf 5301723147)) (node (lf 93091568025196665124454420) (lf 9371729702649489375262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426915254295) (lf 9371810779537410097204) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162455) (lf 936838892849070116) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 1107967979624923158) (lf 14429905047)) (node (lf 4362575925) (lf 783718699374067752) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 954868679756595264) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 108862053875782) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113556504708) (lf 1144013272338382900) (lf 1098986069003108408) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7822203208151649861676) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 9298167937122211463254) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 7231862342004387381256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 8781388847497343172622) (lf 2617319431)) (node (lf 7449468971) (lf 136354475016259) (lf 1108015258624950376) (lf 7449468971)) (node (lf 61028197523471) (lf 7822284274044454305838) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919761) (lf 85221681332238) (lf 17248919761) (lf 17248919761))) (node (node (lf 5435940877) (lf 864780749256523806) (lf 81370840498196) (lf 5435940877)) (node (lf 34638441930775) (lf 864777995108745246) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553853078) (lf 8265105214304626065460) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775440055) (lf 891803996086911014) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269899) (lf 136350984929315) (lf 7674728330355460833316) (lf 1269899)) (node (lf 1135012671898681516) (lf 7084369471799921393704) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 53332555800657) (lf 9298167925027583557696) (lf 53332555800657) (lf 53332555800657)) (node (lf 17249050817) (lf 114359612014672) (lf 17249050817) (lf 17249050817))) (node (node (lf 6715398561535624495238) (lf 900825483422752832) (lf 17180590136) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 7084369473998944649260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1130485978969063432) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 882780299661443080) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 882783598196326414) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 6346436652957855711262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 136351119425582) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 882790749048438804) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 1135014319085289502) (lf 9002749780780306956310) (lf 3556941843)) (node (lf 1107989974220161174) (lf 1134993975838097438) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 9371810780636921724982) (lf 1827037) (lf 1827037)) (node (lf 140754200477940) (lf 138002668585016) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1581215) (lf 107214061289518) (lf 90166933520420) (lf 1581215)) (node (lf 12819292335) (lf 900812289685913640) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 9298122893429356281928) (lf 876645) (lf 876645)) (node (lf 3416479) (lf 17181925464) (lf 3416479) (lf 3416479))) (node (node (lf 3825541157) (lf 1135014321366990912) (lf 1062957271447437380) (lf 3825541157)) (node (lf 57730333745221) (lf 9371810775139363586092) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353596925313064) (lf 85221278810120) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3506497) (lf 7231763265011608305676) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 6051198665889813790732) (lf 155653)) (node (lf 57727112224777) (lf 109964249645128) (lf 1062957271447568452) (lf 57727112224777)) (node (lf 57729796874249) (lf 9298059827641410191404) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1130534357481406472) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520455) (lf 3285391) (lf 891790798524825614) (lf 11342520455)) (node (lf 385065) (lf 7379454321087469649950) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 9298113871936450363438) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 137998642249748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645083369476) (lf 783718705078321192) (lf 747680008495218710) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 9371900839435329765406) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827027) (lf 9298059833138968330294) (lf 1827027) (lf 1827027)) (node (lf 17181909236) (lf 138004682096696) (lf 17181909236) (lf 17181909236))) (node (node (lf 303139) (lf 1008901984982138926) (lf 9076861023945032040484) (lf 303139)) (node (lf 17114325151) (lf 9298059825442386935848) (lf 17114325151) (lf 17114325151)) (node (lf 942147) (lf 1135043458961997896) (lf 942147) (lf 942147)) (node (lf 3383707) (lf 138005084799080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3244369) (lf 936825695286984716) (lf 1335443)) (node (lf 11745468587) (lf 123158389325902) (lf 140750776631366) (lf 11745468587)) (node (lf 1925323) (lf 1117015864433705004) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 1130511268005314572) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 3391869) (lf 675621314945531924) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 9297933719155262193694) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 8264961099116549947444) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1130537656955863062) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238822162438) (lf 1008898686447255592) (lf 9002902903167637831702) (lf 10256777044238822162438)) (node (lf 1564843) (lf 774711500119310376) (lf 1564843) (lf 1564843)) (node (lf 1024093) (lf 9371954895824997842998) (lf 1024093) (lf 1024093)) (node (lf 9445872513900345000124) (lf 1130534361507938372) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95119098552453) (lf 963869282075697204) (lf 1062940778773020710) (lf 95119098552453)) (node (lf 1613893) (lf 9371909852132142661672) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 8265105231896812109908) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 630578720528236552) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 7674521152677973508110) (lf 11074084997)) (node (lf 95119232770189) (lf 1144030862041055299) (lf 9076861048134287851600) (lf 95119232770189)) (node (lf 1062963874826322060) (lf 7084369475098456277038) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 17114718443) (lf 738675560569667598) (lf 17114718443) (lf 17114718443))) (node (node (lf 43433863667727) (lf 756694358199435294) (lf 1098959680723943444) (lf 43433863667727)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 9298059832039456702516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386390070) (lf 90170356203556) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118208171532423) (lf 94568939372588) (lf 7674593222366639472676) (lf 118208171532423)) (node (lf 499765) (lf 9371729708147047514152) (lf 499765) (lf 499765)) (node (lf 6375989279) (lf 1144019866924728384) (lf 6375989279) (lf 6375989279)) (node (lf 141304359002337) (lf 1130534361642156102) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88859811084653856798556166) (lf 100060793167926) (lf 1062958370958917688) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 9371729710346070769708) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 1135043460572610656) (lf 16443547813) (lf 16443547813)) (node (lf 3162407) (lf 747672308692598792) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 9076545759876487626766) (lf 2617434119)) (node (lf 61026049777679) (lf 1144037461594194016) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 9371810776238875213870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17181819088) (lf 1071941932995690510) (lf 17181819088) (lf 17181819088))) (node (node (lf 663565) (lf 86866653634590) (lf 1098959680724336660) (lf 663565)) (node (lf 65424633159703) (lf 9371810767442782191646) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 9298167918430513791028) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323415) (lf 91269867831334) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1279072875734794252) (lf 1144008871808172067) (lf 891802893152731172) (lf 1279072875734794252)) (node (lf 8523358271) (lf 1116992774420742184) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457315920) (lf 954873077803106376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9482770506747171569856) (lf 1130537660848177232) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1384489) (lf 954868679756480547) (lf 891820484265033796) (lf 1384489)) (node (lf 57729259987013) (lf 8264961094718503436332) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 85221278416904) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 891787499989942280) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 7674584201973245181964) (lf 1106053)) (node (lf 57728185999369) (lf 963880282359513160) (lf 140750642544708) (lf 57728185999369)) (node (lf 110514274869385) (lf 1008900880974069804) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1130538755527983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490266249) (lf 3195253) (lf 9076734911060837531662) (lf 13490266249)) (node (lf 532521) (lf 1116985077168144414) (lf 532521) (lf 532521)) (node (lf 48933972369429) (lf 9298122879135705120814) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641320629) (lf 1130538756333289492) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925125) (lf 864783498371137576) (lf 82469278122006) (lf 12147925125)) (node (lf 1405154423445291048) (lf 9371909846634584522782) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1728715) (lf 1135007169977630774) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 17181925432) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 136351119335470) (lf 91266444886054) (lf 1351843)) (node (lf 17248559295) (lf 1008898681950814248) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 1135023662652096590) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1071986464089030764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3539285) (lf 76972793987084) (lf 872488965)) (node (lf 15772016811) (lf 138551552344142) (lf 1107994367903989830) (lf 15772016811)) (node (lf 14027415693) (lf 1144050656337707052) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 85221547114508) (lf 16980484325) (lf 16980484325))) (node (node (lf 106501) (lf 3539325) (lf 7674584206371291693076) (lf 106501)) (node (lf 31339638464533) (lf 7084333437505344225310) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098995421161226388) (lf 7379562419573154644020) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618382004) (lf 1130494776941264932) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12282159251) (lf 136352529449000) (lf 82470352125974) (lf 12282159251)) (node (lf 1466523) (lf 1116987276862521384) (lf 1466523) (lf 1466523)) (node (lf 1810645) (lf 900825483825446976) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529118) (lf 140750642700356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125905424130181) (lf 1008913530995081268) (lf 1098969576328986662) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 1135043456814514216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 1117015867118059604) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 639585917635510280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 6125057700878335901710) (lf 13221601413)) (node (lf 846771849111306380) (lf 136353804476502) (lf 134148204068952) (lf 846771849111306380)) (node (lf 44535523139655) (lf 7896026214343152943150) (lf 44535523139655) (lf 44535523139655)) (node (lf 17114718383) (lf 85221681070094) (lf 17114718383) (lf 17114718383))) (node (node (lf 86871016292486) (lf 783715955963707422) (lf 882786897804951572) (lf 86871016292486)) (node (lf 1098981675319574692) (lf 7379517371482252951582) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804653068487) (lf 1008905279020580916) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672243) (lf 1130534359360454692) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237141) (lf 954857684640227372) (lf 891802890870915108) (lf 1237141)) (node (lf 1024061) (lf 810740297138339880) (lf 1024061) (lf 1024061)) (node (lf 15101321375) (lf 9298113881832055013440) (lf 15101321375) (lf 15101321375)) (node (lf 141304358969537) (lf 1130538759688732742) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 96218610196615) (lf 1008906383028650038) (lf 114356189265976) (lf 96218610196615)) (node (lf 98531217821735768159698950) (lf 810742496161595436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 698134917183275016) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 882780298319167496) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 936826793187803150) (lf 10134560903)) (node (lf 131403384938639) (lf 138555109113923) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 8265042160611307880494) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 140747891392526) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 1008895937332641822) (lf 738672806019235862) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 1117002669354450974) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054346977352) (lf 9372080995515052818484) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9372063017957968363734) (lf 1071947981182058534) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1288081174635470862) (lf 878300895061114926) (lf 936838888352776228) (lf 1288081174635470862)) (node (lf 4228243487) (lf 864783492666884136) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 1135017065582280776) (lf 17248821471) (lf 17248821471)) (node (lf 3219847) (lf 129752774836312) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 1008911880586788928) (lf 9002902928456405270596) (lf 57727112241189)) (node (lf 44535120453641) (lf 7379562415175108132908) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720617126) (lf 891797947497889800) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391803) (lf 9076734907762302648328) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 936825693676175372) (lf 1597573)) (node (lf 92919873962120) (lf 136352865214536) (lf 8781587036667273412678) (lf 92919873962120)) (node (lf 936859236700815496) (lf 8265096202707324796972) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980484331) (lf 698136016963354636) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885787659) (lf 3252619) (lf 1107963581578280974) (lf 2885787659)) (node (lf 7717969971) (lf 6641602572536254922782) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610133) (lf 9371954891426951331886) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028069) (lf 137998776074262) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954862087049461892) (lf 900812289283219496) (lf 7305793441184017317910) (lf 954862087049461892)) (node (lf 1007679) (lf 1135043456143425566) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 9298113876334496874550) (lf 1663131) (lf 1663131)) (node (lf 2072701) (lf 1130517868833275972) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1144009973803499566) (lf 882796793409601574) (lf 1351717)) (node (lf 565315) (lf 7896161319033439420456) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1135024762163740750) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1130538762238869612) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3539287) (lf 7305577264003856629774) (lf 1409392645)) (node (lf 3020251173) (lf 1008922871206674499) (lf 114356189331536) (lf 3020251173)) (node (lf 14027366541) (lf 7379508373079091216430) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 1062934733606715404) (lf 1957999) (lf 1957999))) (node (node (lf 94567463469188) (lf 3441023) (lf 747678907909849108) (lf 94567463469188)) (node (lf 93089501971846011145191444) (lf 8264925058224903012382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254355) (lf 8265006135112823734324) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 1130511269615927332) (lf 2023543) (lf 2023543))) (node (node (lf 14429708439) (lf 783720904101576748) (lf 140747555405846) (lf 14429708439)) (node (lf 2056347) (lf 6715398561528040243240) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1117002671636152384) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953199) (lf 108862053744710) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 125906229436549) (lf 1135006073083625524) (lf 107758045659192) (lf 125906229436549)) (node (lf 15369674949) (lf 6715398563727063498796) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 1144050659022061652) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 1152999579059339272) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3490145) (lf 7674584203072756809742) (lf 1105927)) (node (lf 8707709974640019669132) (lf 1135024766928781398) (lf 1108015258624950360) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 9371765740242601426990) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936173) (lf 1130512367651176462) (lf 17248936173) (lf 17248936173))) (node (node (lf 783713206178758790) (lf 810734798842003486) (lf 1153030366190682132) (lf 783713206178758790)) (node (lf 1098981675319459988) (lf 9297978755151535980574) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 999917328870719638) (lf 8265096207105371308084) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204444672215) (lf 91269867438118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10067542152) (lf 1008900885470511148) (lf 1098968476816965668) (lf 10067542152)) (node (lf 12685058221) (lf 1116991674909098024) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621446814) (lf 9298122889031309770816) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224751841) (lf 114359611883600) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 100617059360903) (lf 1135007172595253302) (lf 130849266401336) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 1116991675177533484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 698139315229851656) (lf 7986864231) (lf 7986864231)) (node (lf 3326251) (lf 74773770469384) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 140747018272782) (lf 11208351879)) (node (lf 1071952929991475342) (lf 1144052854756982908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1843409) (lf 954858784151945262) (lf 1843409) (lf 1843409)) (node (lf 16577880243) (lf 1130493676355878932) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 136350045593630) (lf 738672808166719510) (lf 12013723795)) (node (lf 135801968320663) (lf 963857187447881758) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 8265006136212335362102) (lf 778315) (lf 778315)) (node (lf 9372063017957162926262) (lf 140754334040102) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14966579343) (lf 878307492130979886) (lf 9002947946860493013028) (lf 14966579343)) (node (lf 12953575599) (lf 1116998271978962984) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 9371900862525073948744) (lf 17248821457) (lf 17248821457)) (node (lf 3318163) (lf 138005219033176) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 136352327295040) (lf 9002947964452679057476) (lf 31338833174537)) (node (lf 48933703852101) (lf 8265006130714777223212) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 85221278679048) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375425) (lf 140746616012808) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 7674737324360576057356) (lf 1597575)) (node (lf 1400875) (lf 116553870327875) (lf 108858631192646) (lf 1400875)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 1130493675819008012) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3449251) (lf 6051207677487115059220) (lf 9597722763)) (node (lf 16308936883) (lf 7822194193255813709854) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 7084369478396991160372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 137998776467478) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 47832447049751) (lf 954855485616971816) (lf 7674737329858134196246) (lf 47832447049751)) (node (lf 1548459) (lf 6641602578033813061672) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 9298122883533751631926) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719085) (lf 107762542248004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 107214463942708) (lf 936839987864404006) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9371900844932887904296) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1144037459110920270) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 140754334695542) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3293529) (lf 6051207674188580175886) (lf 4630683653)) (node (lf 3020201997) (lf 136353669611587) (lf 1107999865461997648) (lf 3020201997)) (node (lf 14832672909) (lf 8264952088618760306734) (lf 14832672909) (lf 14832672909)) (node (lf 69826438291503) (lf 1130538755796418572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2080497671) (lf 107213926793251) (lf 891794094777892884) (lf 2080497671)) (node (lf 99517816152213) (lf 6715425577628246376478) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 900818886755680308) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975162423) (lf 936838890701586468) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 100615985488019) (lf 878301994438541356) (lf 9076861016248450646038) (lf 100615985488019)) (node (lf 4362575917) (lf 7895990182247599030312) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 963875879145553984) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099197104318) (lf 138001997692998) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 1144013269854871604) (lf 140750642249784) (lf 1368103)) (node (lf 47834058006599) (lf 7895990184446622285868) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 9371954913417183887446) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 7305649318299359805448) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 9076536752677232869390) (lf 4764803079)) (node (lf 3154436111) (lf 136354475827296) (lf 9076870070726705397868) (lf 3154436111)) (node (lf 100948774286038799349235726) (lf 7896071250339426730030) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753462198480) (lf 137998239465486) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 122889) (lf 864777994370547742) (lf 1071938082557329428) (lf 122889)) (node (lf 31339772698647) (lf 7822284265248361283614) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1117010367412355124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775308983) (lf 1130512369261789222) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 156134677839884) (lf 136350985904172) (lf 882795692824231972) (lf 156134677839884)) (node (lf 1564735) (lf 7379517376979811090472) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 9371954901322555981888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224555201) (lf 138002668781648) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8486322024707362447522) (lf 900827140743299136) (lf 134148204068920) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 7379517379178834346028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 738675560167014408) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 882780300735184904) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 882783599270068238) (lf 13356032135)) (node (lf 3154485289) (lf 6420223629252828135454) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 1135002771931119662) (lf 14430150867) (lf 14430150867)) (node (lf 68727329415253) (lf 1130511268542185492) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5704425491) (lf 1144003926154002462) (lf 9076536757075279380502) (lf 5704425491)) (node (lf 1107986125593821334) (lf 1144001175227056158) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 900819986267308086) (lf 1810643) (lf 1810643)) (node (lf 140754200477940) (lf 16845045816) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1843359) (lf 954858789453594670) (lf 1107975676206186532) (lf 1843359)) (node (lf 12819292319) (lf 7822320299542938452008) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 9371909869724328706120) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 129752774836328) (lf 3449251) (lf 3449251))) (node (node (lf 2751766537) (lf 1144019866924613667) (lf 1071964470836396100) (lf 2751766537)) (node (lf 48933166948361) (lf 900814488709169196) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 137997836943368) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 7674485122781442850828) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3293509) (lf 666609714423037964) (lf 155655)) (node (lf 3825541129) (lf 954873077803057219) (lf 1071964470836527172) (lf 3825541129)) (node (lf 57730333745161) (lf 9371846803936382615596) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 1098963530357309448) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004103) (lf 3309935) (lf 9076689875064563744782) (lf 13490004103)) (node (lf 532527) (lf 756691604051656734) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 9371900848231422787630) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 1130533258775068692) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147925139) (lf 878297596123529256) (lf 8707610882799672016918) (lf 12147925139)) (node (lf 35737953558569) (lf 8265105202209998159902) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 9371846809433940754486) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 138005084799032) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 1008901980485607470) (lf 882796790993584166) (lf 319523)) (node (lf 1581121) (lf 9371846801737359360040) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1144050658216755272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 135250333057128) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3342673) (lf 8707800028486463782924) (lf 1597587)) (node (lf 11611234443) (lf 16643637315) (lf 1062958370959196230) (lf 11611234443)) (node (lf 1663115) (lf 9298167914032467279916) (lf 1663115) (lf 1663115)) (node (lf 2072813) (lf 891797947766325260) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 9002686729286012026900) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 1116992775226048564) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 1107970730551590934) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777044239291965446) (lf 1008898681950724136) (lf 936831191771381782) (lf 10256777044239291965446)) (node (lf 1564827) (lf 7822194198753371848744) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1135043457754038326) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 1130537660042870852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905692598437) (lf 963877534721294388) (lf 1071947978161979430) (lf 125905692598437)) (node (lf 11953940565910847266882) (lf 1117015864165269544) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 1117010369559838804) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 630578721601978376) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 675618015336906766) (lf 13221568645)) (node (lf 103915460010125) (lf 1144030866671910996) (lf 1153056758496673872) (lf 103915460010125)) (node (lf 1062970472298791052) (lf 7379517380278345973806) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040943791) (lf 738668412469018638) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911371) (lf 878294296917508126) (lf 140747420925972) (lf 96217938911371)) (node (lf 134702859460757) (lf 1116991674238009374) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038389123694614) (lf 9371846808334429126708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386258998) (lf 137999715991588) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782210711) (lf 94563235029036) (lf 747687704002871332) (lf 118209782210711)) (node (lf 8389107765) (lf 6715425583125804515368) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 7896161332227578953792) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002305) (lf 1130537660177088582) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88859811120682653817520134) (lf 954863182198366262) (lf 1098987168514752568) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848834) (lf 6715425585324827770924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 1144050659827368032) (lf 15369543845) (lf 15369543845)) (node (lf 3211559) (lf 7674593206973476683784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 1153012773601722382) (lf 4764917767)) (node (lf 96218744414351) (lf 1144037459110920259) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 900815588220796974) (lf 1712209) (lf 1712209)) (node (lf 17181802704) (lf 1130534357884059662) (lf 17181802704) (lf 17181802704))) (node (node (lf 663561) (lf 107212987547678) (lf 140747421319188) (lf 663561)) (node (lf 93694038668630720082395158) (lf 900806792127774750) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691792317210438565960) (lf 9371954894725486215220) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323383) (lf 137999850209318) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 1144008874291871788) (lf 8707755005684329529380) (lf 1302559)) (node (lf 4228309039) (lf 9297978760649094119464) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 963880277192065096) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162371) (lf 1130538760359821392) (lf 3162371) (lf 3162371))) (node (node (lf 2751782949) (lf 954868679756505152) (lf 891820485338775620) (lf 2751782949)) (node (lf 40136939708425) (lf 1116992774689177644) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 137997836550152) (lf 16577781959) (lf 16577781959)) (node (lf 3277113) (lf 1153030365385375752) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 738667310608580620) (lf 1138821)) (node (lf 92919941079177) (lf 963880284506996808) (lf 9076861041537218084932) (lf 92919941079177)) (node (lf 114912455614601) (lf 136350985207852) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 140747891343368) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 3277173) (lf 1153035863346249742) (lf 900812293645844612)) (node (lf 1369129474180087848) (lf 9297915704756752678942) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 64327135158293) (lf 9371909855430677545006) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 140754333892628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408773) (lf 878307491728326696) (lf 82470351863830) (lf 14295408773)) (node (lf 1405158271937331240) (lf 1117015863494180894) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2056403) (lf 1144014369366589494) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 891820488761327684) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 1135002774548742190) (lf 1098969576328593446) (lf 1368227)) (node (lf 17248559293) (lf 136350716772392) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 1144030862041055310) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1130534364192292972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 9076861010750892507148) (lf 1409359877)) (node (lf 15771984011) (lf 139646433083459) (lf 140750776762438) (lf 15771984011)) (node (lf 15906463941) (lf 9372080991117006307372) (lf 15906463941) (lf 15906463941)) (node (lf 139104127590573) (lf 137998105247756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 368653) (lf 3359103) (lf 738671708655091732) (lf 368653)) (node (lf 64325255864357) (lf 783713201815928862) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 864790089736650804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150688575524852891828) (lf 90170355810340) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14429642899) (lf 1134999476013858856) (lf 1062931982679998486) (lf 14429642899)) (node (lf 2056371) (lf 9297933724652820332584) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 7822320312737077985344) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 140754334285892) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499013) (lf 136351521865763) (lf 9076861025044543668262) (lf 99517413499013)) (node (lf 14295834821) (lf 1144050656069271592) (lf 14295834821) (lf 14295834821)) (node (lf 7047258149) (lf 9298167936022699835476) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 7674485120582419595272) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 738668407972724750) (lf 11074183301)) (node (lf 1062952877763674276) (lf 136353803845699) (lf 135247849914456) (lf 1062952877763674276)) (node (lf 61028331806795) (lf 8264961095818015064110) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485231) (lf 882790748645785614) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95667109314694) (lf 783713201077731358) (lf 891794095985967124) (lf 95667109314694)) (node (lf 1098981675319574676) (lf 819741998834958366) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122609976533143) (lf 136351522078772) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538391) (lf 1130537657895387172) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10134659209) (lf 954870334929666092) (lf 936838887815708708) (lf 10134659209)) (node (lf 12953559221) (lf 7822230227550390878248) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 9371900858127027437632) (lf 17114587351) (lf 17114587351)) (node (lf 17249067233) (lf 140750777180230) (lf 17249067233) (lf 17249067233))) (node (node (lf 127005338443943) (lf 1008906378532118582) (lf 140751447654456) (lf 127005338443943)) (node (lf 127008023060679) (lf 7822230229749414133804) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1130480481410842632) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 891787497708126216) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 78071231610894) (lf 11208302727)) (node (lf 131404458745999) (lf 138555109695612) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513262256791076936) (lf 1117002670428192814) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443662547) (lf 140754333843470) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 1008893184392585246) (lf 7231862349700968775702) (lf 10134659219)) (node (lf 135801968418983) (lf 9298059819944828796958) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054346960968) (lf 7379562420672666271798) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9372063017957968363702) (lf 1130534359494672422) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671546511) (lf 819750800632234030) (lf 936838889426518052) (lf 10671546511)) (node (lf 8523341871) (lf 7822284270745919422504) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 1144024264971239496) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260675) (lf 138004547862616) (lf 3260675) (lf 3260675))) (node (node (lf 3825541159) (lf 1008911876090257472) (lf 1153030369411907652) (lf 3825541159)) (node (lf 57730333745223) (lf 864785691690139692) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139051561) (lf 1130512367248523272) (lf 57731139051561) (lf 57731139051561)) (node (lf 3506491) (lf 1153035862943596552) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 7305793435686459179020) (lf 1138823)) (node (lf 92919873962120) (lf 1135017065582231619) (lf 9002947965552190685254) (lf 92919873962120)) (node (lf 110514207752328) (lf 1117009267363840044) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941739) (lf 698139315498287116) (lf 1941739) (lf 1941739))) (node (node (lf 5033271307) (lf 3277175) (lf 1098956382189453326) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 7084324430306089467934) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1135043457217167406) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 1130511268676403222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 900827139132686376) (lf 882787996242837526) (lf 1237015)) (node (lf 11585104751533025017898) (lf 1144050655398182942) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9224371956932425629850) (lf 9371900852629469298742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 107762542116932) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 29140078370853) (lf 864790095440904244) (lf 891803991590617126) (lf 29140078370853)) (node (lf 581699) (lf 8265096200508301541416) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1144031961552699470) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 140754334613612) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 666610816082149390) (lf 2483134469)) (node (lf 3020251149) (lf 1008922877850550356) (lf 1062963868517204048) (lf 3020251149)) (node (lf 14832771213) (lf 810743595673223214) (lf 14832771213) (lf 14832771213)) (node (lf 69826438324303) (lf 1130533258238197772) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1171471) (lf 3473791) (lf 747678908983590932) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 1116988375703076894) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 1116998272784269364) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260759) (lf 891802896575283236) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12282159239) (lf 878297596391964716) (lf 1062931982680129558) (lf 12282159239)) (node (lf 9224227824150015983770) (lf 7084333443002902364200) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 9298059838636526469184) (lf 6510338127) (lf 6510338127)) (node (lf 9445881521099734106334) (lf 108859906261062) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412490009117514285188) (lf 1135006070465912884) (lf 107759119401016) (lf 8412490009117514285188)) (node (lf 14295801989) (lf 7084333445201925619756) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 9372081013107238862932) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 7674521149379438624776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 738668410120208398) (lf 1006706695)) (node (lf 1062952877763625100) (lf 1144031961552699459) (lf 1108019656671527000) (lf 1062952877763625100)) (node (lf 61028197556295) (lf 7379562416274619760686) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960209) (lf 936833944174329870) (lf 16040960209) (lf 16040960209))) (node (node (lf 1006739465) (lf 819744752982736926) (lf 936830092259754004) (lf 1006739465)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1117009267900710964) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 137999849816102) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302683) (lf 1008900880973979692) (lf 140748494667812) (lf 1302683)) (node (lf 16980091061) (lf 9297969753449839362088) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 9371909865326282195008) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 114357464399952) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 127005875364007) (lf 1135007169977540662) (lf 134148203937848) (lf 127005875364007)) (node (lf 963880284776317062) (lf 9297969755648862617644) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 1130484879457419272) (lf 7449927751) (lf 7449927751)) (node (lf 3244337) (lf 7305793433487435923464) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 7305793436785970806798) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1144052852273938499) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206729) (lf 963865983540903982) (lf 15101206729) (lf 15101206729)) (node (lf 16309182643) (lf 1130494775867523092) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 1134996726899245086) (lf 738672809240461334) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 1008893184392675358) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 1116998272918487094) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 138001863180344) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 105014031999119) (lf 900827139535339566) (lf 9076734923155465437220) (lf 105014031999119)) (node (lf 12953575583) (lf 9298023796645367906344) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 8265105225299742343240) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 17181139032) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999399) (lf 1135012670153392192) (lf 1153035866970128452) (lf 57728185999399)) (node (lf 57729796874309) (lf 1116998272247398444) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 74775045799944) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408193) (lf 9076861008551869251592) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 891789697939456012) (lf 1204363)) (node (lf 3154485291) (lf 117653516173379) (lf 1062958370959065158) (lf 3154485291)) (node (lf 7181295691) (lf 1117010366875484204) (lf 7181295691) (lf 7181295691)) (node (lf 15906726061) (lf 747682759690207244) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 3187075) (lf 6124994653782087483412) (lf 11476770955)) (node (lf 12282388627) (lf 7895981169550786134046) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 7379517383576880857140) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 1062934734277804054) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832446984199) (lf 954870334661230632) (lf 891795195497594902) (lf 47832446984199)) (node (lf 1548443) (lf 6715389554328785485864) (lf 1548443) (lf 1548443)) (node (lf 794717) (lf 9371909859828724056118) (lf 794717) (lf 794717)) (node (lf 139104664527037) (lf 138001863475268) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274414891845003001860) (lf 954862082686738484) (lf 936839988938145830) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 8265105207707556298792) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 138555109113934) (lf 1990851) (lf 1990851)) (node (lf 3293463) (lf 5239505895649074839560) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 6124994650483552600078) (lf 4630814725)) (node (lf 7315234853) (lf 136353670520916) (lf 140751447720016) (lf 7315234853)) (node (lf 15906414733) (lf 1116991675311751214) (lf 15906414733) (lf 15906414733)) (node (lf 61029808201775) (lf 698139315632504846) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 3154370575) (lf 107214463729699) (lf 936830091722686484) (lf 3154370575)) (node (lf 134702322573477) (lf 7084360459103108497438) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 7896107282434980642868) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 1130517866685792292) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 864785697394393132) (lf 9076897045045469675542) (lf 118208171532435)) (node (lf 532541) (lf 8264925063722461151272) (lf 532541) (lf 532541)) (node (lf 8523604055) (lf 1008911876090347584) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 1062958374113345606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724216359) (lf 864791194952532022) (lf 936857579513495608) (lf 30239724216359)) (node (lf 43435608825863) (lf 8264925065921484406828) (lf 43435608825863) (lf 43435608825863)) (node (lf 15906676933) (lf 1135043459901522006) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 7674584199774221926408) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543626759) (lf 3228003) (lf 747675607227482126) (lf 1543626759)) (node (lf 7449468967) (lf 1135030262339436640) (lf 9076897092324469669996) (lf 7449468967)) (node (lf 100949364581849158054887438) (lf 8265006131814288850990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17181819116) (lf 85221681463310) (lf 17181819116) (lf 17181819116))) (node (node (lf 663567) (lf 900806791725080606) (lf 1098959680724205588) (lf 663567)) (node (lf 65424767508519) (lf 7896071241543333707806) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 9298122882434240004148) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421719) (lf 936839992360697894) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 156136825323532) (lf 136352529481772) (lf 882795693897973796) (lf 156136825323532)) (node (lf 4362592311) (lf 819747496393097256) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 1135043458425126976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249018081) (lf 1062963871671484496) (lf 17249018081) (lf 17249018081))) (node (node (lf 8486285992611741450374) (lf 105558351282211) (lf 17180721208) (lf 8486285992611741450374)) (node (lf 1646665) (lf 819749695416352812) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1130493675550572552) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 1153029265873731592) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3211631) (lf 9002893891570336563214) (lf 1122313)) (node (lf 4362461229) (lf 6641584558137745408030) (lf 4362461229) (lf 4362461229)) (node (lf 16309199059) (lf 1144009971320078382) (lf 16309199059) (lf 16309199059)) (node (lf 68727329415221) (lf 1130512368053829652) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3556941829) (lf 1144001175226966046) (lf 747680005273993238) (lf 3556941829)) (node (lf 1107989974220062870) (lf 8265096195010743402526) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 7896107283534492270646) (lf 1810635) (lf 1810635)) (node (lf 140754200477940) (lf 10402725944) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1843393) (lf 954858784151855150) (lf 140748494929956) (lf 1843393)) (node (lf 17114325175) (lf 7896107275837910876200) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 1117015866312753224) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 138004547862632) (lf 3482023) (lf 3482023))) (node (node (lf 7046766629) (lf 1144019869408149568) (lf 1098986069003272260) (lf 7046766629)) (node (lf 57729259970569) (lf 7822320301741961707564) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 1062934733338279944) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 639588118806249484) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548871) (lf 3342661) (lf 6051207673089068548108) (lf 548871)) (node (lf 7046897705) (lf 954873085252239432) (lf 1098986069003403332) (lf 7046897705)) (node (lf 99135164195684672269221896) (lf 954857684640317484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 1130537656016338952) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520453) (lf 3342703) (lf 936826793724870670) (lf 11342520453)) (node (lf 368681) (lf 7895963155152276619294) (lf 368681) (lf 368681)) (node (lf 8929188018558074372242) (lf 8265105211006091182126) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028083) (lf 1130534358286712852) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295408787) (lf 810740302842593320) (lf 882787994900561942) (lf 14295408787)) (node (lf 35737953542185) (lf 1117010365935960094) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 1008906378532208694) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 135250333057080) (lf 1024123) (lf 1024123))) (node (node (lf 352291) (lf 1008913530592428078) (lf 891803990382542886) (lf 352291)) (node (lf 4362592313) (lf 954855485617061928) (lf 4362592313) (lf 4362592313)) (node (lf 1892581) (lf 9372081006510169096264) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 138005219033192) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 9076734909961325903884) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 138549404860494) (lf 1071965570348154950) (lf 15772000427)) (node (lf 15772246155) (lf 9371954890327439704108) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 1130512367516958732) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 3441021) (lf 6125057704176870785044) (lf 1155085)) (node (lf 64325255864371) (lf 6641611579735509680158) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 9297978767246163886132) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 1130538756467507222) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84023517546408279781031942) (lf 1008913530189774888) (lf 9076734915458884042774) (lf 84023517546408279781031942)) (node (lf 2056383) (lf 7895981175048344272936) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 1144050657008795702) (lf 1843421) (lf 1843421)) (node (lf 9335178535360133824700) (lf 1130538759554515012) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517145063557) (lf 1008905283517022260) (lf 140748629147686) (lf 99517145063557)) (node (lf 11953940559313576148996) (lf 9298167911833444024360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315726437) (lf 9298122900026426048596) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 5534662808028219293704) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 675618016410648590) (lf 10000375941)) (node (lf 130304812884133) (lf 1008923970718318659) (lf 129749620686936) (lf 130304812884133)) (node (lf 1062970471896088716) (lf 819750794927980590) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17114718439) (lf 747682759824424974) (lf 17114718439) (lf 17114718439))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 7305793440084505690132) (lf 96217938911367)) (node (lf 134702322458773) (lf 9371756724247253647390) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 954862082686828596) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798700558169410289718) (lf 1062939682415673380) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782145159) (lf 107213927071788) (lf 747687705076613156) (lf 118209782145159)) (node (lf 499757) (lf 7084360464600666636328) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 8265096213702441074752) (lf 15101321431) (lf 15101321431)) (node (lf 17249067257) (lf 1107994370387132486) (lf 17249067257) (lf 17249067257))) (node (node (lf 88859811120685952352403462) (lf 954870335600754742) (lf 1107994367903711288) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 7084360466799689891884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099008066820014244) (lf 9372081019704308629600) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227943) (lf 747672310840082440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 882783596854050830) (lf 4765048839)) (node (lf 131403384971407) (lf 1144037463741677664) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 7822320302841473335342) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 1130537656418992142) (lf 1990771) (lf 1990771))) (node (node (lf 1225023080049508360) (lf 954849988058832926) (lf 9076861015148939018260) (lf 1225023080049508360)) (node (lf 93696104730989123407855654) (lf 7896107270340352737310) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 1135043457619820596) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310192311) (lf 1062940781927301158) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1288081172555022350) (lf 1144021519279570988) (lf 9002902910864219226148) (lf 1288081172555022350)) (node (lf 4228309023) (lf 9371765736944066543656) (lf 4228309023) (lf 4228309023)) (node (lf 141302345490641) (lf 1008916274136858696) (lf 141302345490641) (lf 141302345490641)) (node (lf 3187075) (lf 10402725976) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 963875884313002048) (lf 8707755023276515573828) (lf 31338833174565)) (node (lf 48933703852103) (lf 9297978762848117375020) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 882790748243132424) (lf 16577781927) (lf 16577781927)) (node (lf 3309881) (lf 936823495189987336) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1153011673955860492) (lf 1204357)) (node (lf 92919873962120) (lf 1008916280780783688) (lf 936857580050448454) (lf 92919873962120)) (node (lf 114912455598217) (lf 1135001672419491884) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478765) (lf 140746616168456) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 3162487) (lf 78072305614862) (lf 1138699)) (node (lf 1466419) (lf 9371702681051725103134) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1117015864567922734) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 1130493676490096662) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670933) (lf 900812289282998307) (lf 1107967979624529942) (lf 14295670933)) (node (lf 516157) (lf 9298167906335885885470) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 8265096208204882935862) (lf 1728667) (lf 1728667)) (node (lf 2056435) (lf 1130512371275055172) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1135002771931029550) (lf 7305793449980110340134) (lf 1400995)) (node (lf 140750441922748) (lf 1134999473396236328) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876131) (lf 1008923970718318670) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 1130537662727225452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 6051198666989325418510) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 963886874261880899) (lf 9076861042636729712710) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 6715425586424339398702) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 85221547245580) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988683) (lf 3383707) (lf 738671709728833556) (lf 11610988683)) (node (lf 64325255864341) (lf 7822203200455068467230) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653250196) (lf 7822284277342989189172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 137999715598372) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546503) (lf 1135014319756378152) (lf 1071939182068957206) (lf 10671546503)) (node (lf 1400987) (lf 9371720700947792756776) (lf 1400987) (lf 1400987)) (node (lf 2072797) (lf 7896107289032050409536) (lf 2072797) (lf 2072797)) (node (lf 14093884496544365527102) (lf 936857584546742342) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229502117) (lf 136351522775092) (lf 891820483057057848) (lf 125906229502117)) (node (lf 15369576645) (lf 9372080988917983051816) (lf 15369576645) (lf 15369576645)) (node (lf 7852630117) (lf 9371954912317672259668) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 639585919782993928) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 7231862345302922264590) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1135024764781297750) (lf 17180721240) (lf 1062944631225090188)) (node (lf 61028331806791) (lf 1116992774823395374) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773452463) (lf 1130511268139532302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95668115988618) (lf 878297595452440606) (lf 891794097059708948) (lf 95668115988618)) (node (lf 1098977826827436180) (lf 8264961087021922041886) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 1135006070466002996) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538359) (lf 1130538757407031332) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237129) (lf 963864884028997667) (lf 90165859516452) (lf 1237129)) (node (lf 12953559213) (lf 7896017203845363302440) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 8265105220901695832128) (lf 14967038111) (lf 14967038111)) (node (lf 17249067201) (lf 140750776918086) (lf 17249067201) (lf 17249067201))) (node (node (lf 100616656707719) (lf 136351656992822) (lf 6980042808) (lf 100616656707719)) (node (lf 118210990497927) (lf 7896017206044386557996) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 698136016694919176) (lf 7047274567) (lf 7047274567)) (node (lf 3195179) (lf 936823494652919816) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 78072305352718) (lf 13355786375)) (node (lf 855780147877691534) (lf 139654621061246) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206729) (lf 9298059828740921819182) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 698140415546802196) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 7305649325995941199894) (lf 12013707411)) (node (lf 135801968418967) (lf 9371846796239801221150) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 864791189248278582) (lf 778333) (lf 778333)) (node (lf 9372063017957968232630) (lf 1130537658029604902) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14966579351) (lf 864786796906020910) (lf 8707800041680603316260) (lf 14966579351)) (node (lf 8523341855) (lf 7896071247040891846696) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 8265096218100487585864) (lf 15101305041) (lf 15101305041)) (node (lf 3285391) (lf 138004682096728) (lf 3285391) (lf 3285391))) (node (node (lf 2751782921) (lf 1008913531800387648) (lf 936856480538820676) (lf 2751782921)) (node (lf 48933166964745) (lf 7822284272944942678060) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760200) (lf 936833943771676680) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3522875) (lf 74773770731528) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 7674728317161321299980) (lf 1204359)) (node (lf 11342758024) (lf 1135017070347386952) (lf 9076734941847163109446) (lf 11342758024)) (node (lf 114362699792520) (lf 9298113870836938735660) (lf 114362699792520) (lf 114362699792520)) (node (lf 15906726061) (lf 698140415009931276) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033287691) (lf 3309943) (lf 9076861011850404134926) (lf 5033287691)) (node (lf 12282405043) (lf 7379472335485979164702) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 1144050656471924782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028021) (lf 1130512368188047382) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 30238650327059) (lf 92369916117032) (lf 882787997316579350) (lf 30238650327059)) (node (lf 1564861) (lf 9372080983420424912926) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 8265105215404137693238) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 107760394633284) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88253503491431971867082756) (lf 900818886352863267) (lf 891803992664358950) (lf 88253503491431971867082756)) (node (lf 614467) (lf 1117009267095404584) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 136354475016270) (lf 1892515) (lf 1892515)) (node (lf 3162391) (lf 1130537662861443182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3211609) (lf 666610817155891214) (lf 4630618117)) (node (lf 7315234859) (lf 136353669611555) (lf 1071971067906162768) (lf 7315234859)) (node (lf 15906513037) (lf 7822230230848925761582) (lf 15906513037) (lf 15906513037)) (node (lf 69826438324271) (lf 1130534357749841932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2080497675) (lf 3506559) (lf 9002758786880050085908) (lf 2080497675)) (node (lf 93091568025198314593337364) (lf 9297942726354516951070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 9298023803242437673012) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260727) (lf 1130512369127571492) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14429642887) (lf 810742501865848876) (lf 1098960780235964438) (lf 14429642887)) (node (lf 1548349) (lf 7379481348182792060968) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 9371846814931498893376) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 138001997561926) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526037914533249156) (lf 1144013269854748707) (lf 1062957271447273528) (lf 8412526037914533249156)) (node (lf 8412670170696942895236) (lf 783720898397323308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1117015867252277334) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 738665109437841416) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 738668411193950222) (lf 1543577607)) (node (lf 1433647) (lf 1144031966183538774) (lf 140753863868504) (lf 1433647)) (node (lf 61028197556239) (lf 864786791201767470) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248936145) (lf 1130517865209397262) (lf 17248936145) (lf 17248936145))) (node (node (lf 122893) (lf 819741998096760862) (lf 936830093333495828) (lf 122893)) (node (lf 65424767508531) (lf 7379562407478526738462) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108003719927611542) (lf 9371900851529957670964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775440087) (lf 1130511269750145062) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269907) (lf 1008913530458210348) (lf 7305793448880598712356) (lf 1269907)) (node (lf 16980091053) (lf 9371756729744811786280) (lf 16980091053) (lf 16980091053)) (node (lf 53332690018385) (lf 1117015865775882304) (lf 53332690018385) (lf 53332690018385)) (node (lf 17249050849) (lf 138002668650576) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005338427527) (lf 1144014371850010678) (lf 135247849783352) (lf 127005338427527)) (node (lf 1035937878814244998) (lf 9371756731943835041836) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 698140414741495816) (lf 7449927719) (lf 7449927719)) (node (lf 3195187) (lf 7674728314962298044424) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 7674728318260832927758) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1144052856904466556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1008901980485697582) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 137998641856532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1134993975838007326) (lf 8707601875600417259542) (lf 1220629)) (node (lf 1107989974220161190) (lf 136350045683742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696389844770111562) (lf 9298023804341949300790) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 141303956300021) (lf 138001997414456) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8191210140077751713934) (lf 95662746656814) (lf 1153035864822644772) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 1117010368754532424) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 17180876888) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 1135012667535679552) (lf 107759119564868) (lf 57727112241161)) (node (lf 44535120437257) (lf 9298023798844391161900) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059530792) (lf 137997836812296) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3440961) (lf 6051171644292049518604) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 891789699013197836) (lf 1335435)) (node (lf 7181017131) (lf 117660831105102) (lf 1071965570348023878) (lf 7181017131)) (node (lf 5302214667) (lf 9298122878036193493036) (lf 5302214667) (lf 5302214667)) (node (lf 16980484325) (lf 85221546852364) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3219847) (lf 7305586274501646270484) (lf 13624254603)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 7822239241346715402292) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 1130533258909286422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256632915856606773254) (lf 963862685005709347) (lf 891795196571336726) (lf 10256632915856606773254)) (node (lf 2056381) (lf 7084324435803647606824) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1117015865104793654) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 1062957274601717828) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414894044026257412) (lf 954870335466537012) (lf 1153035864956862502) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1117010366607048744) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 139654620758094) (lf 1990819) (lf 1990819)) (node (lf 3326231) (lf 630578718380752904) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 675618013189423118) (lf 9463472261)) (node (lf 7315234829) (lf 1135023665269669972) (lf 1071971067906293840) (lf 7315234829)) (node (lf 1062970472298791108) (lf 9297969756748374245422) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826438094895) (lf 698140415144149006) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5301854223) (lf 116561319460899) (lf 81369766494228) (lf 5301854223)) (node (lf 134702322573461) (lf 810734799580200990) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 8265042163909842763828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 65427854778423) (lf 90170356072484) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118209782145171) (lf 878307491996762156) (lf 747687701855387684) (lf 118209782145171)) (node (lf 8389140541) (lf 1116988376374165544) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 136352327385152) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002361) (lf 1130533262130511942) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88858040197222780681601030) (lf 864791188510081078) (lf 108857557303352) (lf 88858040197222780681601030)) (node (lf 47833655336967) (lf 1116988376642601004) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676901) (lf 1144050659156279382) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 738665111585325064) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3309923) (lf 747675609374965774) (lf 2617368583)) (node (lf 7449468943) (lf 1135030259721961539) (lf 1153056760375722092) (lf 7449468943)) (node (lf 100949364644900102929465358) (lf 1116998272381616174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973843152) (lf 137998239596558) (lf 15973843152) (lf 15973843152))) (node (node (lf 106505) (lf 900827138461597726) (lf 140747421188116) (lf 106505)) (node (lf 65424767508503) (lf 1116998271307874334) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 9371909858729212428340) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421687) (lf 1130517866820010022) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 156136825651220) (lf 1135001675037114412) (lf 7674737337554715590692) (lf 156136825651220)) (node (lf 4362592303) (lf 7896026211044618059816) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 1144050657679884352) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249018049) (lf 1071971070926241872) (lf 17249018049) (lf 17249018049))) (node (node (lf 8486322021408760414342) (lf 105564055650368) (lf 1108015258624950328) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 7822239236948668891180) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 747682759421771784) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 7674737322161552801800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899282953) (lf 3244399) (lf 7674737325460087685134) (lf 4899282953)) (node (lf 385069) (lf 6715371534432717832222) (lf 385069) (lf 385069)) (node (lf 14295916691) (lf 8265096203806836424750) (lf 14295916691) (lf 14295916691)) (node (lf 68727329300565) (lf 85222083985428) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5704425477) (lf 774711505823563816) (lf 7305658333195195957270) (lf 5704425477)) (node (lf 9076653868811560468630) (lf 1117009266424315934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 8265042165009354391606) (lf 2056413) (lf 2056413)) (node (lf 16712122612) (lf 16845176888) (lf 16712122612) (lf 16712122612))) (node (node (lf 15033958558) (lf 954870335063883822) (lf 1062939679261524004) (lf 15033958558)) (node (lf 12819226783) (lf 8265042157312772997160) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 9298167929425630068808) (lf 843843) (lf 843843)) (node (lf 3514795) (lf 130852286480488) (lf 3514795) (lf 3514795))) (node (node (lf 31338833158153) (lf 1144019866924638272) (lf 1107993268392230980) (lf 31338833158153)) (node (lf 57730333810761) (lf 8265042159511796252716) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742763) (lf 1130533257969762312) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 639588119879991308) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p38106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe640793e703854fde1359170a7eb0e542ec84b507914fce0278152a7934f243e653b785b60abc3f093b6a7e3174416d93b726d64f8a9f7c80927db22749f5c78501014fa6966880aa7cf212c3e553e58a0a10fa9f1c5a70be94f869ee85f4a7bf17d41e393dda6ba218a9edc25d03854d861c985b5091e0ea226cc39d08164d8226bc4d70a0613629ecc07b25e54f5e23d84d4a7ab19ac2e085a2a7a7054485553d189220ea29e7d3c3278b4f14091527f873649fa9e6c0570246000c04053cb85c64eda9e4c7f110da17c29e3c395079204849e2d3ad10194f0e2ec84bd07914f069d1805b277f21ac9dec0812777212c3c542fd8bca01bc1ec42fb85f60c8417e535783064d5a9dcc6a705361aaa9dbc18527654ed60c282dd03ea07149b585f6a6e306140f981c326e202029d9c5d100c607121e9c39d07a54ec60c280eb05b6071409193af8f924eb6441879a85a701d41eb42cf85a60c6416752cb80f64b2a9d5c1330a9e135219dc33b196e0d245e3433b867e0ce419d8bd4a75313fc27c837d0e714e9e36a87948d6302fc0608a7a8d571ac42c586aaa74b11bc2938448a747173c2fa53a18dee45da9cfc5c503714e7604d80b2a73719ac35453998cd61704354539786f20bd29cac59f004d4e4e3f8886ca72319ac9c346f38e1a1c2c3b146ef8dde164c379538f831a07862f381e0a71b0dcc974538b819a089404d82528fdf0c543fe87ee85d30ba49c4c8b30fbf226c3ef53878bbe1ccc37653858dda1bac17984d2a70711f433b488b913e222a9c0c09b01954dfe0c78225004d4df616e81c4a6f700642d153798bba0f1e1ca83c6a6ef0e5403383c8911b220c4465375852e0cd29b9c18d0bc6168a9b8c0d10f091ee63dc889f0f0d1f5643388930fa94dbe2f9936d83864dae0688862a6d3202444e8784a64f005c993536788060fa46f65365844609ba9b1cf0505563a22414c89b10514d8602283b69147168c38786710a291de64518779109e157a1d3c393074d4d7e1ca83c4a6bb2274404535b85ba2d6a0cdc18303354d66387866d0a294d5e15585ad007206729aac5ab07f217d29a9c18500c60b6c0e187e186161f0c44e87e0a6a31a8c391534f8266153c0bb534d8aa20e0c39d534b8a560eb422053498e1a15343738738a68f0dac061816aa68b11c433253438d3e1a342d1534190a621543fc533f8e1614b434a8726a67b0ddc39d44c389864cee3bd87aea673157c99bc49302bd1c962978724a66b1c2c39187250cd616ec2d153338906009400b84d509a617941eb476b803a005c2a780ca8ed300243b5876887b701e41ed53318e1a1b2c39c85030ced4cbe2b0872f265b22b442643db873a133c2f283daa6570e0439e53298b9617da3f2c5ad03351e561be87368ee71dcc3ca44a185f2135414b847b0225127624e84a10a291dbe2aa817e8ecf1f843f287670ede223c43486c70af617d2993c01d01954c9614f8334a64714ac22253218d3a1bfa98fd30f0fc520e63b7883909d11cf6386873ca63b220c3f2531b8736062c0288026a63311ec28a5317857a0b0c19a5315a62617d295bc00500024ada3c8c89f0f2121ee44e887a9ccb0d340bf4e639cca398c28a5313a61e2192402c84b10094ade08192b709d14c4641b930f913e1ee2986c16d019d1f0607783348eef1ddc3e040a582b20292985c8692613220c41c53078146032a982c2af19a94c0e1ce83d4a6030e741eb52ff8bc24bf62f48270a5e70e7497952fb857a170c33786aea5db068c01347aba5da1eaa97cc63304e94bde22d927d8efa1ec23c1c7830f55208693e8820a5eb1c340f085e30bce1cf2979c5e907ad4bc62f381dea5df06340f0481d903a4bb6457884ca5d7041c0868026a5d3088c13a52e78a56129a972c5350a3a116c3c1881ca5c70e741ed52e1873a4b7e2f483daa5bb06342f481e0a58f18a496352db82f235623c9c76f0f254b6623d84ac8f271e4c08152d7915e207296ac8830f2521ce4498872a5a719ac35352d18a4e110295bd2b70f214b3e3858724a59b227c40052cb8bd2077a964c84d105b22bc41652c788e2110a962c7a3109d1df63be88208f071e0c961c84d0ac14b0693c884e8ef71dec41852bf900a212c3df52bd869e4a8295dc4e92573200495bc89f106d4ad63ed889b0f491cde3868736a56717d4958c801113e2192957c15502b2032a453c7db1136229a956c22304e118be111862f034a0932955c5870dd94aa63bf88a8a54f029c30692a0a54b177c37652a3831e064419a52a18446094294fc4250a294a7618d8270a5371c2c1ab86310e4d4a063839280a53301a4046800d01954a5e9418388a52b1fd43d1c8a50f454a4e1a9822303424a4421b824ca52306841a9824a8fb322943ec528f873e0e8428a528d816206b4129528b81ee19e42545289852e4a1e111835306694a16291815ea50749e43fa52818a461c5293fc5c1076d1fee3db80d1913a1f0a067c0cf002a03423c0c7810ff521663b388590b0949f644488b4a4f711ec2545279914a228a93bc069019549d63f99273915e1eaa938c8b70f6721543d948ad915e22b2937c0a704a149b61a9824ca4d722b445787f2a4d314d429c8af68eff1dfc3d352678a6a1582932c51d067a057a931c53906c205a22b2c423087d158e2b284ef0ac54986305832f0a29) (ReplayFast.packedGroup 6 0x45bc0e24255857e0cd20efc0f10f9a01b487881df00ca457c2f4930121e2077c032915f01e2102c8ac916b07ba1f3402e90530bd24534036818d01164ed49fb81dc83bf03c43e6806d03be15ec2f483d6849f093c18d8254a2db1b6c37f514388164c02436c063030a50ac9d793b290870fe442143d580de0e7425883d48f9b03c4878914300c6077c8b685d1229a15ec0fa83dd22d651741ce917101e115ee8b590f103be0e74078916d229a15ec8a181850ba207d416d93b30f9a1fc441e886d26aa17d48ac85a50816136424484e922e312c425c82fd22e915ee2bd80f12512077a855c06f260115ee8b6914d03be06348b590f101e2022c20592cb22b20b541c99177276a45c4855857b22b245b48a6820701e21bdc0a884ab289d42ae0c681df01e245641c992cb05aa45b48b590f1215615ee8ba85cd097215ec9e953b5a2da081c07885cb26d64f4a855d16d22d643c40ef818d25960b548ac85ab22ee0e4c078815121565124a1d866b09620c329d8c03b10851e6e0f8879aa74301bc979c5e126014a2603792f28fdb0de494447a78f4e0c5442a87eca6df05b4064536d8fe21f328b9c2070be51d9e0fa876683bf03c40a881de9d771094222480983e20614994825d26d90c362ef830c8f37061412e936e876f153499541dfa15645b48af85cf229a45ac0ef914303ea4ec49d041dfa2be45b48a6916b07da42ac2e7839501e2063403693b121e203ac25b8ebb079245d4404880d0bce227444188350f3613a4a1584890926124416a917322b2077c2e0839b008a022c1db53b1829e03c29d0d0f1096e4ec29b5c03b26aa4ac4421532f83ea4eda978c1f526fa45be9b585f49f7b063417992f09d770e549e7479f8f3e048a44cc497109e209e452882690870e4c2d593d08fcf00c404047c3872a50523cbc18504c6070a3c5c49507530e4c1d44789830a07123b3c1850ba250ca362c35506690e1e0c2945104c64fe2186c7330dd5078603b818d05e60782092c5bb280d03c67de916b108612c49d0915f22da10141048ebb229a086407890f1099e45d4186880122860164a02937d0f9a1fc4092430da29a03c409c90f0824b17343b3883d10da226427484eb2652146436240f189624e848af916d080a082402b80f1228606142e8940527e207148b787c328364fb2078c05709624e848af916d080a08240c692cb05aa1e248558125010203c40189158824b0b5402b916d096210141048ebb0f1a1e2c3c287f11096227441e886d11321f9c3cb84e909d64ca418681250a320e1c29c86c5265e45d436d86e717591e2602b900b0f1250aa9d0d16d080a0e542e7805b28de0f2296fc5a92745402e016808090874e841ce916d1f7a45ac202914d1086106480590f100f24ff403c916d07b645d42e692e1276a450a805c39d2016450c03d92dea01745b4202820927e245bc06f843d2015210e8b58fbd22da08649d0839d080a08245be942721e201e40a583d9215617a4016914300b2210aa13c39d097245d42f2942707b1505625b83c8a7433ef48af916d22d6105c202820904322e045be84b7096a43c48ba814b215600b49e085a9274245ca9edc18527b5210e1ce916d041202043c6878b0fe2212c43687cb2652210c8b885e107b14ff602c92df2285210e8b6807b00ea450c9fe9052906313dc418889b10854ff62e893fc9d7b01d49714eb98b56172c2f9443b80f64b82078c04f0736063475e8eb901b6037c829900b00e6026c013843b085e03c4a0a54718b9a17ca9c9d3930f1951be8b683f10b9e082440788091096227443587850102506c9f1916ea82f132ca0b546d8f9a16143f8886087af0e741eb546b873a01e426783d8a84f01d4a13546980c64ec2a33c52b09510f5e1ee83d68d8b1b14186836328cb14dc99754638bf61902438c89f10e11f860f982dd0fc24df243fc89310fd518611f85b12859517e00e80d2a8bb4ec49e948878c821f343f888868fd322bc3f483148f131e6c4418788a8b703aca2cc4910076040aa2bc49309d14ff60c281ef27f9515633586eaa88712dca215453855e125408154518baa11641e35443872a510a9e7c4bd05be4f3aa27d0ab229a45cc16782af092a2d32a21c1f30bba510ca26c2db27fd512e03185db276151268b59159215612448a69173059e12ac9824801831a4b2a257c6db05f512ae25584fb095d15ee248803b09d220dc41d889f1096200444b83a90af61b1aa18c06728611e7e3cf87f11079511e36d84d6a88b0e6c1db5443a7ce0f22a20c50b0a0a1342a1fc32904dd50f62c586eaa87700ec24880eb075250e609194378ffe50d644e8796a8670b6c0e25431a7ea4f9c9bec18526f9501616e82db280a45d2a17c8010922227c41b84eca85b17ec308542b81d6048aa14c1652701509e06d9052a84b16542cb8026a8470e5417193c327fe4f9e9f3880ea84305b49c0541f9002227ca0ec7870101506e06f900b006210f48ac5419887610bc28a5417898e1452a0ac76b0a29504e36585a2a823016c9fa540f85da0bc419a485b913e216c2c2540d831a077a447c89d111d2216407864110962212a05c003024550260c2805926fb176c9be54078cd61c6c3535405899e43c2a01c7a30f591b2611583348d8b1b242be86c4a80300c49b053ff830a17740e253fd84b6070a9fdc25701a5)) (q (ReplayFast.packedGroup 6 0x4b3406892530ffa439c0a691df22d244ea82dd20d24a6416c84b805f0ba2477c87d857b05b6439c0a6913aa0b707d48ef44498ba207dc0e14443888613f422450598bba019c12e844f273d4156314865ea0a309ac2f192eea09709ac9784d659aca12dc875503b8dea40be242867301e94026075811e85b3412c036900905b24b8482842d9a012412c16c83dd01164154a0290590baa053c81d8065096e1f0c40693ad00da0544817904d28560b5416f940d0bce416aa03d2f526bd501682a808b00da0f742f1940d05aa05440a7902f2076019425b942b275a20343e185cf20ad1f0e03287c2a7ff21342af53fd86e20e3a9fcc55f0fd6213a9f4c29705914f8e2f381dca76f08ac2d153b584be190204ec09d045d208e41190eea2b31ff4827d2b10bdd412e80490552012053c81d904b05b2413c82885dd22b20f7425b83c910224db4826938383da211a827c3dd0816415482b904f0ba207c49e08865259a1ff40a8902ea5eb4c24406517b8bc24b8a8b4c0630ecd459640b87a0a2bf50bc3fe430d8cd61bdc186514f8a4e10fa87dc5ab038943de08480f4a1db16a42fa500d8b6a0ea2430c25b03850b669f0900d05b200fc0a7886100da402481d905720aa41442e784b700ca0f249ae8863011a078c2fc50eb897a45ea6b2d0f3096a43ea430d3e1201a0b640a7815110c240ec817904d20ae412c82a93fd20a122be25b946890c3077c43090eb229622bc8a74861a1da3594228916322c242a48a081f510c135966b290f727f2450287bc05d05b643dc9f881f522c642bc9c184b7101a4eb4a1550f785b64ed48b1916121522186430916522bd43b687990ef213643d487481f50ba24e0c2bd935d21da218c21e93e321ed40360ef93b7201303740ef5007831a178ca068027053a03d27fbd2f522a207c489f4e45a7d20f22504c4a70a161102457c451096e3592411c4b7097245a22acc82310050b660a790071fee22bc0ef905505b2415a245c5dd03da51a216cd03b1c8a4024828839500ca12dc2e78a090792202c40693ad261213ac2ab855902a240bc82680eb006650ac090876905b213a404a816b09161ed427b5009a07601bc17e83d920b6412c17184b905f633f2803d3e1115e053c0ef900708a240222fcc5f90aee17da803cd652012036480384b720194ff60fa82db096e21b29fcc4b722894fde43185eea7e3453c8bc81f522894fb6251927ea7c301bc98153d58de21bac1bd93d18aa205da804c0d9201122be0ef93d100de22ba9e9c42501493ad675a8eb70a294f460ef9303115d4f3e16d82dd21f5459621e9164a78f173c1e353c380be096c2e881c2a78316ac2f94825a6da20929dbd05507fe415a9dad34927674f9c9b553b18e0619ac380539fa6724d229c2c5a90bf14dc61bc82f6a6a30b5437a48af915e45841f49178a67320449b681c2a5eb081c0f69146a5e3178c0ee52dfa5aa0022930c5fb110d45ce43f8640915f0ffc1f3916287b317a41ec48a58a3a4ce244fc5e72709227603293c6913701649b8489587e24f023cdc5d10f35224e2d391729013174440448898ba24bc21c3c5d5070d1f8602c87e09107019ca21486183ea4fc242fc18d25e92176388926090ab0fb496f485387364f52425c067284521261ca93c2908f019ca2647e583061f92422c70b26a11c6638387188333060c0cc419f8306067a0cbc183032d06760c1819c874b0e4c1d243ab87260eaa0e3c185038d06fe0c281be87930e541e441c3830a070a0e0c18503811cc638487308e5b1c24396472b8e121caa38ac7070e290f2e1ca83ca8e2f1c1c38b472f8e121cba3fec3f92761049637b81248f6b1ff43da47a98ffa1ea240ac85510291fc642a88528edb1fc43b647758fe21dd23c6c7f10f191f4642587d08ee3212c3b8483b909620ea407c84b101d1e76425879c90272224409478f91121e3a3edc89b0fb51fae45287ea862b229418a4817915e205a3eec8af0fb9210644188948843224c210422191260882411c89310451f5e44f87d6852b227c14a47cf913e1f3a3e9c89d0fa51d9644e87648b0b21842c2483f90be161240dc85d0b0913de42484f69033211427b4817907e13da40ac84709ed1fae42084f68843206421047d7902e10823e9c81508411f4640d8420862b1fac18a42958fae0a52110c7d104411f3e3e782208edb1f4c11040098eda00223b2c76500111dc63b880088eeb1dd400453838bba019c22883c6a6f317841e9406180c251429b5c06727fd0bf61ce82fca6af0fbca0842d3873a0b4a9a7c18b273d4d363879382a693019c9bc534782aa4d3a392c70b0e494cf62a19346a5bb08049ab52cb8e1a4cf207ac15701e919de3878676845f063c11747358e1a1cd239cc70d0e711cee386873a83bb06340ee41db831a076a0dcc18b037106de0c581b6836b062c0da41d9831a0762305c7110c151c8e38587228e431c2c390471f8e161c7a1ecc39d07b10a8e0c882a2890f0e84243417782aa05da393c70b0e4d4a061a592809f7b01dc7de529b8bca51aa8bbc37d269145d6386934ca2e301ec96e516b8a5e4a6a8afd14122ae17442bd515980c2019c825514d86520c8c17b50f1828a072406743c58b9e0e549f083c483bf03c40a781dea0a72e7c380875f16dd1f3609480268af70fe49b542bf8cd61bd20e2c5d1030a) (q (ReplayFast.packedGroup 6 0x46b42ee900d023e3fd402c946b26194036a438121023e3fd41ee900d113b01d497941758242047c7fa889d02ea0f74979900da91248ba0bad00d21ce4efc92e811f1fea0484a43904b235a05d4917889d25e649642d485d10bc24b8c258946b24a617d44328869259a4c24a00920d0812490c37f8b8d08d213aa806c121290e047c7fa904b235a0164a35925925c2402a3c5c495201905d692c8121290e412c8d685dd113a047c7fa805928d63e4c7c891df291e524c873802d0102226c3c387852776095c96680d126ba21ac3c5936b07920b5425890ed24ba4dbc00e931702ea05229b7d36f290d4c5e00680a1262e06daa49c89d28d6521c08f8ff5277e03b492e85a9112a00c4015920d205a026c98d489d8242521c82591ad00ea48bc2ee811f1fea0164a358071227649641f894950f96070c12b80cf02ca524c00194751139524e08f8ff507e2177402c946b01021e149ae9492a92b203ca49c7c324a5523e0909487209646b489d811f1fea477c4419252a09701cc825548d809206d20cbc2ab032d425e2e29096a8ef1714028944ca82b07743f6940ca7df047c7fa82090bf11e2e2d285c50b861e2c90653bf809a170c16381b6a76b16b4a1d52e1a77621ac2fc525f8cae497a304c609045d4ac62cc85890d59496e2d685cb262a50ea2fbd46b0bed048609094772059425e028944490f74ac41d34121a4b2047c7fa8121080a494a2bcd4150339048608f8ff50242014c02b80552276508484b4121a4b204848c185ad291a496c2e5946b023e4efc7fa4121a91a51ac08f8ff50242425c02a80810242425c92d92590b9651ac3c293bb10f621ac9e085f3241a15e49da843308a6490a090c049031652349f7922f073a4964a35811f1fea026c03a802701d24e040b292e101021e140689435291e12c409e812122754b8608f8ff500ae016489d91ad027a4b82a47c075023e3fd406692e304ae17a4a4754918b564efe9df85f2a91f11248d6548d8cbe047c7fa803108664832a0fc4a324a6215492e53ef823e3fd49f78031241a10cc0729242a7df507c90693ef0866490a9f7c11f1fea016c92d92590b9651ac22793ef078d4f7e2e5844f27bd507e08f8ff500b651aca0f9259291716ac1d3548987de494a9f6c04f27d94f6e2eb93daa90f047c7fa80db212d521625892e2a9030ab4a4054838b720e9aa40c5b703394c36068935d03861f0c12b930d227551fe08782cca8fb108c305547b852e0be298fd31f06155056a0a8102a8f301c49b75477823e037c7fa5475896e494a3c5c78b24b951ce2f481dca8d7047c7fa820924b1517608f80e51fe951461f485f2a89f4acc1d3543b806a08ec0cd543380760aac0ce542980c60b6c3c4541b8b8606daa02c03d07c6067498993a2a73f0a5c1bc82f8a67313e426a52898b0e4c02875c3532541416e087927a9c8b04b407a43d5807a16e41ea82ab100e1ddc0ce43d589220ea208fc14f24b20f54917806f023e1724980925307aa48bca2783dd081648342fc8865259a4e7a08fc3d5245e01bc08f8e450962416c97091aca0b712c482d93e09c8b44ec72291ad03e20544873946923bd416e1ee905a9c8b0f54917913b023e425c02e92531c8a0f74205920d072616ac045880105aa50eca0d4e4587aa4a2491743d5a276047c84b805d07aa40b401f9253096e43ac99c91ad00da023492c81e3041a173c1f69183079216b47225339896e017412d92590bba0fb40f89339079143ae1ee913b096e425c02e92590b9e0f2440592cd21d6490c207920d273f1ff4a0d50eb81ba425a08fc3d5205a00fc89d925300d2047c04683dd273e46b403190eb245e12dc2ee83c910224db49c191dea1d70f74205920d24b207c4875539f80d20f54816803f023e026c0c6939f245e0e742f48801004e07741bc93dd853a0be29cfc069023e412c92d83d5205a00fc04683dd2276494c03284b70baa0f24407886b24b201a4a2793c10cbe50cc9064e45a7ba4e8a08fd25307aa40b408f91de8ecf12dc1f383c8823f44ec08f87670fc64c3c92c8e4523051d9e8c181e30ece0b5492c918303c601a42d6821120a2496c2e585f110ca4c3c722d2dd28351d9e18582ab2835047e0f1809b00d208348ef91ad24b2018c2e8876705b61f2406893ad10c64d54906931b01d250a408f43d5a276494c06b90971c8a51740f1939f241a01140a891df21ce03ac019945107aa460c15581970f7a4b540818489092651142e0925c87ab054487391df03c608348d692590ba25014a3483d5245d514602281e3046208ec13f9183041a4d3c8d69259054a17449a9539fa8ba078c01b945128d608ec8c1820d273e477aa37c043049d51ae0f1815123be439c248946b230608349cfd1ad273e4962a35c5b903364afc1d4545d80d2029c0468045008648348c1824f0476514459081f923bd51461fc92589c8b035c84b80692276494c0458e44a89f081c8ef4e4587ba038c921840d28660544917920d24b2439c03284b7006e173c7228842a89b50340ee81b70fda06d2a24c5c5036d510e1918250a8670114207808ca85f17140da54278f8612dc41cc8391019416e205905aa84700ec1c980eb25be516aa0dc15121cd505696a87bca8230bec16d8b5ea80b17740a7815123be44ec45790e6a73f018c16d90faa1d717449e0886510c6) (ReplayFast.packedGroup 6 0x7f43f287bf100a210c715552f87c64e8aa8dc0df2a3554b60ac81552a5309ac0694877aa5221daa93d52700a201146ed55279bce010c758551f8a725382a8ec045088d4fee2028f149287144c0ab850102b2549c4a14eebaa5a5474719494392860c7419782510a26055c192850102b2111c1cd8027031a09c4a958eeb2a3e54b49fd8e32aa5b08ec11f8ec69dd754b412f825b1dd554b628985090a02143c723825d1cc554ae0ac815501a54fee70e8e131c32096c11e951e92874fec28981570a0205644a1823d047e3864a93d31b088d250e4a185010a26111aa92c3610711250e18e832f04a2144c280844502b2055c1cd802702aa231c4a18325255e542ca8f8657018639aa9fdc31d065e0944a92815702b238cc7739527004e062c2cb8ec70476079447f952b1e3e54b479e93fb0f8a4c3c9da8f7aaa5b4c042058212aa57144c28083a3088d4fee0ac81550bba019c9fd5527863a0cbc12895251dce38cc0ac815507360e7478f8f3d006e177403395271d8e08ec2dc81e5033654ac3db55278b1a06d4a938f7aaa5703449fdc86127f5549e0f18ee7073a3cf41cd8f1f006e0f8c2d595272a5320141d3552780ce17740ac81550f964f0c9fdc1c327f63982a92c51302ae14040ac818d004e548e1cd8446aa4307f498a87e4aa3f055c0ac89351266009aa8ec23d1c31546e0ac815501b6032c7095519839e085a422c52d06aa211241cc4b510724fd2a8bc5e900f651daa8ac1cb039a4b8aa89c10f02a554460a9804d0431543e30a86210b4554361d0839d09a51fde2a786db028a13522f5c1cd0bd50b961ae82e507121f7e3ef87f68c0f1c443038514aa17063c0c6826e876311c41d88418828704f40a18026aa1311c4312852f08f60eb4a7284a50aca4d0aa83c5370e1214743f5550588f6129aa81c2c729ad54061148274a9ff0e6c1cf843ea9fb187c30985a2a9f71a3c35085a2a9f314cc29b8d54a9ef164c2c386aca9eb189422354f38392085aa78c51d29b953be28e94dd258a157aa76c4690a6a53ae28e94dd29d34b142b054e7817e11a40b587ab0ac553961e68410a9c7142c28284d4a9c305aca6fc7ab0abd53761a380ad02c1536e8f88fe907ca4842a6cc1c904e509e60368278a7734ee416454d78b8606e213bc6d30a9a1ce2139c277064609caa6ac625087d534e23c8816a9a3072417d54cf8e9a532632594c8a9831b9ca6054cd8392532e8a68270a9930e0439d41db8bce076aa63c48301e953161a892cea98713ec26a54c182720be2a5fc36f0a8a1cbaa5ec5bf03694fbe07b93eea5f302d497c54bb8daa1ce2a5cc7090e0e361a453c8a7056920863418820a96f1d1ca5ac64b274d52ce3a994b18d2e1c8aa57c6330e5d52b60e99396a957188c30b85a2a95319e494054a786c61cb2a52c3450d061c52a3ac35728e9528e111838104e9528682582faa93f0a5c166549d8a0a1112a4dc5bd288952660e782f4a92f12a4a4ac50b08894e269c4872ca927043c2544821868a208438a54758a5251d2a47c64b070209c40398274a91322b4397548788fe03d2415c7a9105551d63ab9368a8d716fc0db545f8696148c3068716a8bb0684a1d871b049950ee0d082caa83f11ec26953ef8cf20b320dec1bd05cd4fae0398026a6df020c10c53698c4e4b3a98bc8a90fe2156a986c36f0e5a4b86938816aa4bf17941e9525d814e183412852598c7e1cba929d40302bd208645382b688bf1cbc410845ea45f0ca4126520d864609328efc37304e946b62a083bb0d7a137c23c84bea3071af439641638202058a89dc5e5215543c6359872ca1cf045435982f8a05b0724137500d8efa116a7fac07926051ec63c787b09f2701641f785dd01024da41e44f918b7250ea362c49100764aec1d445f7808606d21ebd481055a4c7a0bac03d29024afc9b041218bba070a08fc6ad0d4e0a5c36240ef82ea521c090811f1fea03bc029805700b2016c89d91ad245e178c135917121e24b8a077c5f7245e496409085e1290e01d41eb811f1fea03bc873802d23be4eec43593ee81df17dc9178121290e227408f80ef24be1062077c11f1fea3e447c98121290e40348c1804d00ea03bc92945f7a01a460c92c811f1fea0ee42fb8029006200b4015920d21ce40b42e2925d25c251142198416a4bb49642e7811f1fea0fc42fb802b205a497412b9487013621ac0668071292a44ea970d46b283d4976a43811f1fea17dc015902d013600c4906839b005a439c014925907e2173c8069183031651ac090925d0792203440893ad26da1e3422491ad00e6414401382d501da4f3489d525d823e3fd42fb802b205a00b48738031241a00a48069183290e04847c98f9101de01c4a3a913a81df026c2e2839b0316009c077810503720914121833504da0332828c07320a1490e0b6807128be05222fbc11f1fea49641f891df277621ac92c811f1fea0fc42e785f6a3bf51ac08f80811fe940360ba9487023e064c80680730425403608f8ff524a6047c0c98175290e048404d821304d603320bac121290e477c44e900d023e3fd40ba9183005e412c8d6805928ba490c2049259241a497412b84490f8a4b34a41525da90e477c03a811f1fea033404d925381be40b28efd253245e0484a43900d023e3fd40ba9183005e412c8d6805928d64fac09094872096)))) (q (q (ReplayFast.packedGroup 6 0x54a47284e4d8eee1f92725c48b0b6e039472584371ebd392e2db8ddb108638f60188eb91bcf16ac43d4ddb886e10f478846558caa16da421c5b703c6210c6ed8a0b01a6379c0398e3c9bb708240fd8ec29087210c0f1848b1bf2282c0fe8dda9c7b082406d8e5c9c670824a814a0b8092282a6fecde71bf2377c0fa8de2941716fc12481b49087210c4a1c00b007e034a421c9431dfa078c42181ed1dc5250e0f18843040e07c4769484382ae05640c6806d2a86009c069839d086e104404647fb9dba07c47ac45b79c663d7423887fa8af316dc15885788ff71fec78f8e331eba10cc24547fb8ff6210c039806d1cc2036c6fe48438ff6210c6fe803114163b9c6fe8f3d12863daa505c8431bfa1fec03a8e4a928707bc5058e9d00e2392a421cee710861fec1978509064a143c034806f00d639841378f3d1d3a3dac269825b096e31a2421c8431bfa0fec7b548438ff601bc4a18f3c8ff7210c7bd8e331eba10cc78f85ab1c7a3cf49798f8b0ff600a401f80491bfa3b1c1fe8203074e38cc7ae84331e3e4b344328eb88ff73dec7198f5d1c7a3cf49798f8b0b960e742198f1f0b56055c0ac9425016638fc01382d304623b9c0c58e611d8e017c131803d03d61fea71ecf7b1c663d742198f1f07c60ee4197831d0a12143c0ac8e4d1bfa00fc0598f6b029e093474e84d32a6a38f2726d2af1c97036c7304e43807e023271fc15702b2063403d80268ff71fec0cd4e339c8638fc7198465065e0c7412685130a020564059804b087d390e232851302ae14040ac8e431c9603747304e4b80d203946fe4e43a63610fa71fce3f01c237f271fc0d91cc2029c03488429c7b055c0ac953e9c5f15140b54e2980d24aba712c52306961c5a70fc11b0d7a3a9270ed275071138661fe93fa9c2f01eca394e158a461c5a709c15502fd379e0f782091dc5375e3d488ab0e2d372e17a81ed05b62cca441d2df0205201636984d08917122c40280d701b6372a402c48b01a620146e58e1300ea01cc0388e251c3a385c70f8e2b07de220a505c4b71f25201624580df1b9e122c06f8df301be122c06980751bd601cc03885090a1e134c06f848b1bae12dc6ef85dd01c637bc0698053065e0c74192832b1bc60bd416d93830f9602b44078be1079209441f084311bcd122e069806b00da01bc0348a0b100a386425b81511c2a035c7258e47091638f270ace1f1c3a122c70a4e218bba51a270cce711c49282e70b80d71c7d20169da8e2a81a738a40698a0b108610c404588049417210c0698e290862201418e832f1c32092c0d19425034a062c9ca861d0b460e7410681a10a120c94195850f02aa053c0a892e71cf20bd42698a0711be26644e08a0b0202046c7374e199086034c7148431100a055c0ac8e190316010c1068027073a1424192832b0a1e05540a78e7905ea134c4a088df1382282c056811b1c2d386670c88431c5210c440281e301ae38847218e2f255e3932721d2af1c8538be01e85b9257e3e42710ce1901ae210c7148431255e393472c83f91cb9386642180d31c5210c44028e211c3238ac7178e2b1c42078c0a88e1f07aa3852717c3f91c5d39fe26a93e09cf339fc73c83e307f23cca73fcf0d1e360fb478a4e79aa563ce2738c0d71ca12016756831d065e034c7bf804304963d04738804100523ac470a8e791cfe496c1fc87bf100a520a758c50f0a02010425380431d7e3ac411d8e2b07f212440448b7a9d7f0c741958b2502020b2458d4e718082010c03e85010a1e549c70c8e711d7e129c24880ad16493ab60698f7f00863d0410381fd1d593dfe71480d308e202327a0cf7f1e8238a2a95c3e11ecd3dfe7179549255e3dfc197832504ea397412f8f7f1c5e034c197831d2a5651cc0ee8e5d1e72509422c804304963b0c11d8bb6aa930cbc19282712a56035c72e52bfa57e0e9a758ceb11c41551e09c86db05f15516205889caa87055c0ac839b008a009aaa0c73f0e4538a671492af2a820374709554181c638a2758c23b1d6154fe0c58043004d38a671480d7255e3952a9dc13902a5034e0698e2f01be37e2a81c2051df94bf60a582f88ff71fec0e14f418caa210a706c04d2a05374e089815281a7210c06986551ba5034e0698dd39ba638346f783ff1be5383620284031ea5034e6e983dd25fa383420283f11c563d0406993b581ae39627a0c2090a261424280850f1d6a3d042d693b50b96546e98788650be138367068842a5fb374c4218e0d02b2055c98d884307fa196479440d3865e0c940ac815501a64bf41694dd3aa36374c06f8e2a9c1b1964706551b9ba637ca92dc1fd2769374e421815702b2374ca8d8dcb1bce4c6c6ed81fd24b6380670086531c19381602d83c89ba738146e980df1c3d38166f18dd38b56055c103953b0bea15ec43292cd261e546c6e58dd3006e3e441d493611bb61224702804d058e044aa9dc2072a7654f643285f8aa7717442e7820702ae0564966930f0ffa546c6e58deb1bbe374c7c8818d1bb601341ce8026aa73180c9b9553787360e7420a5535896e2832505c15702b2282c5068026a72b055c0ac859d272954ce02d953183fe0202a8ec1f3010150960ab815928493bae16e8b4492870f847b548439286144c280951d1286546c42192af01ae373a421c0291b96011402180411c423bac70c8e151c5e) (q (ReplayFast.packedGroup 6 0x42c167519fa33e44a416d91ccab3f567c5f955e9817a0dacaad55e7a5524a02af2c28318b9578e238865b8c52196aaf0c0b51d85577e2389054abbb053c20a55db875a5412aecd3bd0f595676ace87acabaf1a9c16655d58512308aae9c64b0446528ca4793812ba318a487555cf8a5655baae6c3ad0885572e16795c9a83a12aaae3c2970c960e043868223250e528ca4792aeab8b1d1c76e86d10c964e9c71683810446528cac6948f27024a42ae1c35306520aec125485f83c2217c0398ec2ab83414442f807702ed56fe0538f2eab7b341c1828b8aab770ebcab955b986520c6c19793b6ab6f031401355b5835256ce0458218ab63041401355af853619daad6c29b2b570b2c166804d03690ede36983b6ab530a6401355a78d361beaad2c353250e4a8c14d85a2ab4714ac1d6954f094956865f9827f18b9375e1a485231bae552aacfc28716e156763d1954aab37028c04d8440aacb1b94ab255998452009aacbc1cb018e09caac6c2712b1a09d2acac0210b454ede95193b70669564e142828917795646024939cab1f01d420a558d80e65032ac5c28b05122ca2ac4cc5d05062dc2ac3c79b0b460084066558585360cd2ac1c39b073a1042ac0c0bd02d554a62c585870de10b46a9482d0aaff21cc3dd557d866a4a8c11385a298ef01dc42f4af595ea31dc05f8ab295eb02f40608af48d631ac45c5557b850a323aabcc28b050a2cf2abbc6710b4555d60348ec2aae71064208806f25c555c603681d8aadf0eb421f556d814208baab5c0bf0a8605aaab4c55107061cf2ab3c64f0b45559636f85a2aac707240458216aac3089ca3e555f86ba4a5aaaec7810711556e29f816aaab31934a3e55578c961972aaac37b0669554e0d08f410591554608d853f02d155361d6954caa9f142c21f554d821e12aaaa5c52329b95526a60865caa7f0a5c09882f8aa6b0a2c14282891752324c61381a1044649b2a99c3af0b8d54b61d684aaaa57168ca9381d505ed54a61948252aa4f1b3c36c85a2aa3b022ca81c1a1043153d61a981af29cf088c12654c18c8a19242d154658e125192816c37320593a7601c8e9c9ce310147384e5d8bba397272cc20d1cb1529629a94e6a9430164a8e549387de54ca9efc3e927bd50162dc9404a8a3173ca28515f87f2457a730c3f91cc1520e1be94c0a8ef14bca7a530d8a8a4c32a1dc3532875065e01c81968ecf01943b3486180be218214ac18905291db60c3876c8443061c11047cf830e1f3a210c39708411f5e1cb87d68fa30e5c3e847d3872e1f4a9e8c54527a1460e1b491829ebb0d547ae4f2f86963cba737c06f1cdd51ce01e94828243019c09054638a3e5292a19c3fb28011e2e01d878aa78707c49e1484980ca2122a17c4590baa097ca314ebf8b7e3afa71fc39d1c7d5076028942e87b301ec1ec534f80a24d3aa09c3810c9e073495653fb839e01a410953ef8a8a228493988ad27d705ac12f94bea7a30dbc39653bd8696148c3d1927902be4fbc94053b583924e5a8c1c53d23054e5636786d92a1d4e0e2a4837d0e713c7e2938f1ea6f71484a6e52df8a8a49cc45692bf82d20b7c396529d8a6e157a93ad22f0b461c3c14d9286a45f073432492aca2df14cc28e855e9c5b192c3a391749c5738b471585148987130c0b450fb862e0932827c55107061cf409894a11d85220e0488033110540b694e838e9f27157c7c8d32d0e593e2e1bc902c9eff15441c187389ef713e42818f6b8d3a524a7afc13106f60bd27aec6970e413d0619483191e7b06841264f3984e209d404d93ea9e670d4c0d0922f28753cbe29181609e3f11cc2ba4f1b86460c5c786c62904a13bf625a90449dcf1b4c37e4ee38c621c9276ec3810c961cda76cc28318a93b4e36894129d8f0e0c2a891750e72191ca094ec387064f4275fc049049206e221cc42d08721452758c5bb2a71225601885ab11293ab60b88381019d3a9601785ad11293a7624982b10205112602c84489ce316ac82794009cdf103472142478b7e091c0da4e638bce5032730c1f521f539763e193e72851396603685e728ed380659f828516e519560ab81590ca937ae1d684189bbf45bc0e1494391be02fc501484385b607122dbc6950e45015602a8943108637bc2db8dcf81ba373a421ce59091516de24585b7086e01544a192af00ea37ac6f980731bbe210c2db8def07ce41647004e4d9c9a3ccc79783f31e1939367268f1507ce3c42726c3e107be3d4a4a1c48b1286393272ac14f09a9393672685b6870f019c1c34e51807a16e40cd4e4d82b218a40594e4780e64e0270cc0e51ca91e6e00d937a81e303c49de87be81e316e4a1940558b6e122c02a843d1c3203c232ac18b0092009a02ac05501e3122c2db80e5086e3d6202ac48b01ca03c40728055091616dc32a8075086e395232ac0e50f3619549578e548f3739442d592af01b6391c72680590f3539460728055073a122c71f80491cba01ec03e832f064a4abc7284e5d80f654b472c8e5581b6395272cc4370b6d394613a82191c2d393628985090a02143c9578e629c9716ac6edc5d10be501562458e4b00aa00c407280f19bb616da02ac07d108616dc0ac805501ca10dc0598e51046209244038e4d01e13946a458dda80ab16dc421800b00aa4b34a4580e51bb50156a0e815902aa016c02c80551db2) (ReplayFast.packedGroup 6 0x4a4416441dda5b657ccb4392db02f20772358cde5040e37ea0eec353071e59f414b81dd05f21acc3588ab3277a22c49e8874f19251ac61a9838f2cfa0a5c0ee82f905061acc14b88790d622a24373930d1751077614b8353022a01dc0a581390256077416488790b2a06b49bf9425066a1c341418ab3190e324c9de853f06de1eb40b4567dad0a323c3a5964b2cf95a2e35382caad0f57d4b4355f383420d4c1a5929128760b2433c80f725024aa494252918a460d2c1948f4125221834af94879abb221e2b44c52306960d4c3d088a1250a3cbca54871701ee029c166860d06520942b43c353071e5a1c3af8c8ead0f0d4c1c7968585061d7c5d2568382f2033ab40c7a31e5d59fe7858f8904023b42b3ecc4d190e324c559967b8a7e0dbc8c1811b235959e615d8334acef19e437f525d86964972b3ac03f049559c63598730acd71fb4af78159091602c401352dba5b6596c6ac83532ce20dccb35838eacb3088c13792ad016a18ccb2c8e2eace70dccb375671974e0a0c648566980da4f8ab33c27504de178cb24c06d28194bf6a7a86450c9259a4a6052dbace2371c0d083532cce0a5c164965b1ab20dc496d8b0f2c92324405e930d0d664bf2b38d6672cb635641b883532cdf1d3c1c7566d82a20b22b33d2db161e596c6ac8d2106ce599cb35c75f1b8559a638795a4accf2c3c0d0965b1ab20d4c1c7832106460ddc1b982c92522371c64880f7014e56043d6810f0f4636b4290815ca5b7596c96d56658f460572b31c3dd0be95986a7a861724e9597e10c82112cbb01b49c7565b870a024ab2cd271297d52660a094988c9f0e0432756578daa3dfab2ac4930e29594e1bf9286a9eb188ca7a565186fe192cae0958cac9f1b6cb26c14505f14fde35b86bb10b24fdab25c1db22e2076403b84d69e7b0a5cb0987ed0e1e3cf2b24c1a1039208420adc0f702b5525e295949690bf15441c1885eac8f0cfc38a56038dce1cf24c3ca9f2b022ef2049c093130e0a24611945d8d2e4dbe3a88702930f024c1aa8ee30c4e0a141aa96030342590cb1b824d0592517405880af031e04144c3936f004d580eb19960282b7029c0ad5645a8065602b21c6271e813cf614b87ed06f21c44a95409381263cf4b0e56418c2a51f2b1fc69d2c43043c1674f3dac42088c0498f3cac7b177c37a4f3d85163cf2b1dc6b32c7318cc39856378342093ab19c7512c65193e327864d2b4958d639f86d527521c8ab19c6271eb9588604996209d8f45d43218ec6ac63296c013562f86f205540988f5f066a0994761545d84460d54a2e487990f22cf2b16c1a7059d57061c0864f04e2179cab4485f90be5704ab4562b83923d7ab10c285192158761448c249e7b0d4c5d386291e791c963128724ac3318a4126560385162e9292cc54124b158061bf817eabf70d84ab555ebaaba22e24abc137079e135a049c0932bd658741b18957052e0de4144958b03924ed417b8f5f022a1acc54f85452bf34f448d6d27102d143c69e890e702d1255e0bf80932c3a0a241b189570f421ea445688ab2952308c6058f7ba1e21bfa4abd5eb06fe024cb0e96190512148c5f1895312ae0d8c19f8f2f02be029c06b80e301be03dcb1095f9184657ecb0094a9235a3deab00d5fb0a820dfc1b1833f0e0e228445588ad0f02460c396872f0712580435982d70c6604cc3f484d704364f6413851ad8e2e52a430682cf034e58acadb4f7ba68e580435e85412c4a22cc45a877b0efa46b4b018c13022a3dec0bb562b853204a4afe80f52c53425cb13c4fb0a16111ab12c72d2c471acc37f5621811611c47d6961f82da054ab0ec0932c3a0a24613561dabd6024c144817f1c5a308ab0dc10f053257f2b0cc0932b15585e0a78ec302fd583e0c895a8ac1b088c1c0864b1dba56342f392ac8bff192c8ba40938bfe57ac1458092aba70d8cb07409386c60d4c19f8093052e574c0d081c9276a0b240a6820eaba70de414b82232b8e22c43d695d315124be6a5f92f91c5d574e1bc81312c1a2e2a049c22306a60cfc04981a125220934053860d2b7b148cae952bf8efe3cba049c36304ae0cfc5b080932b8e0e2445887ad23062e74ade8a890a8a4afaadec36306fe04ccade85410e5a1cbc359863309ae2004956560d85f243c62a090f0abe7029cae9c71725523cbaae3d2790f46148c7978717014e1834875553589f252722ffc5ff0c5254d22ffd5eb2b8e574c3258381255a1c3411181552ad24a1c2f385ff2b19497693c87a306a6148c9de8f2f0e2e0ca492e55ebab26583414b833f0a4655e4af9943b01ee19e4af556158e22089c19a561386a606bc34d82caac1b5834ac94af595ea38baac0c5452b015846319865eac1f228445592df2ab91f3609787ccac1b0cfc1428c8f2af257dcaf980f7250a1bfcb05c7a9115652a2af9c1a106a60b242ffc6291e81024e291835304621fd4af987a324f23cbc9408717012616bc2ff560980d20232b03c69b0e0558163a393a6ac07116c1dd84f509895806aa58c1aabff552c5de55fd8252521aafdd54b1815116e23383bb08b557e6aa58bfeabef0684afa936f271d57d60d0821090f32a24af48b9c8edb029c99145ff8bfe1db443c8610abe71fd43f98707277a0a3c3f455f186d605aaaf7c15705324a1aaf6c523069657aeaf3815eab6f031cadb51cd835a))) (q (ReplayFast.packedGroup 6 0x1e8445683490e0e261caf38dd70cf208dc69e82d71aae1d1c6ad83691ef50b5e45685ff1ab60da48c185410fd2353c39682d705c204cc888430d94460a5c1a6898706e60e3c3a7875f2d0e0a1ca6c8a5d14c22e9c6e381c9276a50ec587830d293205b409d82cd05963e2c0269598a9b30d344c383732c620e3a186c6792d2e07249da94d905ee051418656318ebe0a5c4c3834d2bce19e4166815129e62e92a6cd3b502da5362acac3672ad550961b4854527a20b840b44a23869a261c1b9838f0e9e1d7cb4a8a231b8605e43198dc5161a5a74aa54a23ad2a0a1ca12834d130e0dcc1c7875f0e9e288c2459699174a370c1a48dd72a9608dc3d0969f0e0e0d341b982712b2a0a3cb4d5595839a0634ac282cd05960cd4085810503521c44aca9630ad3f0ca413282cd02a2085ab4dc7e91b8a0da468f5699869a0dcca85827504e6540419482cd02160414b18cba5039658c2b4ac1dd069a261c1b9838f0ebe308aa12c34d130e0dcc1c7875f2d0e19e4b4c4a2383ba0d344c38373284a5a6c9ce80b32d2a542c010815904525404ac28a22ad3b57fca5f4a23a98206a451182ceab0b1c3cac2569b808e01241675425814e0d344c38373071e077433c94250ebe5a66af38dc2a84b50946125697abce2e9ab49d69304e95a569ce80b3002a08a4a80969384de5a462f1940caa830d5434b9540a63314ac98c460981421822b47c7a329b95a2633592ab0d4d59f62418514ac9f0decb27548dab42523416450f18a8a0dbc93988ad21e152ee1be94baab430b242e182cca9330deca4c5555852e5552ac9d5932b4156ae16585bf2b5559be45b8730acb714bcb2d4987acfa261cb37567d930e59f2b2dc6250e4d261e4c383552c5b1d643924e29821658b24c3d65b03ba56841a695d91c52261c13f968783ba308a4c3c9872cfd38a60ee81791c5159fe3af8702acfb024c62e566f84fe07740498bf2930f261cb375283a5064a02b37c1dd01265682b26c2972c9959ae295843eacc319e4af356458a9e05140bb55c58bca1bb24c3c179130d2bd61b2836d1a45261e4c3964504fe5914351834d18fe57149bd87a124e62acc649836f15e959160ee8697184559062f386ec930f05e44c355ff8efe22da4c3c34d2bb2261aaf3d5e72a9557661bb966e930f57fc1a681dd130e0e3c3af827f1845261e1a69641064209fc0ee8c25184e57644c355ff8cf20774aff52918f524a42affcc912bce57fab20c36b06da2c42ab6d56d0669580695284d6abf3190cb20558989f2129aa56c50d09fe129a714cc9315660dbc71452fd8f420db493995809c5332446498ab31c5257fa943c62729cd23be94a8388898711e429f84c283bb077447786312cc1117e2a0845e833f55fc0cf486790e6219a8e6c06900da09ba709c135295923beafc809313d627bc47781dd0e165624af78223250e47340bf8e132b6e4bf413a528791de5624afc822303ba1c2c1a98e13250e0af4313824cab1323bcafc9600aaf355e4ac455f986a60774afc81a12c8959860d083531c673d0471956458eb2189cb05d20d071d57e60ee835311de57ce1b995e58eb20e3aae3c353035a59d2ae2c3772b5f1d141c7543b8a8a0dbc14b82f72d0a1acc08a95f891df0774477963317494b6e3ac86270cb923be0ee96330506323a0eec1dd11de0dccb004e6389ae01b473141ef840a08240f7918aa07b18cca5f48ef83ba0c841a995af034250ec16486792cb60774477837706464b6c1a9810f207a351c3d4851f069622ac38c860d049956beb2d81dd11de0ddc5b8965b03ba23bc1bb95e491df077419092db06a623bc0d0943b235b0b24839d60b207923beb2d88ef2b1140f607b8f3d86964a12786d05d05be40f2477c1dd06420d4c47781a11c67288c16448ef83ba4b6c1a9837506b60c8c719828315122ea4b2288ee9c67324c55988ef1c531e849398af49b9f1204366868b2b5d23be79780a71e19193e83281ed20e507760ee864f2cb623bcae28d5691df193c0bf864f2cb6373c4f589ef03ba055447781d303aa0724b358f3d1c662dc437981af2cfd23be0aa864f2cb6356c6e789eb13de077411192db19e623bc97e88012b1a179cb4488ad2306353c09984d69b9f193c0bf965b0c9e27bc4f581dd255a055497e4a6786de15148d694be8c9f4b6caf9864e9447054410c48ef84460d4c0d0824d0c1a0154b30464f82f20d4c0ee838f0c9e063496d8dcf03a60754a7a874f1c6623bc5338a2306de15147144e33acd61c3c38885a29b9f07740bc8353071e4b6c6e7874f1622348cae38d9a9c5302fcb4387ad02d5378e7198df9040e378a6e7d2db03ba05e41a9838f2cfa5a3c327818d044638a400d807300da09d432b92fd1c66373c6f74e29a81a19249c680b5161a0dbc71796870f5937f61f18fde8c9f57d41a981dd071e05e4111826f255a38a4327801b003201a43a792fd1bfa2ea2b3eca8916c22e2cae3c367069655acae387ac8c9f193c957967c8c9f088c1a9870d01964abc9c08021049606bc3274e29844609bc956965911d623bc54492fd1c5237f2b2cc36f2cb15a3e1a9968d8ebe0e3ab43c34b2b8d5a1614b82f4acfb299c53192fcaaeb01acaba52bf814e4afaadec34b2b795096af38f2ea52322ac38c4879914222b48c141ddacb60774ac481a10432068496d835302a2) (q (ReplayFast.packedGroup 6 0x7de021960883d307a40fb81eb04063f1a0fbcfbf03ee45120f4d1791fde07a48d057ab8b821a9abced7932f395e1ebc38d50af5304cc26957a780e201ccb4257a5851229e2bd1c27f18b55e6e58c979aab534a8cad48334af431fc42b0579f81b603747f3579d952a09fc555579baf360a0c13f8b1eaf372ed41438b34af33164c2c386a6ad17062c0c8968aaf2f01c40348152af2b0684107568b8b3e163cb45579385120a1454857918a720d84bc7c5610f5605aabc6ca81050e2a52bc5cd4909c634cabc4c30515a10d961b5951e837b0d940de578789ba3522a70c53906c25382aebc2cd0cd65684aeb4b1985120a141458b18af0b14cc25f57838b3a16543785781ad8a5dfea019550ae83005c0058112ad6b1a24b5a56fb8a5a5bea70ac34b0f4649e47978e15014e5d02bbec2912ead04d609a81d305f503c601880f0aef702043dc819aa29b07248a68f8aaef316fc0dc5723a69e06e42df843ea08f418416d9046ad6f5adc5b08b5106022dc2177d72319c503ce17780f2adf30034b7c5777801a002c0655577a51e55dc28a505d860e355a826d05d209a07ac83757758b821ababb9c62d0d261c82079c0f32edd5dc60d38087041d5dbe33982a282c70d0c2908162aedb14b4252576b8b761ababb4c12b2dd95d9e34e947e85d3046c17453afa75e071a888c369222156061b69580aecb153c9eb56d986f25b62b8bc35106e25c5a15bc291056d5d8e1a885b6a8db0614a3681c090bb181c42e5761867e1c5abadc6cd2eb55d7e2408514aebb1b3436b94aaaeb71b5ca875671916a59c2451c5e511455d661b3836f1a455d5e10e834106293b8e1a287188fbf0d5c77142e785220d74b5f87df05cd5d561ab86870e45542e00f80192a155d4e3199732aea30d5c19a56c9ad721eb2942d6c925095d3e2e086acae9b069410842b786860adaba5c5c1023d0ade15b96c4ae9345ac31887330dc655849a140c9803e00640645747803a005c06657458da64f5aba1c34f071d5d06306824e895b03dc256573f8cde1aa2b9ec5bb088d5cee37393d6ae7319d424182a2ad670d5c31896b322d55b5e1b9834f2dad5c3e6ab970f1a3d5cde14f82f6ae6b07241bc9658ae6707241bc92acabff0d8caff42e585220b9215fc701057e1c0ab98d71d0e5d5cbe84680db1fd90b9618082e4ae5b1c3c1508334a5f349cc45692f8ae5714f42a08d8ea22314f488857298c1a19e438c5727826214bc0aa854f08f64f5c374851508464d0ab92c69522d55bd6942928101ee5bd2b91c3011a415c86b6292a928c55c761a5971cae3f068c043821890cf219c308571d916222e4aaed6b92ab95c6e0c5818d04215c660d286aeae2f1d541c745b78a5a16da15bc101056d5c560d180b1049d5c4e0668176ae23189438f570f86023382b86c6b30a9e04cc9eb570b86ba0d8c69157098116054ab83d6fd1da55c161cd839f2d5251dab7ec52f2df9535e10894d7042d5c0e29f8dbaae0304c476156ff8cd61bb2b7ec62b0d261c7ab01c37d2c050ad633c82b4adf71a5438f56f980160332b22c37b2c895bde33594f70dd9532e1bc81c92dee1ecc45b93d1297e1acc31994caadef0dbc2a28e2f02d202d408a96f1ade23e2ab7ac67924f55bce13896f186524ed2b2bc7472cad5bbe1808d22ad730d2cb5c56ed853a4ed2b75c47f08fa0a8a304c2670c115ba611987e8adcf02d47c554d78086535ab72c1c9229a53440b68f8a85d30da435e82e9230503f607c80fd0ee95b8e3a785fea09f1b5482756e183a609bab6fc29f0d124d32b6ed2731c5d5b6ea018e2eadb349cc45690f106524be2b6bc223254e22c43d692f8856b064c15a56d58db604e42578e1709ad5b4e3598700ab9b11c4ae656d1ac62142c9a556cf8cf21bf2b66c6990d120772b65c04302a5455694291552d930ac494056c78d321c0ab62c3430a4204040af48218a46040441056c38f465b063fa96bf86ba0e22953c34b0a461e8c93c92a6a5f30dbc97c555186ce5542953cf2f254e1c5ab5ec7a302bd5aee028944885671e943ed82b2ad731e8c93c9285055e4a02b5bd6b719460c1c67956b786060c1465952b586e60e3a15bd2b5056d5ad634c85a2a523148c1a592911e5d5ace128824d0092506ab57cff72d5e5ac60fe81fb1fa55abe0fc8ff6aacf0e841cd84a4930f012402382c88c9b1d042ff41dd8c9a559a049c98701260774b5787511aad5abe0ee83550e495ab69c0807500d2104ab55c2cd009a0b2a0b9c173251e56dab54c021002602ca96fc36925be1e82b53c54506de05a2b52c3550d4614b439356a3a8064deaaf2c1512d3938be1b78e2e930f261c1b981dd06aa5792b50c3b502224b9ab4fc52b088e142c256569da9b2010c164569b87ba51cab4cc3cd082d5a5e31980b504e55a562cc85910de15a1e23d9631875a4b9a0d9c1b3059d57feaf5872eab33063c0c68270a5c352fc1b7854525c1391e13a8e4704e1542e065950aa9b30b24ad081b4a93301a49c0543b839a09ca888c6bd0e6140f6aff872e9ef70a5c34d868b2a551b2638886c8944711ec29583ad09490c36456903d0e120d9c93988ad1c5e509405a87e9043609d20a0d64104e504ee0a0813b004d0b5eb49807704dd07764c381dd061a05fc0498bf3050e2dc416b8cf305c30a5cb1542d783ba024c5f98d592a96) (ReplayFast.packedGroup 6 0x223c283850d30de17947788ee109aa12e416f808b19f961bec38839d0e221c3c0c5946d0b463b5c2e18eef30de3bc416f86690d8e12e4770586f8e1e1c34c3786f4b0e30e74388870f0e1a062c2e485cd28da168c7788ed70b861bd4777986f89623b8424784e8b0db3b7c0338f308bb71784328438790c61ffc10681e30bf23bfc77285db1e760e1ca188f68870f08340f188630bf23b943ff85db1e7617740338f8730da070c3e5880f26ee12c41c385df28da61bc78e43879dca177403381c30f96203c9bb8331064e09c47c083871cbe033c0b68e9b096e3da2c37c7ff0e1e0c9c386832d0dd61bd417a8f890dee3e0c3c5814d1d0561b67c3820d1dca1c44386825704ba3e04c34c5df0ca151b6388870f03160e6c2e285a2a65316bc9c245db841a1c4428883330a0e13fc0c5839d26523c742ed8f87114616942e18f691f064e1624783a48bb708349948f1d07260e747728eff03c61c4438783270e1a0cb40c586b30bb60b7417b93850b4616942df85c31efa3e0c334946d1f0261a4c35c2570ca161a677282dd0bb601bc0f181c10f922104a4286c6a8db09742fd946ca70b3b9416e8331064e17841388f8104ba022c6225329873a3b9477f87110662144438783330a0e0c9c27f832d0316171420588a30b463e1c17b85e105ba09c47c0825d1889392e9948ed51c963bd2994c39d0e221c3c0c593850b4617242f093c126523c8ac33cf8d1d723c829c2c5bf0b86619c2e893851ddd619e44990ed1f1d61962e785d11db5618e79f84311e6161867b684311ead396e77093c31cb50f9679d8f1d07ca37eac2fc5ab0b523c923adc3510eb5377e0f880671bbd617602f81f104b6377ac2dc06d0086083404658598ebe4ad2a97c5ab2a5d377e2e88ddeacdf15141b6933d0c7e1eccb375857869e4a9ac2ac0bf08d25e42a59c3550a5252cac29c7a324f21fc4bbdc8a5250107ee11e81fb2ef55246018820b0b9e5242c26c1e71cb9222e342888b106d612ec25984d1fc91ee63dc9480b08b611490c91ed07e6488ac28c2ad309f124c5a6584da3da0fec911584bb0963fc41f29200b0970f841f78fdcb08b611490083df247961161dc83e730896126484890b0602241ac23c1e3010120c641884c4a6ef17749bb4877806e21dca305845a3ea0f8490c5843847a0662c20c4dd22dd57aeaf594a6af4314dcbd094a69f973f2c1f08fcca65b03dc2554fbb8a72158499693d09f733ee41f08fbab07f142c27e84a4b07b151ca0f583b8a0615d2c1cc0151c855f8e29b97e2b06f14ac252583587b21b6c40052538a460d2c929560b869e582ac19c52727ca15d23adc75b0e4560c6292927a85a30d4c0d082d0b05f3cf4a018168b05b14dc19f8561109a213c4569279294e1c543599676a8ff0a5ca3f57078c4a60aa30cc73f2df63dfc30c9706ac5b0d44b1657638eaa5d8ac15c7512df560a630c947cb04f0d0c0af4ea586da3e4a101c2031d49524e0179492afaf0cf4beb577386ae5dcab95c5372e554e4637b9390abfb041cafe55598456556292cc36d24b10cbe19780550c1a0c741284f39ab323ce2a08c115282154460439510b04b0da462148ef867a23bac11c1fd03ca4672b96c1572e594fbe1af93eea91314dca44855eb0430d8c1af835d18a5607ebd297af1fb33f641fa8feeb03b0b2cc0dd3ed059160661a48714b02f04e4a2355c9821e1a74ae4963eb02b14dc29c8a8eafaf0d1cbeb5813b02635e426e8d70b02713842718da6b023603c50684dd140d603e27084e3146123be47781609c8b0414722580d8a6e14e42998b0a86cb02f41b2580b8f463cbc053835304a2602619493bcb00f4ef4797832924dd57c605e95f0b00b036c06b80dd1f41600e42785609f3b03940718f9c802b005400580b2b00317a42d157ff9906137464557fd9a9613746a957fb9612137458057f98a721e843d192732fef213cbfac16b01ba1582bf3d7e71f5e037c7fe57f39f7a1342bf5c22d0c155e7ebcf97eb01ca3ebabf8cfcb07c63f32bf7d1b507ca4702bf6d7ed16f613745be57ed89c613845c957ebaf3e421abf4d7a52f933f64be48feeafcf035c06d8fa2afcb142c27e84a8af435e8445b57e39f221582a44d48910995f8613f8bf8afbf14dca5357dd85122f0abedcd3709c63532be6c18b2f99104e209839b075e168abecc36328c95f5e1a58bf6a1ef11fc87b57b585365ed2beac3fd23dd55560aa9554ad4b189cb5246b18d6208141048efeafa71e0c71757d180965112be7c33d02c15e96bd291f707ca486abe6c18f04995f2ebd28fd92f930f8c7f057a587e20ff48f1578daf1a0a2cbd24e4589063912be3c1392d09409611e823b20495f162e082ceaf875f0c10282071fdd5f0e7e88209239d4e2635e8d5085d74e2417552c1a5821c52be0caff09ba2c1a7cfcf9f01c63f3abdfc8ff0512242a7e4cdbf09ba36ca7e1c35529f61c9a7c9c5371f2507be0f78fc903e2081c7e14fc983de3f240f68fd2af63062cbd857bd8a721e0c0b357bb85120a1449950f7853243dabdcc5bf0bed391614c8e44a9bf14e4a6f8166af6f1a9416557b58d224d32bd9d41d094e0b1c2524ed9af660a2c76c57b3966e0a145b4557d86a655f2ad8c0472b615ec60c6820eaf5f483c91983f11fcd5e2656f978915155eb6037804301193f1e29c94df02d1))))) (q (q (q (ReplayFast.packedGroup 6 0x1e342e485e11dda3dbca3685c90be20164015941d04622194431887101a250b41dc93c308623db2776d8691dda219e2fd88671de117b60df839d07ba1c4428883330a0e13fc0c585a50bda169c3c688a330d24e147898f210cb23cb29c2c02b064e0cb4b5d909730fa1a7417b8efb1ee6490e16e8b629e0706fc6f48dfb30fe37c475fc02b283a0cc418f8431086609420dfc1bf07fa0f741fc8df71ccf00acbd64e4f83e251a26f3c0fd0b0906fe01598791bf60f74bd6408184ba2cca015d86f01020f749ec8081005606fc6f68f3b10f7101479b43c78cae3d420d5c14b1cf902060d5802b01020f1c79d85ab0062078c43d85f883570f1c040986f03c6062c3c681a50356379c06f80db1c624e7472f4e3980ae1f9a713ce392842399a6f3c0311bce17e21e3c3c7010200acc37818b1e1e1e340d281ab01be036c711939d1c9d0f1e1e38081005661bc0c585c50f1a3cc406f84331c4d28669b9865e8f1b1c44387839d30010f1e0728081805661bc0df87110e1e062c6fd8ded073a17a4a3685a30b4a170c0f18e070bf221949668de9270a37da030c6571c2100aec3781bf03c61c4438785070a1a0ee40158dfb0b9e02046fb85f910c64d743e18dd9078e37a41cd85c528da4dcc0e681d10bce380c2688061248637421e3c1bf005661bc6fd85cf03c637dc2bd8dd5009a0f1c6f880810bf2218c9ae87c31bb201dc0c58e110cb237fc6fb8dfb0b9e078c2fc886326ba1f0c6ec857b1baa03b46f883b9074610542d5831f064e1c2c38686571c06018443b8dd11b9a026c0138a171432284cb46875d13b6283c3c3c51b30590f1ec3781bf005637ec2d5808103c651444328863259a4d743c38e03078e178c388870d08a219441358dd0878f0f1c9e34787837e00ac6fd85ab03c6514443292cd01024f7c1e3c001291502060df802b1bf600b61f68df6805700b4c3a802d00b602041e388110f1a611c0159870878f00b4c37808128da179c7c387110e1e0e6c2e293731f0207440e685c91c0a018442484b11cbe490c74d408180b600b4c378f1d0062611c3c2935d0f0e4b340408f6928664d5c7c18f870dee3e22040c05b0f0a4d740408f870bb221241e38e9b00ee3afc7c08061089e397c7ad8f890cb23df42d8887702da4e047184ebf8e221c342f1865104d6397c2288f5b1c77195c7c440818e221c3c38685e7310a1bb425881c91c0a17543288f80805b078c1f885f930de3afca3685e703c60fc4431935d10d64eec072802d26ae037c7b284331c7500b602d8081005a3c0c0a58e809e073a644248f729d7f0fc42e781e31d7e3bd49e080311bcd3afe75f83f100b6524275fcf031e4a0fc42e7805b03c63afcc358e049d7f2044407878d10d6020406f8893005a388c7908e7b058e3afac35c4b130de621c74a988930d63c9ac44c70f0e1a179c17986f4b10f12dc78c4f0387e2173cc3781e30e1e1c34c4390ed10c64d7470284b101be388c06d8e4f00e64e0404d816d019a3a540e481cd10923c0ac43c1e311296216387870d0bce1baaae2c70f0e1a5712c41c3e30f1562066f8987f87fe37da9e1d3c327b63d84798889d1cad61f62d385a91f1e10c47b1587b80ea0332c3cc3fb1ed161de3888331064e1c342f0889d04de1942c3ac3ef1ed161ce06f98719c6210cc0728f5ab0df06fc10b53778e1e1c3437586ed09620b549bb53b38ae63d5a9bbd3b326ed61ae9ab8f18b0d33b7c76b84311dd11f9e1fe87e6b0cb0fc41fe8f0e9e071bd47934ef18b4e17c268ccf6907e237da625c2dd05c63a4a1c3c6bd1e123bc416d8ea6837f078c10681bf07ba0e1c0a78d192276312a73fd86b1e320fd47ab4c4b865a0c9c17a83310e1e141c386850d30ca134c45786f50bbe09c47508e7f1db63a5c7a18f3705b609741ff8c4b1e6211cc2708c4c9cff0fb41f48ee130c23c0c73f4ea19df60fb477b4e7f80ce211c9ed8ea09a33053c1c381bf041a078c73f85070a1a136cc32832d064e0bd41ee88af30d23cdc84b8ef71db63a5c7a582db097251a468c8e7d09461bfa73fc14f037e0f74283850d1cfd61ae1fc83ff1e2561a61f683e91dc23bec7b9986100ce4df4781c5a7279122be45783e307da3c62457cf3707f23c3a2edc4311f1d0e1e0a7820d1dca3bfc74d81e3070e3cec2ee81511ed222bc7414387841a3b940df83dd03c6053c1c3825d04b63e0444e8e5e870f3b9477f8e9b07ba0e1c44e8f810bae05447b48e8328d212c425c82fd1f0d0e1e7728eff1d360b6c196832705ea0f74198826f0bb63e041c381511d063c0c2eb946909620bf2781cf690a0e14347c48573189a13542708c4a8bb71c4438685da870f3d6c72f8f8108a6311a0dfc20d1e06078c1c380d11dfe3b940df93cb829e3a6a0dfc7110e1a018ca1482db27b617240df986b1f013c0e1c380d1041a078c38883270e1a0cb42fc8865259a053c17a986f0ba24f0c781870f0a0e1c342868e931c823a6403493cb1d4e61a474b84d300ce1bd49ed85df1d4161a638885110666141c27f818b073a1794451946d0b7e170c74a8e9f26523a8a9e5ce990a0e143435982dd286213540e08e9704ba45ec7504f0380c650a49e581c327b63c0c784825730d161be106814f070e4d74748986f30ca3b6c3e18ee0b0df053c1068e911daa0cb419382f503c60e1c2fc88692612) (ReplayFast.packedGroup 6 0x3b479c444984ba11221d2c6c5005a1ac475c8865259a06fc01485a707491b1601686b11d722194966802b0d8a37dc3fe848f1baa4efc70346c5805a38f2105c78d1ce906ae001802d1e1e082c75c886510d64b349dd86c51bda00b471c8e970f0a3d143c581aa8f0b00ac9df8e7d0ffa3cda362c0031e1e00b40158f370d8a1ff49df8e7c8d8b3c3c7a2878b0b7f054473e420b8006081c77b4029800600a479f86591ea100a601580291efa282c71880df006e37ea014c39d0e221c3c0c580290bc2168c2df86571f2906c69ec98768053062c01481b10f1a16fc9ec840d041506c601581f10412378401bc40d2f5900a636281b1005600a47c68a0b2f7238dc06f8e02805300b40158eb910ca4b340148785006200dc6ff8e6f1c691e16014802d00561e140da85c31f1e4d847b64785808601246ff80df1c6900a6016802b297a00a4a4546c5805a00ac198832703163c8479185bf0f1a3b5c138825d10122cdc02c840d1bd106c6016818b0362619c2df878d1c9506c643292cd005a00ac0d88f8d141638dc01b8f6f0ffa4d846e541b18b960e740158711066214443878333063e141c27f818b0362179445194ab0b8609447c78e6f1bfe39c47b641b190c60344362839d00560cc4387831f0a0e0c9c286818b1c2e17a4400807b0f1a52ac0d892e304a23ce409f84d48d8b00ac198831f064e09c4362865904a23ba4737825d089237fa362c02d00563bcc12e8449166e103470845d99cbe07c47244003800606fa090c037074d000e016802b0e1e1c2c2ec80030d8a173c42a85c3277e369ca5686af054a04842d593550af6218c4348e7726ba4c743c28e8b0dee3a323c2c5cf07720e54388870f0a0e1c3428686b3096a222426889211746247c9af8e7526e63a1c31a93f70615048642a85c30e1e176401593bf0d8a173c00183b9005a1c44283850d031639ec77a812109a63a5403284b70f863974490880d1dae168c9d685e728560b7c793412190aa170c2ec802b277e062c01680031cf6053c1dc84151bd2016c805878526ba04849ab8f2690ab1b142e780030bb20ee4016802b0e1e13fc385870d0a1a062c252985f10aa3c942fa886310d24d7498e87c31d2a2dec2498e7b029a10546f4884926ae38141528f2709623bd4090830b0b0e4d425bdcf250a1a13fc252802d00560c7c1968b7b082a053473d8da91de9215636280030bb222542e7802d10aa123c2488e071d1205349aa8ea310c64d743e148558d8a617c2ec850d09fe12942e78003077200b40158b7b082a2e4c0a688550af63a2242ace6710a92e4e2e783b90a0e14342698b93096e3a8c8768e6790ca4b341d246c5800617641dc802d0056141c27f850d1e3a1b142528f83091e2dec20a8e67029a134c74d84b71725399e77f8f83063e0cb47418da9859a0abc5a646c59e3a000c2ec83b9005a00ac9df94ad1d0612445bd86c50829369e2e18e6680071ac42ec802d0056000c9df86c51b52369c1038e769b5300ac01685d900064efc8b986c49b4f00ac01685d900064efc36285cf0b564562362cf1d1d0612440a78e9b096e509c2bb86c48b6b12d495b88388007176401680031e3a3e0c9e585b5096e1b1412dc1511d05000e00182071e09000e001825b0bb200b42e781f11dae123ca13425b8006053c74881f51d25000e2ec850d09fe129400186ff040e141c1dc850d09a23c2412d8ef48007173c2ec802d00563ef400187c31b51000e01585e72c920b5428683b90a0e17647de84d30d661194016870b0e1a202c40692cd275a4c247dd806522e6123c9b080031b4d45ce1038ef49f7700ac7de8da9840e3a4a6d3c4b71b5213946d381270a363eea2ecc02d0bb23da478c8efb040e16a42e790ed10ca4b34c4191731d0205446fb536788aa205a8b9c031074d04869ae80d10e221c3c3868915170a168c2f385df1dae3c8c9a4863f024117662ec8f731ee2170c73386f71ef121265c18b7b0d062d222ecc5d90d660ee41ca802d0056141c2868f191ed2134477d85ab0bde218c9ae88491d3257741038f690bde2194359870d121e2e145be8b810d6a1c0442d86590cae3db42fd8f6e9e073bfc35983b90a0e0c9c196850d1d36136c17c84bd05be2d7a444c0671111082e780820b1bfd07ce0f994089ccf00ac387870b277e52b43534dcb9f2e4efc7434d199e5a3de4a008f9890f7097459b425b891e12d46d241bf8056144427f8441141610fa016c02d04b606fc423cdfb1e760fbc68c402d84b606fc01683f110f500b60168dec8f9361946f683e31bd10c269b38df107e23cc212dc1bf0056096cb5d8309115e3cea184c02b04b65aec0df8309115e3c72184c3e31dd9096e0df825b1e76399c03581bf1d2e01b476d80691ca600ac2838327065a372c0bb81f505b60bd453f80bf16b9096e73382a5064e01a4035806d00560cc4196825b07da372c17a8ee103ea3a6442382db0f924c741378309050a2cca6e5c1bf1d41096e733806900d601b40158327066209bc72f8ee504b63a6c7728327065a372c77f4eed87c23da2733c02b00860f7404645ed8bda399c79b83df1ead399e1f983e11e6117b67878f1307ce3c620dfc3dd037e399c78141bf837e17b4c398f1c8bdb06fc1ee8403080a17b41048eec91231b1c2fd917311213bb6015818b1e3250742e2946d0462)) (q (ReplayFast.packedGroup 6 0x3de241cc39b07424b9c8398854900b0e741d088048fcf1f9c291883908920e6c42787a324f23cbc71280a70c1a11c422148398ac214c429c85330a6a0e741d0883890ab14acab3484b873a0e6c045841490732394bd48a1e8be720e42b9856f0be520e61cd91f51e263c443b9475b88de1d6a3f3c7e7089111462288a348fcf1194ac147e186c60e223adc5270eb51e1604989aa8ee715ac2b8928e8bb3153cbd444498bb2283c2248469140511262ec8a0f0a460e7422485630ac21dcc29885390a66281c46f8a0d0266507a224c5d90736213c3d1927908923cf479792811c4a03dc33c84ab140e12548f78f190f0a284a24ac7a324f23cf424a92808bb30e6c1d085270eb615cc2ec8a07094a41cc973478b81ee57b22ecc5270eb617cc3628f751ef217623c2d7211332283c1cd92011e2a46cc3c284f90fc21e2c2998a0d026654323f0c75f02fd1e2e0bc89db050a53bc4ba894125261fb448a830513811e1630680a7073e548a3b9c4890a361124c08884f0ac214c429c950d0266237a3adc39f073653fc220860d0e37029cade46c5891e1244af645f387363ca479685d98ad24a3a228c39f07360e8429584a52cd6110433c860d014e4a42224d2790f460e6c9408f3d0cf203dc24984ab140d0f1e50b8a072e4226621d5c4712b050e9624a83aa83f716cc0fd42ff80ae00bca98420b88f65624a0f41bf8d4651fa0d5c6f70b761c6c9cd4127a4360aac01c81f9245a053c88f81270ee61efc0ce85b30cb24892093c0eb0072516c74e810323ca48a4244804524fd04862d9802c81db07f407640ef83f2472a076c1f9239d018601e83a880a714a43ad402d847a07e40cd402b8bca214a014c051000638fca8b400383161c3c388802b005a000c1cd941d0b8a5aeca3682a50052014c7ab8ef900c2122484b8f5b01de0e6c38885110666141c27f8edf01da13644518df10fc23d92076cedf040e3cc4c36943110123d942ef8f6080c3014c0148f57000651b401680611ec217842f185df1e6261b441c8f6480c3014c0158003283a18cc82a40539d7e000a01bc7c31d2500a6030800328da00a42f380e901da00ac00196bb0e1a048401480370dde143427f8f6a806f000ca3680290bce1b642f28053006d0486001946d00521b5c076802b005a0eb45c0402981da000ca36802b2d7600b4283850d264200a40908b9f17020f342684121805203b401580032d760184990946d005a141c28680e90bd213441d68d7680630d2c94b8e24805300a425881ab024100a603080291eda00c40938f6f0ca63de2093c4b10356048479b844f024d06ae01b800308164f82090c037024212dc25a814f1d4d049e01580ed00065aec9908b8c82433d2c25c814f1d2d03b60158003283a17141cd87110e1e425c07680efa6e6577a076c003212e00aca0e95df000600a4015941d01da18a47b640ed800651b42ef80030b8a00dc26c8061005200aca0e802d01d218a479f8f011dd250c407740e983e2081c76a4061806e000c0158f6901da3cec232946d0b8a50741cd802d0e221c3c77f80611dca4dcc82a406183da50c482c8f870bbe3e0201bc0e5005200ac6ff8a0b01c63732014c465000651b430680e5005200dc6f6802b000650743068331063e0944016839b0b8a51b407280291bf6169c074809b0b920ee40908de100c207c46ef85df04ae382c42594791bb10486001860d08ca17141cd87110e1e2862074cdfb08ca1c443878dd130ba28646f040298056000ca0e860d06620c7c128946d005a03b401485e301d204847298f3b1db6169cc2e4121805200ac001941d0c1a0cc418f825101d251b42ef85e30b9200b409084511c9239a472f85d900ce169c2f9886301a24d749fa8e5a8243000ca3680290bbe178c015941d0c1a0cc418f825101d2053c193833104de0cb417f812101ba392472082e31cd10486623828316b900a6306802881d300ac00196bb00a20e6c196850d031603a2076c02b0006102cbd640e980d2026c9c0931b0f9a56c407a40619bda380c6f085fb089e0974442934880a7141c193870d065a14340a782f5009b134c37740378bc2197a018c2071df500a6232865e8007000c0df804d00523cec01b8dfa805301340018f3b009a014c7c08f1d006206fc01485b1073a00b40158331064e062c43b8e310092018470b85e9100201ec3c682751e724b8c16a85c3270203a4258813f1f06059474d8f6900ae049ca1b943280c33bfc7c08ee50bae097444d4053809a38ec0df404d837e01340298f230cae3cb2029c04d037e014c00180ed006e01847014053809a06fc029800301db0f1c7a1405380fa01340df802d00561ac407685d10b9a048496685f910d64eec0298ee11ee638e47de8e98824301f4358802d2a7903b603e86b10052169c01692b300fa1ac41ce80290b4e00b4388870f031617cc43593bb00a63dbc2f085a30b86195c68c4053805a00a42d38121006250cc3fe80ed1c72528406d87e70356014c7138ea2835700ac0c585c3277e082a076c02b1dea3bec78287fd277e39da01bc02b006d01360df802b035600dc0df81ab073a172c01486330b4e00b40158331064e062c1d28de9041217cc431886910d60344a1a93092776112476b8e170bd2200403d878d05aa4b8c2e184b11e4a3c64a2b8e7b01be4f340268e231d2a) (q (ReplayFast.packedGroup 6 0x1e4e32582748f0b1d644224743836a0b3a35dc34d293d17cebf883f107fa46ba2d9c4bd2261168694a815e8b3b11a4515459586c63e4a2b6c34d0acf0ddc1c74459909e49e4a3143ab805a0eac4ed444981fa29b221bc39f073653520b9c5290a921d0c2ba4025886e00b422c802502e615b43858449142d05ce0aa8942804b00b422c80250ae639ac01285731cda15b2012c56f0b42009400d80130042033495780cb02e61c2c2284459805a11642248a1728ea1d5c2ba854b11be2504501801b0042032cb5480bf015a400222cc52908a303f450b4437873a0e6c23a8410877f1abc38141c383fa07948d0419b8a8e134a093c37326c900b60168127038600b422c83ed024e11442f983dd073a006c009839b011a078c73c8f1d0ace0efc32c8657240648142ea814f086e054488b90cb01d651a48c9820d22ba08f42d982ab0072066c3c287bd09c61e4a22cc5f307ba006c009808d0736049c1ce91af03c60e6c093839d23ca116422885f30cb2195c8f391e90b4e172c2f888650b2a0544987918f218e083496e91568b2b0e6c093839d23ca17442f9814f086e444ca348151218d116609381c30059049e01683e107e61674228802d07f20f842f983dd073a006c009814f086e023422c815103c6447c867812722c608348cb94690bae195c9134459877e00b2228c02d073a0e6c22891ed07f248b2228c39b07c20fb49054437805a138425885950d76296c36280fd14c10efe1cd83bf07c20fb48da43bf873a0e6c8e083f9235d070e1ce839b038647941ff91e083870fb41f391f0805b0e6c01681c3077d0ef629483918a8e15d20e1c437005a21542f9839b03860ef48fb908f248e16c422886572492175422c825f0721114692783bd838610dc016839b07c641e48fc83bd073600b41f188550be6070c83c843723f211448ad91b30f764b740a890c888a3173c0f1820d232221843e383bd90fe50bc22891fa8387006c2f98437005a21540f1839b004203341de85cf07c647e42d3845123f6070c106915b047a219a0e1c5a70b9e095c0f1919100ce4f240e144518cae48021dec0210036033401683bd0baa1774924826b23410ef621b80210036033406583bd0cae493a1dec39b23ee491c2d8825706fe004c1ee85f3005a21540f1924907220ef4228985b23424ab40e187c510e24e74a30902a88a3491c2d89179100a11447284391a48e17ec0f183910c82468443e820d10e22014a1643918baa0e4221bc659249e0e6c01683e3240100b61ce839b23c617cc42a8877232a486c1fa920f041a45842dc803d237e221c92d802d086e4072443c39d0be60e6c8f1885510ee4654106916124361eec43983f5241e16e491186570cb2487c90e823d285910de21b921c90ef0e741cd91e310aa17cc90d85d10b5646fc0f1814f223a4f248b448558be60f7400d8013011920168bc823d248d1f9e0fc91c88ee7390c12743bf8ee60efc8f7477387d20f7c8fb45f387360e742f9875baf4a0fbc20283fb23c917ce3ad839d073617cc3b2c3e107da3f6a362c6950d891d6e1ce839b2f911b161cd83a12ed91aeec078a4909be28d22f9cfd50bdb0fe47f1456d873e0e842f940fd8fce165407e4567873e0e842b3856d0a2916562ca839d073617b435d8e4d08ca15cc43b83e11e9917b62ca839d073617b4232857310aa0f847a846bb873a0e7c1cd83a10ee661142f9c56f0ad214522cac39d073e0e6c1d085f308ca61142b8856b0bda393428a439180ce097444393da81fb0e6c1ce80fd072216543f3859d07e60ffc8f2459d873a0e6c8f083f9242116563f3839b07ce0f841f691f088a355fca1643918fce0e44235841f81fa1d6c2284391872203f43f3839d241e0efe1f19232874b0ff46fe439181fa0e6c8f7839d0736478c3f383e9073647da168c2d11faa0f9c7eb42d187e60f847ef40fd883e03f441c8a3481fb107c23287e7073e0e6c2ca884f0f4649e479e8f2f2502389407b8033014e19e42d7860d088e5a7c27c954b015225342ce891d05a2267c15780fd01be0e741cd8fcb1fa103f615788bf073a0e441cd814f2a1a603c51891b3237e0efc1d280fd100d1676232841f0b2a213c3d18f2f014e49e4712860d1e7a03dc1cd92810cf25a7c3f381e300fe004c00d87e707ba02343d1954b129a49e4712860d25023cf42c6839d0736602c4cf81b705623ee47df45958fce148c2b1856109c214c429b8839147a28c44028a44892b061c0c48314883f107c23287e70eb6138c2b1884f2e42266c93c8e250c1a1e8caa5980b128d107e23287e70eb6138c2b1884f0f463cf493c9281091a19ec33f80fb1e5e00cc71288511026213445684952e42148c38383910a6a205c20e841f0b2a167445e94ef0c2221bc3b280df077a101a2ced2791c4a183494086790f463cbc0538f3d01ee16341c880130b3a05fc87586c51c5a0b3c0da82e11112184445d893f12ce24ec43794a70d762162444c23f1e5d1b16a77895c8b3b1e8c1a6985730b2552c4ae459b869a61622cac7e70eb6138c29a97210b2a25ac2328563109e49e4712860d29de602c49a45958fce1d6c27184950b42166c2ca858d0b3a561c1cd80c120f11256b908465092a1b1442785630f091f9e3f38839089228d43add7210f0911263ad8448910b02fc71748779ea615cc7ba4855a766) (ReplayFast.packedGroup 6 0xbda040c003043237ec77f880112323b947c382dd000608647628eff03f20cc419381bb0cae3e04138808092333b940018ec5005e3bfc0ff870f064e1c34196929b0bca3a6c17a82db0dda1bdc1eb8f828b6b004c0c680031d8a3bfc388870f063e1c2c19693ed0b820b2474185a30d5e0aac2f384891f0e16d47b449019c6210f47be48cf80063b0411e9861115d22f600185ad0b523b3243dd881080610147ab430986123d6c6fd83eb1e7521de29188ee909707f40f28ee490873b7c1ff8ee0907310047b44203800620e41018ec8907308f411d8e348f8b000c198831f049610f447242f38b6200f411e9520840708fc70d41f384e221ea02bc0031da23c2c1798e1103fe20e47c485ad03e6080c7a895c525363de4754840500ae210c77982193069080e00182031da107ce0018ed11f120bcc70881f327b2080c7a841f39f36212c37d8f891e16000c76882f31c2207fc779821503e61b143e283fd261e3cb496e93ed1d19212e7c4883905e638440018ed104063d4442582191001212e78580031da238440ff8ef3042a490a41cc2f31c223e2441c818d10963d443c680031da23c2c01781ff05aa0f5c7cc85c11e5a0ff42dd8f9507b204e4754805703f5212e7c480031da20bcc1018e1090730b5478580031da20bcc70881ff064e0cb477982f705ea4a6c7a8936b0f964eeca498f7885e7212c77993d9002606347bc80031da23c2c0fc831f064e0e3c38883310e1e141c386850d1ea220e443b88bd09a2179c44f82f30b461c0c2dd85c11f123e541268f2d047a50145ed830117d522f67bc8f51107221dcc448f9b096a1c046bb48779ea23de478580031da20c7c283832d0a1a3aa426984b702a23a3416482ab1979212e7bc80031da23c2c0a78ea910963d4441c984c90973aa40318f0b05b60c9c19681bb05ea212cae285e503763de40018ed11e1607e43888f8904221c0c730890910a63cb2425cea903763de40018ed11e1607e4283850d1f36135425c8211282120e61f68f888fdb161c37546c5864e0cb435982f726b510de2349266883f0d8419e851d2ff205821d5c47b09490e760098251049a026c976439b80260de411182970fda57bc0ac832f130e009cbd396e0852b0ca418d82c881fb0144a0e90eb28910256009865501a500b692c9271267900960b0801b81c61582009c0250026006c0bf4013802600b41d5828b012a03f44258a1281fb1b144258838812b03f449586c5125d004e1d5817b083e0e74009981110960a2c49084dd1239004e0bd8013073a0e6c20f851d07564a7442787a3109a22b443b815501fa0a54b628095134a294ca77828505161c2c4a889811242590cb29429590ee0eac21b891929de0a14145894d12fe5ccc48e409582f6004c1ce839b083e14741d583631f261ad494e884d115a460c43b88570f0221c442787a3067a058493294890e1211e4b6280fb2a0e180404a83ab067a53bc142828b06161f8c3e782950fd10e6e20f851d14ae291426e841f07364b148b7439b883e0eac19e839b02c1004e0bd8012878f14f438484790a32156c42688ad105a1cac9b384be8757006c1d5439f8ea21c921cdc0a7073e0e6c1e39477119d004e009841e9147538412f948890e30cf43f0486185220baa228c37128f511261bb88bc80430dcc956401b803611240be841f078e05e443088cf114656043d988b724b221c200dc451086e006c0108901271924ee3a292ca926b146cc0c49279fee07e40fe81e52315247e3af8700923329145189183138d21de29b853314ad114648c844906ea05f420f845108ca21da224c75908912466228846502fa107c0bc8919071e0d4443b491988a211940be841f0eb221de43085390a3a03f4a748876922b4be4961490d86ee1cda228d583005a58b422849058a6e53ba22fc36d0c7e030422f490182f2032a3bcc7790e2d239619888e4886f10dc012841e918b08f4807459d86d2519221bc59d086e195c224459d878e167431988cf0a3a03f4a3288c506de05e4430459d88ca10dc07e859c91f314d42ae48e5800609323e4c35529610f963e483e491bf0d1c11f8160919f03f453b48c593f25f6453b48bf80060cc418f824c917b0d44ad748bb869a0e3a261c11b0985228e07e899091370fc47eb43c79136004e1e3874700260e142aa801b004238b406696172a6e00b407e8449142d226e00983850edd20e601688388f270e043c94889a6820e2243bd4f112c111263ef9704878f11243a08013070a15540bf8f7f078e04cc098978290e303f45154867869a57622c6c38304ed03be0fe80ee8027006c01080130b1a032c4338871118a21dc14188ce90e3008400d80cb10ee21c44bc8283123121c600d8021019621dc4388905267a1eb43d194f11202221e1a795d890ef0ddc3c9831b2bb121c6aec834f050e0a0c49a48678b1a008400d80cb0026243414189730c962434a518287127d16360bc83aa878f006c010855107061934b8940139096004c01689da8027163400995d9069e0d340dc95b32bb20d341a8802d078e20e641c8a1690c303f447c4855800651321d0c37b2a7d0e761ce83a10bb120ae1ab86270e4120161ab9368886f14bc21b441f805a283c4258927083e0a2c4f747c7ad8a126e415849a8be717ccbf78fd28f7714b43ac86272989107e20f962d14c1)))) (q (q (ReplayFast.packedGroup 6 0x65c02c805b00ae07140f985ad006e3bd478782010b9e4e8c432886310d64c3c9ae93bb25ba1f0ca498e7b1d2a05346f4403782ea3bdc0fe85cf0b5a22549d1857b1bca218c73b814d26ba00da0bac5ad0e1e141c386850d040205d40d881fb112a3d1410f803d0b5a1c3c38592cd261e0184728819d09120a9435785bb047a3cfa0fdc5ad1bda4e8c43292cd28e506c610081b103f5087e43294711e961bdc44f41fb87aa16fa0d8c20107aa05d42d6870f09fe1c2c286940527460a9443292cd00c212240a88e8907ca1abc2dd81b083e7000c288850709fe14347598eb50b9e000c7578207112a15ec6ee81511ce507169ec805883633a1474585cd05e5065e02c805b038a015c02d80590362065c33c80030b5207cc760820104b64f6479b85cf2a363cdc1f480031d82233c0cc41f38362065c33c80030b520fb41ff93d91d6e0c24798820108623cfc32b8f430b963bc4432930f308506c69ec8ea0832f06340cb8efb1d423c141fc878d0b823bd20cbc18d032e0fb41ff83f9036207cc0fd821f0f1a618c457421f8b8216ec79041fb9ec6176c79241b187f20fb40c681fb0f1a087c2e081b11f2d087e0d88f2283f7004c388870f115e3d147a185c126e507ce0cb83ed0006172c9ec88af1e8a3adc9f682011cfa3bc498992dc832f3dc40cb81c5a7b222ba0cbc01300063b0410085ad031a1c4438785c127da168c74085c92a364b7202cc05b00ae000c198831f065a03a40cb821500b221ec0f981fb038a09046ee8df71c0e0fe46f493ed0cb210cc1648dd51bfe3734129821e8483000c1988511063e141c27f832d0a1a10141fe8ec11ee23c649f6865908660b247408f6d04a638ac10fc2ab04822c6a0fdcefb080a37920f9cde1080a3b820e2c003065a0c7c33c82cb042a03a419381c51bba37dc15683ed03f637b494d82f51bb20b6c5a241c580060cb418f8679059603a420283f11d823cdc017825b290207cc3db929b01a245a474c405980b6000c0cb821501d20c7c27f870b0e1a0cb4286890f12262e0c5c28b81070e0b2c45e86ff16921acc1a2848f109219f434184a50f8a2c840e282ad00b23b04755853d0a6e376c98584e6838b000c7578de5047a039478084311df101660018705055a0a9c6ee8eab0ba201646ed8809038a2194395836910b622e410f87ee891f22f407480031e0a381c7668eef005e376c9c994a0870f016c0748003032e08545c0870d170a1c2c5c18057064e0cb433c86f705ee0e1c5ad875d0ebe2dfc5b4851b067e591c45088ad2ba6460c541813316f9065e0a785b50006016c10880e900ae0c7c193870b0e1a0cb417a87bd0eba065c5ad8b83170a0e1c5bf8b690d66123cbef833f059622e45a487810d8b0c04b5f419780ae016c2da87bd0eba0c9c001821106620c7c0cb86570cb209c4126979a8be31744a344197864e0cb417a800300b608440748057063e1c2c3868e7f10861f142e886c50d66123c16588bd0be2218c0688839108e065c5ab8b55168e2d441b4851b1f260ffcc16484780063abc16d8e8e90732c745ac827d03811b1673f8003063e141c196850d09aa1bfc9f682c90d8a312c5a28b6116be13847608efb05563a023dec327065a0bd4001821101d2141c386850d0de601342b984d5070e2eb45b18b9f0d7a1b167b983ff1ec916d602d8057070a1d7c0a78179000608440748507064e1c34196850d05ea013426a9053175a2a2cb3d8b62809b141c386850d0099123e283870d0a1a1bdc026d5c500990e1e3868b85064e0cb417a8b5b0a0e143426a838716f90f9637b86ab2732129a0cbc25b07fe065a184c25b07da08ea12dcefb055a3dc211dcf45055a3bda0f9c32d064e0bdc77d8ee103e63dca0fdce0b000637746f28327065a378417b81f383ce3baa0cbcef9055a3d8a081c00302063abc76682af1ce5040e9b182ad056239da078cd87198a5c846b9408180063b3c1558e8a80b7015c001831f065a3bfc02d80812e36084403680f103e60b2400980031d8a3a0c01c81f906620c7c196850d029e021c74d80f51ed203ac01381fb1c62092c11d819717921ef407192d51eb6040c2b984e317a107ee0478f691d06000c76281830136397c02e94231e3a10cc06e8f5a83e7054402d40f180b6000c76281fb1dfd020602d80031d8a3bfc0fc80f11e3a02040f981fb169107ce0f9805a81e3000c7628eff03f20c7c196825b303a03c212dc0031d8a0ab41558f8327da3a0a040c0811dda3cea040c05b00063b1477f81f3010207ee155825a83e7000c18f832d2cd902060018ec51dfe07e438783270e1a0cb407893d901024a6c2f282f50dda1bdc7b48f1d09fe14347c184a5091e2d32040cee51dfe0c9c1968f8705ee3baa02dc0031d8a3bfc0fc831f065a37ec10c802f00b60b2c7c182ad29022d243db80d1010203c49ec83e481e3000c76287c5163608f411d8900810337ec0018ec51dfe07e4772805926fa4f6c7c38f811232195c184405b800608646fd8ec51dfe07e402d80811eb620e49ec8ee512321b147c3405b80063b146fd82191dfe07e479d884700b624440f985b51e3a03c474181fb1f0e052c78141fb8026000c762802f0e221c3c2f385a30b7607ec7be41f380063b1477f81f906620c9c77286c51f0e1bdc9bb85df03e63e02040cdfb064e0cb404093d91232) (q (ReplayFast.packedGroup 6 0xa4c8e684ff03160e6c9c882491bc6096caec832b02aa0d340cb8a8f16ce2e8caa887ad175a4ef43aa8bae84b7142428784d0832f4e44284850f02aa065c53f86bd09a22a1a124cde300aa38247c28f471e0e0fc42e788930faa0a320cbc6330a12143c53394bf022a22dc26d87b3032e387c4428b5c832f22145c4402182120dccaf78223069a4a8cac295d1004249b40d7804904760c22010c373069a0e3c02395d104920b3c11195850b76065c329802102f24e020cbc27504b609ba010d38d00e60082023c22302120d341b980472b860cbc19a404786e6088c0cb926d069a042415d8335052613fc02395ef06120e3c32b82d089ff01d403d826e85a3088c0cb926d069a0dcc08482bb066a0a4c2808513087e47340d78047082e043ca2242538eb60b44c0f42058eca3f52101c20304a6081c1028fc084a7080c8a882091f6d080e0fc96b0832f0dcc0848223069a011caf783090ca60e3a084c34d065a1c2c38780030596065c47285bb021261643534109869a0cb400182c906e60cc40cb824b130e0e3c084892e832f0d34196800305920b2c38883310a221c3c27f8373071e080c02b827504de065c12985c10cae10fa101c373069a0e3c3af8202928309d4acc84e484070d34196800305920b2c01a870f0e16054408786a70b7656d43588203165524fe108892711fd24be001833111ca092c3298308925738740b449218e0e147c3f5491d8a76119c1dd846092330cf445888b70f461ecc0b080d71c5d08ae115982892271384235856292232214487c7ab086d24060a687388e5714cc3e6413d890604f426a444f8dc61b74081444b8e12112c22787eb11621caa467c5392be1168619e85a110e122f63d192792de922e62a68734915f1e8c93c8f3d25161c5224dc49b02bd1f1e29081010f8d227e0448085004d225639184f90a021ce495182ea9107164414b85930b0e08f243dd41d2f72110a432c2cf283a5a7a430c3572eaa5dcc967861b020505362ef92cf0c060532424c6d52705211e11190fb2559210e03a93029073180c2f081029013110c9a781de8fdf16dcc158319062e4cc439b864703e51f9636a87008f9b14642af47c39e7a220c79747bd8eba198a3dbc4790a6613023c6c32d0e160c7c00182c90d5d186633586f70de1004e00986188ef3004cabe470580263f0a32ac0132c1d183e00995a88beb004cb5a45db80265d2209dc013027516fe00997268b6b004c3e645ad80265d6a2d1c0132eb915ee0098f7a83bb004c0ee44e980265b32272c0132b6d123e00995a487cb004c9db43d5802656e21e2c0131d8d0e1e00995648613004c79c42f3802649d2175c0131da50a9e00993948527004c32a425b802654e2129c0131d61090600994aa847b004ca95423b8026530210fc0132a9107f600995268287004c0a141fb80264baa0f9c01329f907660099508838b004ca8741b1802653ea0cec013200d0666009937e832f004c9b9417580264d0a0a6c0132669040e00985a2804f004c01340818a9a1b4c39a406180de450a02dc5ad262a4b7202cc51b0a6e1de202bc047273900d601a805b0006081c0fe8eae806f4f8c17c81d8806b01649ec8013006a00dc0cb8059031a016c00187110a221c3c28384ff0a1a015c75a85cf00c2020415281750bce168c42985a502064e8c431935d0f863814747814d1bb905d6009850d0a22000c28384ff1d6a01840c687110e1e1c2c38684d11aee2df46bd86ff0b824dcc2d186af1d9607342448c6909d218fca03408180b200d402b850d0a22000c28384ff1d6a018401b8197063e0cb404086b309a235dc65e981b0dfd02060098059006a015c28685110006141c27f8eb500c2016c2e78395006e065c0c681bb0e221c3c18f870b0e1a0cb476785e7113e168c42985a50b7a0b2c9d183c51d92265c6618cc5197a218c2a084d30db604540f08c9d29ce0da45e482eb0c1e0a4c42c4061800612c425a84b71d9e622474740578026016c02c8037032e063400187110e1e0c7c283870d065a14342d680570b824fb42d182c90b92179c2fa84d110ca4c3c0308b49198a32f40ce81d10072327435e8e8a80c3004c02d85ad00b2065c3878711031a00dc02b85c10b4617242fa88692612218c9ae8865261e1c2c001832d063e4fb416486af0912143428385e709a219e401a870d00c202049fa84b500022df46bd8d79078a13943f281cd0a36606463488a1115a4962040cef7055639f2030c0811e11015e009805b0b5a016401a8037032e06340dd80030e221c3c18f85070e1a0cb428682cb00ae16f42d185c90bce17d426886ff10c635dc5c08d8519824d7429e81d104761f0c68084b506d2218202bc003065a0c7c165805b0b5a016401a819700ae3c0479f8f8f0b9e4e8c156886510c63304987935d0dfe06743e180011d3e0f24258988880af016c2d68035032e015c11d81030b9e4e8c431886b26ba4eec3e1806102963a4a030c2ad29263a8c0a68e0680af000c196831f0596065c11e88e5179100d601b819700b6000c288850709fe14347608efb0b5a08040e28f372746219498792dd1d024fb47b8825b2902066401a8e2b087a015a01bc19700b2016c01b8f1927b2000c7608efb040216b4387870b1e6e50149d182a504b62194966930f00c2394424486af0b76015e11e8f6c806f) (ReplayFast.packedGroup 6 0x1c1c19e818d031e06440c597df0e5e1acc2c787f30fea49cc3d192792d724994797928504f6389415480a70fd208e417b82fb0d5e44fc18b8115049609849318a908b1f5c74bef86b3067a06341c496b9060e0bec3d6811524c6230a08cc18d03223d7a074d4c30ae900c62c7859f0b2e03a4354803114d20464af680f7306228e4b9089ae8233165c01880e914d2163c2cf86a90a8e062c4b3852508f60eacc1880f71e7a1ea44558e250c1a0a244ad824f2f9a0c7418f941881d3165c074831702f604622cbc0310303151c1ba40d39c2a1eb2048c4790f8d00c616880310122251c27e816501a60c5c08cc3532a165eea069c191031646b41654091831613f4b1f833d031a06445278a73147e14f41b1852108f205ec47a809101a6046418b835305ea257c08a81692d1e1eb208cc3630e1213f419e819103160b2407b815f0f4249cc456881702d61cc422b8a2681a729cc527967b13a5024629e818d0322062c35986bd13a60bec17b8115062e05a416487ad01ee5af2018c5970b3e1bac3aa8a6f06c6292c29e88a70a7a29a429188c106c60cf40c0817b11e254944958031043a168447787f3022a04642d79273115a034c0b593d1297e26bc04886b90d6a17ec6f348a794d206340c882fb05ee045418b837b01d223c44d796c902d1212e3c088708eab29bc0c58a691496273c8c186bd116224f43d1954b12b50b462a482d0871b1524a6743758eba3c7a195c301067e557c38a40d3831a06440c59685062e034a168c74d1e3d09ee28d9646843b4a0c1c441959c5e5a5ca5f40c98c9609c2011c5370e5d007e8509131056243ca00cc46911f100460c8818b00320c5c00882c9003e00641b983750656240c13f88fe803f0544bd8401180220064b8d8373131224a413d895a8023004438380c900320dcc1bb837506b613f4011801f12ca24dc463893312a60d1414885450a361c5445088ad0fd20964397401fae3600641b98377003e264c13d8930803f00441a4802309fa5c6c064801906e6007c4b4890313060a440ca8303114e24d200fc27b00465c6c00f890680475c6c00c837306e224e44b6827b1211007e008801906b62522008c01906ea00441b988cb118e234410e834106e223541ad829106ee23ec384817d11d61e9ca78401180320dcc1bb801112ca09fc4c9401180320dc41ad8011003e008c168958105221c243d6975712b5007e008801906e2008c00f82d184fe24e2011c27f126d007e384829105a200641b8835b071a5d5cbb188c4802300641b9801f0e120dc41ad80110046062c499898d12d225b41a082910eaa5d8c4bd811301664dec0568101127d1d561b98988871b274c4af977d1365032600c837306e20ddc1ba835b0eaa03244af8a73136623d44e9838d13190326425801906e60dc41bb835b0e0e238406489b912ca275c4c98345043a0a4418a825f8f5a233a064c8e11096146c00c837306b6032449997f92a950326470897300320dcc1ba818d12ea52fc064825d84be0974832497591c222dc3d9958091c3212c383801906e60dc41bb837506b6231c46888fb11aa232c29b829111c21cbcbab88b091c318fc470497387160062425c755109613f400c837306e20ddc1ad895314c6272c4c189a714ba252610e8291068a1c243f487a12a951d5633c884b0eaa006418b852f0e4524fe3d096e92005231600c837306ee0dd44b28937118e24cc4a492fd2d89212e4ad801906ee0dc41b9837506b626bc53788f1139e26241c6c70905225d5c168c7ad2b0108fe238956e81d306440c580d38592043cb4540198032034cb8d82d081a706340c580e910963b1200cc18f0322034c1a8801881a7034c0c6818b127d034e4b9838d01a625d40c5823f118925d6008801f016525ce0c781910033006419a496794d2259c4d7496b87ea513a4b3c68314710b4647f827f120605e4a8540d3831a062cb8d892705a224b494886792cfe24a200cc0110032007c05980d28ea70d3c31497cc8d5f06340c8937089fb05f43a984fd13ea0a2cb8d892c89fb13f4357890bae36242a357c4fd02f60a0c4b7875d12d61abc1bc950a89fb251c0c6818b05120a14145971b120623fc3ae84fd1262596470a83790fea6124438496186023854b604947851605ec461d71b11850b6616c815291b349e43d1834512cd1e5631484448d5f27f40bd88d90eba25844de82910d5e242c3ca8f1f0a8e0ba44f346af8eba1d4c2cb858f031a167c0c587010e06085437a86af029e151ca0f8525128e15d24b5c5491e3d259eb5c915492c305f44aec99512a30a2cb8d8906929b11d433149478b2e006423a930092870d841b188fa927b14f4a538e15116124be148882091cb11bc2ba47538ea6004400f94750166224e2948f1f08e61894a4e4823850e24f23eacd65104645823cac303060e26f2257c139095d1cf634a927a8a231534ba2450185564c7c96e44ff91f6498c53144fd8a92532226dc31705e90cae143828b050624f449983732a150b4605688fe85771b4436581f330550ade30982b70e7613e428292cf0636182a15bc31706464b3c27e860a85270e1c3ca428d86020ada124c0870346083a0cbc64b0e790426351905a808f60147ce8fad01be3fea010c257070a08c4010832f02120dccaf78223069a0cac4c38309071e011c16682c90342))) (q (ReplayFast.packedGroup 6 0xdbc2a2870707320e5c0be85b793c2148c4b4456994520e641cb85430b6e152453a870906de05f42b489f72ad60cf43d687a30fd614840ad8a408b6f16dc28b846f0aea1d7453545b78a860e641cb817d13ee02fc1b0816b0f5a1fac293846f0e1215d43a68a7487230e4c2db839114a2151c3a4852508f628a44a883cf075a3c5478c95050a2a07ec05180bf20f125461c98395075a478a3a4c39112a20e4452087491451207e1cc839709ee1ed43d4816b01b205823a4c3610a42150c4ae8974872316dc40f89650a4a148c3838399072e0d844a9896f143a25cc3d088170a8a28b43a4839092e73cf407b95da92d325a427b481f8b6e207c1b0897312a728942a1895312eb1eb4ab5497392de060450e496f8a460e641cb87070a8613dc1b089698f6a55aa40fc399072a0e5c4b4817d13e627944f080bf0a8624843d6881f267a2214231897113fe18cc1db496d8a861514516496982fa27a24b3c42503f525964b2817d0e0e0e641cb89e913c2148c27b87b5110a56544ff86af137d25962a1817d13c12586806881892bf05f44f248338a921d242ba45b7906614fc0be85b70f46257429189f70a420cf4520846f02b60dd24aec7a307260e641ca83970fd60c4479a8f1702c210242058f5501c237d22dbc17d0a7e0e641ca87ad105e554425f86b30b6e26fc1b0956b138516de3d685b712ba148c3d6895e92bb16dc4ae895f94ea2214514495d87320e5c38388151152256ea5486fe906714fc1cc8395072e29ac383883313a2254c3d6882f098212fc08a86b312b613dc3d495f11e7a3cbc4c580f7014e4e7c23796d113625b1451d495b8a4629aa4a9ca6b0e0e148c49a48338a7e0e641ca811b098220cc3da955092a305f44fb4391943a11d41c8494d8a9e507a4a4c3550d2e58d24a3c5e500c1250e0d282188387070c9f8493f96ea0a0c630493dac8a4f5249dc691020524e6049851d166a2dac4918b76926f13940bb44f184460c6414e824d25420124013445f924613c422f4935872e0e643f5493386f25332498c52b2bda4a0407b88a9257e2822496c471083124ae6708dab0d06370a494c5610a6e14e458a492386da11a431f9464922f18a495e490d897212d4884490b812632fa484c1e7279d241e634918318e1240e3a5890c9187442488784b52215004600888c28577004415d4239802208e21bec01106f91fbe00887ee85270044149489f8022227a41cc0111071113e008844e829b00440a6486180222182441c01111050e6e008839a873b00441ce402b802200aa009c01100251c160088704882700442094901802255da2fac0110be915ee008857a8277004409d458f8022163a2dac0110b6916b600885ac8b4700442d144ff802213fa0eec01103b913a600884e889cb004427243c580220f121c3c011070d0bce00882f285d7004417542a780220a9a120c011048108f6008823c8477004411d421f8022087a0fec01103f923fe0089542828700440a141fb802207ea0f9c01103e5076600881d8838b00440e241b1802206c2429c01110a505d600881748207004408140278022009a47dc60d2c2123e608788f5847e142cb1848f18a5e5c422bcc493007215e2475c54725c5238630695bc91ab146c21b48d18a364c5ca3148cba4e6233a463c8012fe5231633186030cc919560d686549187031c062802702765bb2460c217008608423dcc06d0086170c42a42ff853a531a0ffc2ff03fe1ee202dc20100b515e60758578914f1b3c14f82f882b71414281934b02b658c2449c2450486503a444c0eb05be048a424c3630a6e5cc2256c52b2c4e12b2423c24f2d76110a077c0ef03bd208e2a686d30e7e0e0439c46af8a9a1aba3f7c7472c0a1b5432186470bea1bf215dc73f05761a543f742e786720b9a11fc52b047d1ede3ae894c8f1b1c3c3c6476589ba1eda3aac75711251d4e1f78764874b0fd41d2473d87e64ca2357c1392e7518760018e58872314941c842b78e820ada2edc52d0e7904f62a7813c8b7f0d3c95a41978702065a1d5c525075506fe1aa81be87ab0c8c1ea45b78e9221222cfc61d2ac1165e20693a085e753d4179458f8e1616fa11ec379047915ee2ed87de85cf0c0417344ff86f215ea27ec70d2c5d0b9619c82e488b714ec22d43d586620f521e2c74707890df62a6844f0e7108e62a6835106ee08e2182c29f0ced08e63a289011275063e39f85b683171d04392411985122caa064c3770e9609da018c8890abd00460088753019200440c7818b04725f349368357006225bc141890a8063257414280310316263408c898285ef1c2cba84119831a25b408c8988847318a400840c98022032417b818f031608e44fa862924da3854291884f13e213f44f5843713bd0bde3a980108193004414580c8831b0cf44b040c9831a062c13080c9006218a442386332e3624b44988923122e148c23497d885d30a4417442d98a6e53a2064c18d031e0322130c357250d08e600883570c4e5f32008d71b00225efc145882281930e04064419186960c141c44119831a12bc0c6819102321b541be82f68233046428e895100620cf44a1980d047223ec13083892d721eb4bfb426191f660344a1851d067a062c3f987f50ff249cc3d192790fe213fc0b59265250a158408a80b501ee119416c423992a204644a1971d301a) (q (ReplayFast.packedGroup 6 0x13dc3da88170fe621c440c85491c5e261408a82df016a27348a6939f124a0c1c4d4481982c6118c4f6828d14ca0d8c3848399072e205427b88b70f6a4faa29fc399072e25e2231c16308c6148cb168a5e88c7058c1cb8399051a2994384844909ee1ed40bc89a511d911260b1828d133e2992146c16308c6297c146844913d90a360b18a5902c620cc4768361051a291c29f88391466118c52f873f117227344a489a914425b143d0927302d24cf440c8984917322e40b1846314be1cfc1468a47106623b441c8a332f0226a44aac6970df922e60b1828d148e20cc476853f07320e5435986d5138e2732419c163106520e60b1846314be0aec52c48339066058c231864d14bd0a360b1846314be1d044c5854d02c61ce445c8377070227b44c288390c860a3241cc16308c6297c13e882b12a90a360b188391466262c2a6873906ee27b48bb89cd1172118c52f8679051a26a432381b09073058c4c5854d0e720c9418b88b908c6297c386847b0a5a1c8c96785150d3e1a3441c9440856f190c15b498b82c61b4c52c48df8c5a1c9a231c16308c61d1c52c483182661442231c16308c627b44188551131520c60b188ed1442058c23189ed0696148c3838399072e150c40b87eb0f421fcc45087ad2f9e3cf499e80a7130a591ca928717055e183446f89a921d6255240cc38102c609dc523811b296a2732231c5230e0e058c1cc839714b203243a58a4708c623b429f87eb0f5a2884aa8933d139a52d44c2446382c629640648a470e9645d47bf86330d662884291870707320e541cb853b103220c43be81152bc2118a418c5230e0e0e641ca83971061272e04397690106009a0bbc54f028605da4e3c11b2aa24cec26249c3875a24b24e0ca1d09ba286a4dfca4109ba29ac5288931926226524decec3129a01d405184e5019926e63a3838304ee28724d9c5390a360d84bfa49b18a6a238a4d7ca4d09ba28ea4d5c8e909ba239a4d3c9e909ba279224cc3930732146424c49a5910a28824cfc5411441266e3a0917693330e0c373964c932f1b9c0cb499594a203244fb498f94a224c6369854d02c6297c1ca83970e8e53240408f7f1452263c498863311ee14d4061846324fa05aa4c9c6d31319264629a8a1c931b1d1c7bf498ba99220ca466c2850da615340cb87471efe23324c4c399072e14e49fc49878c8e02023a2c74513073ddc9fc498187064d1a4b6ca2908d225b24b0c399072e157c4b0884d0622205a4b8c18b14e1259633c916a92c30e641cb803106264fe2419c28513091cae32597328b6f024c4d4439187320e54bc292c90e55058e0be896502f6236c0b18521130625820b1c96502fa0e444b2817d0b6e27fc0b189d913c2119c419838d12e116de0be896513e627944b2817b11b616dcb8389f68b6f0dbc4c0896513d214f43848399072e16da4c1c96502c6276423389e090670dac419496193c225161cc8395072e251405f8543062625824c0c96502fa151c1ba89f292ff108c08149799e7a148c8b2497782f223f24bac015260525ce2a393d692df07ec01383b5094d25a6343823a92cb058c4ba8965142205ec4bc496582c61d74293847305a20dd428285310a96259431297072dfa25dc3aa496582c625bc1b0896512e62854a5c833f12fd25961b0896512da119c514496586c20cfc4c08965247a25a450e49818e0e25fe291881e92d31c1c1b089690a462464360897b89724f424b7c163072a237447188e908ce486491e925f1fea25ba4bac54712f625d41ba8a6b0eae3c7a4bdc18105a229c24bac363067e1c1c0bd85470a460dd44798545103e25d24bcca2508ce25d24bbd7d1087d25d64798965144925ce46e8965140125be92284b9225125b647b8945145125a647e8a2d12cb0d844a249518bca0b4a4a2c0bf128924c61af83611199232635984be911f29544d19541149920ce06189448e931b6c46b416388ea058a0b9c7570ae9058e419816307320e5c0bd88f70a5205cc47e87090eae15d43ef85030a6223243a4895111cd20ce383888f1262148c41982890eba223c1b1816307320e5c1ba85310a961fac46488b1295e578a4afc7a32b7d20ce49885271066058c0bd88fc92bb0a5cb274953852e520a498c16302f623ca38dc3ad126219e4ad1983f0c1a1c6c9a5494b8cf21c5c30695a2911f05f40b1839182f6236a0b1c4750722223c0b1817312b9058e1c8816308de05ca4a2c395072e150c4a24163911e28b41b0894b111e0e44ab587ad0f461d5c78f87250c4a1d5428283552b9e029c4dd81631485252e4478395072e11944b68a2d017e251697b956a911f0e443ab846f111e0e442a2870907320e5c3ef894b128a2546290916526f5252e447854506de1c24ab587ad0a4224d2447c3910fbe14a42ba850302fa1d244a5828913c91d261d6963102a21062360c399072e13dc3da81688ad30cfca924549ad4e05a41b089fe87230e442b486c10a920d843838399072e148c40b87eb0f421eb4be780d702d51b062a18545145a14fc2a2854307ba15542c1857f0e9a28942758835111e1b0450e82770da60e047568977017a42622a4c74902fa254c4ff854912a2239629388e492a305f44a8895387320e5c1b7854512421eb4ab589e08e93257c292874912a611d42ba854912bb05f44ff495382fa25463a689fe8e93) (ReplayFast.packedGroup 6 0xd740c88a05022a5c2448d4277931a001a0b1d657000d004e0b180130e8e08e44fb833d01c2001c2a894bb13aa16dcb5f40138026001a0b1c163051a09dc16fc34b0e0e0a3428e8399072e205c29f87a1109a228407b8f2f0ac24a0438b80a708ca25220b1c831000d03863fc87f10fea1e8c3f9882d000e08e4146851d07260e641ca839702c60b7c187873f22ea3dfc2c686b3062214cc8b784c5102e15844d381151e9e3cacbe780e11d8655147074311800e1cfc2c68749145e5b14297888e861f08e414689f7148261044c742df8fe6001c146851d07320e5c3838817031f14cc29a89b882c71fd43d187f3000e0a3428e8399072e20c40c781630e0e205c13bc5331321058e3fc87f10fea1e8c11c828d0a3a27dc52897cf24ca14cc48980a701ee15843018a14800f058c146851d07320e5c003827711d226ac29988f305be1fcc40b870712f223da16fc163051a001c13b88e909c2237447989ab0472236c19e82df11ae5afc18088d30d3a553216fc163051a001c13b88f313561d243f788fc84ef058c479874902c623f411c88cd11b5001e0b1828d0a3a0e641cb800711d209dc47b870713624fe2003c1630472236c3a4828d0a3a160c00383990afe0e54299916f12c22134427882d0f461304bc2926505be40243ce88970d8509de0b1828d0a3a09dc18789b10abd0c3e0b1823911b60a3442787a324ca03dc2ed88f284ef058c3a488fd0e82058c473849911a60d54146827713621f3213bc1630472236c3a488fd0932234c146851d07260e6442787a3104e499424b80f70cf223cc166832104ed08e60b1830f062205e447b823906260c3c188816302f223dc146851d07320e5c47485330e890c4e188816302f223dc187828d06260324bb189aa8627058c45c431182f20a3428e8399072e1c1c18893f90a6a058c4714311861e058c1888179019223ca188c31102c6207a188c707061e0a3428e8399072e14cc26e84e10a7e13dc40a893501ee1ea4454884f1e5e4a042b080a70cf21194188874b0e050c4651d96d114210c3e0b1874912ed058e0b1828d0a3a0c3c4c48707062605944b6430f8e720a3429c851d07320e5c18783110e0e0d2c27b8815126a1ed43d488a9109e058494087170ac2029c452860d0e7611944f295350e9e286ca64933d12f90c46187873902c626fc146430f82c60c3c383831114d6058c52889310e710c4618783110e0e058c14685390a3a138450a85110f5a49cc3d1884d02c2057c2b080a701ee180a288c30f0e0e058c14684b114d60c4c39c8539072a05a4aa881150972275436a82fb08763d22187c73902c60a3429c851d07320e5c27b88150f6a22a435d830f0cf24a04288955114d61fbc4ea4511872e0e64146851d0a72205445486bb061e19e494084f70f6a1ce40b18a510d82498c08a851114d51b060b1839707320a3428e8539102a22a435d830f0cf24a0439c899514d51aee14685390a3a0e5c1cc84f70f52058c07b853f304e043c4da430f851a147429c8397073213dc3da873902c612ac492830f067a0d0c1a586c113ee26d408a86bb13aa5544528847b0a9a4f5c0a9894709a52496255839707320a3428e8539102a22a40b189250c1a38941d69467142a11ec2708a50924b0a3428e8539072e0e6427b87a902c2029cbf28935109e158423293228e770e5c1cc828d0a3a14e449a884f09ee1ed44d946958e9229c20b1c69502ca058c0bf8739047314bc11c47398e9224945164695851a251434a892513811a564c281650e92058c0bf835112e1180e23296d0831f1a54296828d0a3a1cfc0c796fb062e0cdc0af80f7095612a42de85030e721cec30182ea930b05944bcd76302c605fa4a2c28d0a3a262418885390abe213c3d181610626035ca8f4925851a14742348944917305e4479481f82f223a23a4c74911720a3429b851d07320e5ca83884f0ac21eb4458817911e652fc717845314491d2645c8179124a207c1cc8397051a541c458851d0e1214dc9fc86b327a21cb44d583690e91249648f88b890671acc48f481f91720a3429b851d07320e5ca83884f0ac211943848815115220cc3d49763124a057c0b080f7014e207c9408717129319e43069496903f252447b836f103d25260bc88b8903f0a3428e853707320e5ca83884f0ac21c2440f492591725d8c1468399072e14dca8388b1061e0d0c1a5872d136a1acc34e875f0df923b63a8870091730a3428e8399072e541c4278437051a14dc28e8399072e541c427856110661ea44f0889581c65f3a41cc52d02ea1c7a419c28d0a3a0e641cb87090a6e13da1edd2e307b601d476148299b9e3d7434b81f30dae1bf240cc70b2a823d741aa869709f613e430f8613112a0bac19086770e6a191c0f94499851a5b1408087a510521262366c28d0732290c52a84dd0a5e18943e4871f0cf21f1c4dd45b7860226d42a4c69d0e05118e36b86cd02051126114813a851b058c52c828d0a42148c519970714bd0a360b1844908c627b41468a6506c61c241cc8397102a22dc3978549130a18fc510454982c611241cb8399051a299438488170fe6118c4f6833d06c60e242db81630a9223b423189ed08920a34532839707321c2440a88b7294e1acc1808307139a5b94492454982c6118c4f68449051a29941cb83990e12205445b94a70d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2cbe0871b15cd212e325874f1262119407188e10cc11f0e0d286c107b605e449288db0d2b2a7434a8c2087b70f6c60d827f190d0f6e4a4817911ba0f6a360c1a50d821f0c49a8c868f8705e45828db70ebe23da360c1a5069e1b040bc985911ce243c48346c1834a05e428d834f2bb2235c360878b8d2a36fa360caf31562248c58546958a72146c1b797f91e5e038c06b97d2834b06940bf42e5867e5ae4a9241a58d82069417282891836253c291869518420d8c604846911aa5194426884f0c7218d445692792fbe09ecbb086690d6f16bc3e146959c5a3072172cd4f048b2fc4a768d3a834b0dfc122828b0f1606945ce8dbb01260d8cb958cd92e3a5c843978da30c664ab4acb92e92e6606ec0628d1703f60b940c6811505e708340a941a584460dfc0aa86950c521adcb8a82f31b2223544279279254e385413d8319034a19e448d962b2bfa1bbc4a0934d04751ade5a78ba31712235442788572d72212a179c15506fe1a5428d833f04620bcc23488d5109a213c42b88ad24f24a9c3c0827b2ec20c642d7962b10b60e24b5c8cdf13423284a3297df0d6e18e431a87c285e70bcc6ca88490c664154232878693135ae44384695854a0d4c34a82f28f17192c1118793018a1b0c1a983190aa2065cae08e2d0c522e7c111837f2c565c5437889410b6a57f4817891b0f1509166a782451aa11b0627886c1130b2eec1428bf08d832614142828b190e2cec2918989191a1b0423285b7109e215c70a8781034221c4b5c8c388d83321c64686c10c5214dc82a863310921cbc61c88b106a63d049de49898a4631d421b884f1c2a06941e28c88930b353c62d828316de26146aa85111a7526166a78d3b0a3610dc4278e15034a0f146a848979b8205e444b8b0893070d0c0b046bb8d7637024bec74b071d25e62e093b892ef1834b134971876a12aa48dc91b19b525b661094ed1b2925864e594f2929704c482786d529a112b61d980a709591b061b186c092932eeca768c748f871f0ca164945817e363a49ac179160a0c3cb6b8dba861f1d3c18749318a3605e44738561109e1e8caa58c1c924b1d7c1c8491b8d063692487c4691b21241e28d84990ac1239e298980d10531d3ca6447d18fa220a2465c77110511eae21b87ab2b29091628d8e2d1a7653e42348437109e0914a758bf0848b49e43d1837f0c521d1470a92a719623cf4940824506325c8407b86791a8a5a7cafe946707660ed4272847d04764ba21edcc890a36239c1ed88ca91fb14446c848fb8f46601a47bc34f0c520e3caec83231b761fe612887f92b0123ceb4087ac87b711a41ed8c091176233a474c1e10e01239e29c83da91bb0d2c28d88dd119e1eb493c88e38e2a19e4b3f48dd953a236eb30967e91971584a75884d11962a7246bc51b0ebe0d3c31483990f6a57641c7980d064609440538f2f0f421e8c93988ad109e15842358ae719fa233c48348d388d653aa466c90f119d0886110881a9177500ca7847838a721e0c46748b98eba199244bc8851b2511be23795a290ff190443f881a911f1504aff485b86c60d7468e48598e1e4c9241fc72f0c661eda417c6110f8721cc40d4007800e1f0a004c00700111dd600387749037001c40d4829800e20fa40fc00710b5161600385849033001c42c4771800e1dc23b4c0070ed120566c888851b7d1fe64af87ac8f6b0d3c0b147b18a3e1a0c771474988ea19923a2c37f02aa18a41a9822329ea43acac288bf016208ecaf789408e771ec4073473988221794ab946cd8ae648022dbc4370b6d1b0e111837f02aa1c342a88e2d032e192cae08335255a19cca0786f08d830d7c64646bb8a22364a179ccc917120d4c17981a10c2e539a0dec29103791a56953884f11a9180e232871a8b6f158429b8d948b071d7c45d457f88d2364a29fd4d70bce072437a451188d2117a27bc94b0e29107e20f80d701c65e42278c2892f451266953884e88a30a5c9de43db956209fc54e43998c524d1204ec09d06690e5e1bf8131114e075417c8395848213c21c9d5f70e010e463258edd0da21b2c0e2865c8627146c02c88fb29110c4611d8274861f0e04ba142df8cf2519a146c36f0e1249cc45694250fd108e62cd817e831f1eb445893d12d4e1acc08a845082c71d7c9fe40e1876a5a7a009c7411009001e0098a2502c6001c0708383051a0e541cb818f268d058e11c8013051a26bc526853309c2284416f83ad02c629aa13bc5e507b5058e070800707260e543a091751efe058c8f6423980260384146851d07320e5c512853527f208e4383874114d508e6146851d07320e5c4c1418f816a11a497241638bbe0f6a070c69500271d241468013145a14d4070816305be29d20b1d70701c30a340098749145a14d4521816301c229d20b1c28d0a3a0e641cb87070a7e205c9fc88a109264a02070c0130e92290c1468a2d0a3a03843a8882913765b143d1884f086d03863a886cc8027001c4c9801304720a340b182770d66063c07089e5062627a20c7c28d138a0c4c4e440e1867a063c13b86b30026038414696bf06020c44189899d061e2902189c4dd07210c460c78a5113460c3e39f8818831f09dc359816300260384003828d031e0d2c3838239051a14741cc8395072e14fc9fc88170fd603dc4d387a1109a22844179281114a28bc4e284e1098a) (ReplayFast.packedGroup 6 0x1ab2492cfcf01b641aa356c57f133a24941ab862722d653dc4f596f70dc2275435697472df2170c0899797271527aea7b81332756135c24082d30d5a4d1c2e1920c924b26043a0892512a1270667596c51b6926fe67496c51b6526762bf86ab0aaa26fcbc589b924ae26743b149bf8afe27ac4e089be933b27ac4c089512e8e5be4089862913de02bcbcb80268aff15fc234846b1976358cb9089ed1ad515fe4f6851d132615fc4eb85370ac2213445689eb0c5227c424189ef015e02c4013811313e614dc099899d0e5a1acc26b806f02a527ae09986290a9e0dfc9a38951266627bc05889368aff264c4f581330c52153c4f8848313de02bc0588027126e15fc4f9c4af039e5b524f8c1330a9e4eac26986d722764c04498d74102a515fe28e80a71262138c2bf85629263608428e89311a2a335c18088ee93df58a412749ed8ea21f7a498c787126127ae099851d01e20cf429b83632fb215841428633109a215c45687810e5a0e2435984d727b212bc4f5837f255927ae6228301186527a669696c5195524961ab84fb09021c8c49292ce92a304cc2a793ab12a2134a2b2d4450ac9279e39f858c93b30a1461e49c1938233044ec97211b0526fe2b1884f0f4649e44df89e52d8a339a4f2c28528c630f24efc53713bd27863d692730fe60b924efc561133a3e424edc133275626a437f84812eea10fa4ecc28518cd275e6a68cb92e423582423c0b12e2a211a4eac9812c8a1bb24e9c317288527460ab967c939f0ce4b6283012d85237e1ab869311bd24be180892e939b2674396462d8c5a02bc01349cba3360b6c8e449c98a725e3a06ad0271fd6035484549c789ae55a444e8ec2938b0a84a6349c189c626fe1428c8091ef23dc57f49bbb0aa31e24dcccb51aba1a0c6a449b58706185c311844f06fa26ce32995689363190c30549af860200c24d5d81727b212ba4d4c4fb2671269e30581028c5b18b4013479b8dd21b843cd49a585160a0c6314779852e1ba43bc49a39a86030463149a1800659e244dc65904a10e96a6d83a5113647824cfc363133b0db4c12424b852a092a4cac46b08d235b249bc37f126d2646b5d941b094905d6385854f08f65d944a6868d0a2a179437681752c8a109cc3d461baeca186c99f498f886e350a4c6cfed211a0354814498b8c0e167a4c2c47b0bea118c1d998368c5b06649e9461b8c5a186c2314677890219da4b6c28518f9253e93988ad2d4e4f4408a86b309ae20040ca494982724e7a4a2c28518f11b1619c86c491c304dc4704935adba2282498cd8b0a22320a492c62d0d59246e31392a09123174c13d97610cd22242487cd3912463162483c321298d240e61e8511199923f623d852b1ed523de3418ac491cf192c1db48e1825a009a46ec01b10961f7a2b3c84b003620ac12283510f6a1a1c2b392db2c7a1c0244bc1790489212e00d87590489205611d81d504e51f0e5ce828718350bae175864712051cde81080d7210d1ca6b518884848b006c122869528ea212a365c1c92e6d1a563ab862508e65bf4b8387553066012c9a29444848b09146a7801b050a321c6db85b70512306a2dbc7510c4e20acbb9853f8d0e087a278d77305d509160bf853f0036189412286950e520d8c2788289051630245938469067a14742db97d9109a215c31988ad0f025f7c1c486b312662f8460e83010ea23d745e746c1ab9a08fc47a801512cd1a5629f801b12da1934278453f803614fc337c26102fd14fe3ef87510a7e0d5c0c5869484c345ac13085c306ae18949508049044605543a2837f28360bdc917866f04761aee2cf81028aff213c3d197ce8a7f23f464442458036091429f8d550c4a14741ab8d3b0a2210dc62d884d109e4a8493987a3014e22140b08add06861d14658453f8e821f7c122424981d6048c004d3ad0011034e1bc829705f2503c9cb401b81a6092400d8c1f0afe09fc6458287174253c43d09273112e1d3cb71864b1b262c2481695950392346a00dc24902fa034c124853f0042337411183731b720c3c6e0853702f22c2428e834325f20dbcbfc8161109a006a29fc53f0aff05f46dc453f99160d3caec86ba8493034c6a98289050a0a2c60f8c8b174209241c68dc10a7e05ec1bc81c92cb22c2229fcdbd071a1d749d887012c7a1b02124c0d31aa60a2460f82851916088c1458ba10a7e37042bf8d1b2ed23e2c0e4973504921394584457f81a6354c29f8dc106c636e429b828519160a2460f817f0a3a0cf42bf856110ae1e041c483010e8a337229fc0d31aa60a2460f828519160a2c5d08dbd034b504c32583810e8e555c39b86cb0481034e0d280d302fa13c440a87c30a7e212e6a88289183914fe1c6875d0a7e4ec4381869b047611cc331481585160a1c5f847c3964e0a245b7453fa7621c0c29f87008f7b179c37a44f189e22612069c1a502fa069442587bd11ba0a2c3e18b9f071a2c1c40a87ad24e6034c3f981a105ca336a46ec7bd1aa122e631488b891af148c48c93d090b7072c041821690971ef46a8828519111f0e0bd81a48f7b06943c5c75d0e024ec436085df048211cc45c46c188e61ef234acd55050a32321edc70107261c0c9d897192cbd069634a8db70d2a069436083db183624940bc8dbb2a962c144a296da8d2b069436083db02f2239c3e1884b12621a54232846b29de)) (q (ReplayFast.packedGroup 6 0x15949a383212c2506b61a981ad0162042c12545658c52040c980859f0016195c2b24705844e57e237cc47106a606bc1d7938b2aea1062356c9b50266271c4d494e312ae11c4222861b815e03322edc3532aa516de2f28416828b1ccc0a2445f88f6134403c93d6805714ac23d802b02fd107e23d93ab026625342f28e4506a626044da86dd2df201d49c58199137a06bc4d88102805705542a7898b08f6043c09993ab25ce519c015894c85b31b4c3a386f883b315540ec817e84430d8c1ae8ad483b3050c3a2851d03b210dc142884f0f465f3c0538143044218a4b1b828b167d088628e81d9086e213c3d197cf014e050c1a98285051658cc314963711f62d020ecc1430322050c1a98629050a0a2c59c81a11c6506461bf82231c8a04cc9a384e50216571c0a941758a5e1c120a2c59f089d050e0a1814502ea064411087f703b23502110c51d086e213c3d1982701ee5a1a0c8c175028a0644110853508d2147421b884d109e49cc96b87a32d8a27c435680bf2b2a3534bde8cf10a9a045416c42219a722b64b9096c51a821e8493988cf18ae16dc69f419182ea05140c882210a3a10dc42787a32d8a3522110c14502ea064429a8469046214741a18437109a213c96b87a324f2609cb62816101ee278c05380a91402176c4ea8d4b08be1c5433c867d0d020aa4110916d19e1088638483690b3a1fa431a86390441064669c97211a8227b469f4175828a32d40a2814302ea1fdcb928cb682eb051465684690a3a14d42b0884f0f46213496b927302ea2af405f959502ce221464d811513aa153416c4175828a32b4234851d0a6a1584426884f0f4649e496b8143140232e422f8c3104c2153c65b8e251e7a3cbc30680f7014e04cc23892a1108e0c64a638936828b05140ba84690a3a064420f8af68323050c0a281750322186c23481d910c1186e234883104c225120c8c14502ea11a466641758aaa05fc0a1851d02ea10dc42787a324ca03dcb43851d02ea10dc42787a32f9e029c42b8781028a050c0c881330c36237c3d196c51b6226246d9461b8a3a10dc42b8781109e1e8cb62854f0d8a344414286e7032e32020c8c51d02ea10dc42787a324f205140a181911122186a46fc6310a5e45aca7b92b108e21114221885329c5224667482611205186e93285550ec6147466a8ce72c8e124c2bdc471247906460ba8145028606440c5c357031506464c0851d086e213c3d1926501ee215c3c0927903210b6637389ff2c0506462a78cd519ce27940c88997194906461ae819116a6022cb0f417582aa05140a1861b0af60b640ba886105b314746c48d9f05b25b122bdc89111be11ec2bd93aa91bf224430d8145133636244e78d089123186c0a28143106221863fb8d9c90633624b908d9c8c370514666417586ae14b4099862704c205d439341458286186c23481450a3a107c55f89ed15f25c843fb8af0828b27b4430846908ca05142328830828b2244b9096c50f421e8c4c98629115a1fd46d097df0d8a1acc685814529c6276a448cd8b132618a46c6836310925c7431997df0b3e04cc35984d713524eaca7183cd090210fc1d7810290c3147423484651326334429b836301c64154be78633207920c6314854f02aa11ecad183ad0a56262ca7285f48c37155430d817e8fef288c83996868c37237c0a1851d0fee186c4188861086d186e1ab81330c3520c628e88310a6e1584430c84f0f465f3c93280a701ee176a418c9e71b1a5b143d187f50d8a343436d8145288e26a41e6875110c11fde28e87f7086e213c3d1926501ee5a1c28e8437109e1e8c93280f710ae1e0436296c524f2213496b8535067204cc500883106c60e240a9828b2d72022c5cc48319a2a270436d96772c8d1fde28e84b10fee14dc1b194650ac20a14426884f10ae22b43d192790f025f7c93296c50d8a03dc44896871b151fde28e89f908f61fdc4188da11a1a0cac33c8a2293f3264c6d097211b19237e2aa817f13f2147421b884f0f465f3c93280a701ee280c2edc1330bb618c429787df22d6237c37b93ab09ae054c26c9626940727e428e8437109e1e8c93280f7109a4b5c29a814302662804b43851d086e213c3d18535140627041b194650c66577a501c51d0f465f3c053926524f21c1c14296472ec21e1c3068cd7188212343f5841b08e24b1c22283af2bbe26a432284629403260405a81330da655a44ffc4d70c660ee423049f98286147420f8abf13f2213c2b08537132633424fcc51d083e2afc3d1927924ca27b466796470cf2288c66389f9109a22b466796470cf2264c668853713fb0d8cb1249f98ac61584249853704f633444f38cce93ef2afc563845f154d27d657b8b1508be2ad24f9c51d083d27c656d96c515792636934856091ef23dc58941438aaa050c0bf46ad95b6244469c457f817a315a0a1c03502aa153c2bf847b131a1194234846b0a5618a44c586ad0a2a10940a18d69130b2614bb2498d8afe11ec2a78155006a15544f989f1026625449d5894d130259142f2913b0ec65bfc4c649f18afe11ec2a7815513e24eaa4f9c1550c4e14b41ab9725100a1c9c3a0813304c205d24c6c52b306e1454a0c8429131927c6295898b130b1b5c4c246ad876a02c4221457f8afe1ab44f5c46908d635a24eacd4d2d8a32e24cecd3f08be317a356c99d04c2) (q (ReplayFast.packedGroup 6 0xacb41803681df162c9554037828a00dc015874f02f2097420984650a3a10ca01bc25d13d609740d7802b028a00dc0bc8413029e0e2c01a80ef2f5a010cc2d84d70ff641542ef86510b3216243768779036d06be3a7802a806f00d40a2825d00560d3c1c5824308ca18a432b859f02f2083c0f782031bc600dc05880af11c206ba219c28313ea073e63c8911039d06be70b964b1126135a01bc2510652592c09c82f9006e054c3cd93bf035e1714ba09627306d090e015814504ba05e420989eb04862492209c20f077f11a42358b788487081c113cfe901b64222107c51d167e1e0c54541cf962a1e0c64b414580565a0c0a241778dd20bea0aec4810dd905160a2820f08f600ac12e87590c525c54041814f02a2104c31683bf28ce176ca63974d2e7d01060228041094d051e035806f283d0516107802b07160d3c0a2862912865c540a381cf0dd2089c12880af02a654640fd4145841e14ac23d802b04ba1d644a18243028a085ca81917102ba10cc05788e1094a4e6c26b415d8056083c0a29503042e1194314824312861d643a7838b069e0944112817702b910ae2888b1682bb45c423d825d0856507c26b85312736519c07b851d0ac210d442787a31e7a609c61f41458056097410782430716011c057817711c2054c0fd80f7028a27ac934815c89a314d457b415d808e029c28e94e902b910d62b08783109e1e8cc1389f6885745c423d81e100ee134497784f90b26052c35484a88487068c10c420f841e090c209c139010e104a121c20f048600ac1c581390c52195c4a19715042e167c0e781d10541083e107824308ca00ac12e834f02f2021c041814f02a218b472294c706521d3c3ac889b0a3a029c494884f0f463cbc4c189c1199e144461f420f848600ac1c5834f2a06085c3149715041e226c11288e112620efa113c329044e0be4150c6e10205073e17d82f9053a073c316424380560e2c12e834f0e9e18a4b8a8435015e238415082430827020c2094243805618a4b8a8435015e238445f838b069e054c215951d0226090c10c442b84ba27ac21542a18c525c5405788e1041e022c04181510c5a531c150865f25e65802107d715015e23840a9820f2a065d0221ac047049e110c045909687a34f6489d82fa85ff13ec27c89a92276134a107c0b10c5a0efc10780030487090c1e8413f827e0bfa215c25d008e029c05880af02ee1474470898d02a6213c07b96648827054417f862c87b706641ce425d80560d3c2ec92b50bb21f7c2ec8399005617641a781790e02168c06786650cba0e3c1918251085618cc232835b064e0c949fe80c9086610d4a0b825d08f6129c0a883da83b3104c05e81d888272bec0608ab887b7612c28e94650f1e2724577425d8e02168c32e86330cca119428e83db2c96097432794650f1e0a0c2098c7d1572138ca52478f9ada0304638425d84ba51945a147058e1e090445f437d8e020df438146f9b046077a379c59f0be91ab68e481e7233517663af802a8b1b033c2bdc1790055076e28781da8acb088c8e6808d008659d22abc7ad24e6107e3d19279109a5dea209cc490b3a32121e8c1570f810efe8b8938f09ad09763c18a8f06da0974a324393a7620efa1bec5c308c50b667e281f11fd1092e42c824083b71434b9c833483b302fc63e4191818202f457b4145879e105a0a1c40507f23f5a073c5f505b100ae07381430aaa00aa073c55502fe06440ec81430e8a039c0a284691a7d039e0a187450c52064407381d906a61c148ba8f7f13020e0c1be86470dba06bc9c5957500ea076c12584650826067a125c3830e0a0df42bd81af0e8a18a491e9503049e493c76c84332f95076e3a286290df25e2a0c8c1db0322050a0f6c34b11bd076e2aa817f0286039c0ec96330aaa0f444ae824b07261acc0ed89390aae47640f691a687a316340bf41e98cb2539412040e78286039c0c8c555032205fa0d6c54f026624da073c14301ce5a942aa81ad11fa1d8a0d6c14301ce155420f817e81cf15540d680e70ec6189c37981430a5e45ac34786a103d205fc2388e4502aa0f442b296ff0bca16dc2ec889f0a1602bc22241e983b2067c0d680e7028b26746af40e782861554073817f0c5226041e886f90289039e0ec819f035a5e2c314814312a60d4c2aa817f1302217c05a89510d5a131c39981450b4a06bc9c5957501cd067e234846b1a55039e31482a50462158c428878f033e5e544f781e9014e10cc5b4875b01cd067e91a81df246e3f9c2fd8611005e067a0d6c55502861d1c0d696330a3a0764430951d12725b5448186b31122155c2348c571d4a350a481ce450496255c067862c8aaf147444884690aae34e462b8d411a860d2c1b6872d11bf22c4c2988b69123277c4d24861828614743a381d90aaa21844d5889111be092c0bf48df88d6158c42688ad0e8e155435995f71272269429b89cc91232184271890f2fb5218662a8d37124634aa084c52d021115fe430857f15b1218605f80c11555211e2a694c8906318a432e47f789f6553a0a3c147027e18b230dc10f2d0d15961bd877887a304cc4d494e30c5211c44ab84450c3639141a993470c5a0c8c946424b8e0204cc26b94e313524eac3148e45035a092c2388957088a186c316424b890218a4722824b0b0e0f44a22862d019a02bcb13424b85a6) (ReplayFast.packedGroup 6 0x3dc306886493170d4c22846b78a6e53bc35b498788e21c6a35bc5370a3a157c427927929121c241a580590e2a125435b497f8b5e20ba4aec4dd19a9125e1aa8496904f22c442791833082312220dc27d181d089611293d286270a14189841b18791a8ea768c34892f1a8cb2d441b850a0c4c4ae896f0be231e428e8437109e1e8c41397cf014e14bc8b586310cf21a8c64084dd08f2125c1d184470836541c4488c9692df2efca768c7892bb0a14189895c92d72f04a768c7a92bb325463c88d5109e1e8c93c84e304f6183433c895d070a0a2c7998e0092bb53c45df47798a6e1de24abd54b18192536a788c0e928b552c60c49439b664dec6154939a9e230a248dc4691a150c4e48d89ed0625246e189828528ba0a245d8449ba9e230b2189c285093630fc1448bb1062631041e2965710be5d341458b3086272ec42f8878706c6119423583131866137438d8c36912b460c35e88b12f421e8c44a449b9236250400b85f112520d4c24d8939051600ac5a1884f2a3a244c6384939851624e24a0c35302aa0dec14b83a12c2658540fe4939927254741a9802b1162213c8c18913188924e61a98b33230600ac458449b86a6326428e833d06c60a2c5a081a12a3a58fc641981308f23e4c24d86bd18a1246e49c83c52cae1d1cad3891b163124e649c97dd05121e1c2348bb692730a245e049318d9e5b7a494c3c50e8e581a491c3c50e8e595c7bf979b123706a4b2f481d886e2f2a00cc019103a2472487c4371a19237e37286df038a237a483c52b12dd240e2dd865c91f704ac9ee476d8c1a1db246fc44326460ecc4bf471f82861c7a46ec00f001605220a1c8dd028620aa46ec3f307fe10047ed48cb9fd25ebc1f68fde8e3f3f647f3469f8bbe040a346c6ef2dfe17944a6421b843622c2296c52d0e3e198434f868d04751dc63b8930089b70c6426d4839853a041ca4342b78e820adc7bf91750bbe20e23f1cb5105222d8224dc521052e4fa416580f70cf2126a3ecc443088a0ed421280268c571514b814315870a1f8c67042b58c5605d210dc7d9062a086c15a4435845216d2149c2b70e820a4c9d486e508691f8e82e8ba4856b0d5c15a46fd820a042c01344e989d21bf20c4d6ef19c9061e0c381890fd114ee29d94d286171f8c18546d18c963b74368958c917b500caf847358e6a55421cdc8bf07351f1e34187c6915f0d2c4574805900a0f4a44dc34f2be51c9e39387ac912715cc8e5414189a6135c2409387028120ae8f8923307f63fa2402c8430ee10816bf4875b04091dc62f093d904e5191e075800689c7146cbb042938e820adc2718587052510d636f838703e610d2149c64705250f061e083c311951a1e114802689e30adc402882b2ee613c427c86868e6b1ecc45b91108e4f1e8c93c8770856b093415a87268d0f1a1c39a8647020506963a3864b034a5814b0648918e8220ac15b8f7f22ea177c0d8488384521ee2224c32906360b320d1d73316a904ee053813a8023072446080111f161124b78413b84a2093c1948225034604ec17c4861a71233d242ccc5f1abe496469f47fb8a6614d46ca47df85162c6a3e0c64928751ee61bc93748f4f192433141d783ae09ca0e9c00303a51e6e18b92a68f1f153441447798a6a30423b8c34b305e3cbc07b80a7059a5ca412841b3a9ba0d1c3d341118d4a04440d9473f8076514a160c2c1134113c639f84f085d7164417546cb86f21b2a2b3c0170acd1c8e205921a87331d7c1cc47218eba1c0a0ffc7470a9100be01781fe8c9f08343dc422186c20882317c357123517c600b88dc8bb71d1c4c345d986f2220a225c541089516ae1a588bc8b3316ac4b5421d867a08721e3c4dd078d140610085008b270dfc4a043d784020f5a1cdc3530735163628e855c8af70d7c1b1836115710c4e19f831281cf1d1c073808089c70d540d8872281cf261c32180e6894f14d429c8ad8894b09fc5fa443586aa1a84390443384fe2fb2213c35d06be3142209cdcf0d36040a1d2c4272fd50cee1a1833a872b5f5c0b041d38446074a12ec84f005749e401541cba1b207d4859402ba8be23ea00bc1cb0056005c2df425b8a560ecc25341cb805605e4067825b0056005c0e5834f011202140a781510c5a241c1c741cb8af6033c2bd801704ba00ac1a780bb08ca1474aec81ca87170abc2498c9e854707d42f8425b80560d3c00b825d02f20e3c1bb89eb0a3a072e0e589f4839f053c0a894c70c5905760ae84d68323064463c80bf1569072e3c181ce824f0dc442c40bbae5e039406e8fb2806f02ec05b8770802f00ac01b822306e605e448b8e47005600dc48b834f044618a412680a70eb21d3c12e8017004205e41b9826b0cae4e048e68075042e5aecb5681ef0a3a60541df8561074a213cb408b82802f00841b98223069e4e3409385e30e0a245c31480b1015e09340e581b70b16005c0e9c1d30716025419a4017ad26200400b82a3270e096c19a41cb844618bc0e5823b2e5a18b20bbc1d502ed0e2e14f81d50729090e0e98126828b03045424037828a11c401b41458b1a0512107c4f927c9051601b814500560d3c3a7820f0c52090c0a78089010a054431684831c8a066412681b70b0e16243289054848707bc70b841683330ca407a8198841f00ac3a7814504ba2e345d68511167d06be2408438806f)))) (q (q (ReplayFast.packedGroup 6 0x54a22bc3552cb61a3c15a823b0456040c1bf9347018e031437e813302a6135cb4e832925fd10865f294ed1a1108f611d82970bb208f40e283d528f9025e2af884d24e6213c1b794891f2638bcb5384950bf6174c35a84bb10364fe422b80970841113e325852b0a9a4cac36e86e3038a556422786a507664b62491c91117b92476a6e8aa4831f0d340c747b99002398a3adc5e709ad0ad62c3858905690b2e14b87b900060b2a3a9c23b0cc513fe2ec869b0d1613fc1ea81c5047651f22f6d6bd109d0816bf482050eb61d4c2f647fb8a6e1fea482c98d09c923f61f5921a91471a2c16188a2919b13eca4a48bd86520c6cb5548a58f7a1c02451d2fb07c920ce27c97b2904f11c43d381c526891a1e3439692903f449425e920e83af19240eb47e588d225322a4c1cd038a15223e6c32913620f52350c3550c4a596c350868f0eeb08ec32f4727ad56044449d40ed81da1f520d8c37f02aa1b240d882cc8d4711ac2348995120a2fea2c1c537172105760ae84d28adb0d3495a449b84524f4a20dc47b2d41097e2c585870de90766319873481030764040962d003507660df841b01020974433801706d658b424d847b0a56186c28e81d9005a160c457825e83b307644ca89c8893758b400b836b0ada126c05e88332619160e29c88bd1299126e29c81d902d61eb43d1849b018625122b6d62d002e14742c1856d0d4600b46c446a3919a367a2c1c27f185115b629c80c3119d106e04081bf04ba106a2a4d47d0205106e2a48017019209fc20d454990ce15222abd4ef0a6e2c52140c2811545152658a841f8a222bda20dca990a222a92140d4ed15f107b61408b8e81870d2c2ab4081848a07b42c1945d0ada06fc06188fd0be21474040833d0836107c2a493ef25fa1c5413e9337180d152613e8c10883f14e4016933d0f5a49cc13e87a324f221342a48c188837106c016827d1859030e0f685830ada06fc040851d0be2030a0f6c583037e15b4a2e88fd01021a8c2f8836b0a72107c6a18d4117da07b439686b32cc21bfa20fc539005a4cf46b08bf90f5a49cc1a4841e8b0706fc1428582818709f4a7080c306d6228c60846bf9a7e00b46af46a39a7200b46a64583837e17c4252456d848a09742c1825d037e15b456c851115c602063a380808b07160c122442b88562be22c1cadf0adb005cbc94549914a1c52261c51b0a322c020dfc1bf04ba00ac55384c30ada30c42a488870f6a3104b3d8c2e8adb097401589f3154d15262f884c380562ec401586a2837f30f4015c1bf04ba16341a6856d0d7e1d7cb1987b50b06005c2f8832106460d6cc0685490a3a130c393802b104d1c9e55c8c532aa2046c39344c3956e326462897ff19061af4261418f88a2063a2b3c34d0ace5d9a35fc6bf0f9a146c3ba88db0d7d1f3646d8a908d7f1afc28e869717823264a6e87a124e6221463d4775978624445db46bf956e1a5e34b967e8b0b137423c80fb0cf60f043ba97850d7e16122b6c58d037e1d2c2b647418216054a323c25d2f390c2e40f830a8bb71d1c3f240818bb63b9c0408643082506fe32381bf04ba2ad41a687cd190224745df85f10a72146c3a089130ac2180c636491d8a7253ac232846b0e3631b23e6c34d12de17c426e85390f9a1d06426884f24e64ef4aa88297189d191e0df825d156a317c28d89ba8b1b09743b7429380ba191c0af41bf837e58b464a41bf84ba0a4c55a8c950b1a322426e8c810e8206fc64b967b189d163662f8109190214644dd429384ba163455a8c9518be32241498519092e3202149c3610a7253847e3811b189e0a4c0df8c9719021c247c9948908f21ae49fc80970c02115c3ebc6410fae21f22c6cc5f002e0a245df456786425a32189c46918ad097612e83130ace05e4618456782f2147462f891d18c614dca2e8c61069616345da89410ace310c4cf86bd23065f8c45881ed08ca11ac93c8c5909ee315248ec92918bd1636a768c5684bb05e412e8313196a097448e858d0626595c1e2885f2e9a0a0c5a3458d84ba0c4c0bc858c923b0974189817904fe2f1a47cd4ed19a1016e0ef9237239248cc86a85cb00b5230610888c12ef121162358469197516366568511197109760bc825c8abb213cc20425d862609744da8245108a24a42ae858d086618a447c458d8a6634fc23480c10b1a213431492d7105a23e469988918776247422d863309ea248a2aec929136a0914bc3851d112214cc69f8d5d08d2157442786290f463cbc053963705062dca491c8c92ad121160bc831304ba248c25247418e8221124ded69f07760e8c20349b5932605e400b84a4936306a4bdb49779e5e38940538976934b53bc603444ba0a2197a219cd5109c234ca1e3c51d08f2137422583c684bb0c4c12e81790865112e22584be886710cc6af49a18776116c27a978488670db421980170be2268435983a110c1268628e8f932fc65e1c27084652d4a34cc38d8d5c84bb05e412e499b89ba53ba12ec31313365f84b198d6106a614746a1825d086d266e189899a8d6f0db428e8f9329121ad435c86370d6d26764e591249337266c1228433128258cc1b685370a3a14446778d410d7a460c1a58ea52fc622c40f684e108ca49e469c84f71a55266e00b84338a2210ca4cbc4dd09c234b24c6c16d21ed219693c87a306963cbc79e8717014e) (q (ReplayFast.packedGroup 6 0x460c97c8a7e81db5e64005940c81a72a3c5b395951721016eac682750b0e5e64bbb8742805f0de414b939f1c264e5c0ea949f27d256843358003012a0f92007c02f1c5a003a017c00f00b605e42aa96170c9a003c02d9575018a1bf401789990ac6021c02180ec805f003c02d9575018a1bf4052802f05c2021ca9485b509ca17ac81792d30de21124ae0402f801e016caba80c50dfa029401795290bee0b3c14a866b01a500be0bc800f00b655d406286fd014a0dfc3868155052e04c49cb802f0dbe099419b811f120a0444afc8386823f0914299851d023e616c16786790092157c42787a324f21c5449c416f971e53b4596411f852e022444f939d01ea05bc167811f0b761704b13416faf725074b134105afda53bc590405b801e0294082805b02de3b0c0a581750f8217fc3c98619089105d6007816f1d86052c02d80a5020a54a41bf8fbd05ae112433581dd04e505be06280c70dfa587a082c2970262384c761961f018a1bf2076c2952ca1034eae086f0814b15440cb402f852e13f2007c00f052e04c49cb81d52c5605d40bc802f02a20294b2780d3059e5074c2d84712ae5034e0ba800f02f200bc27f80a5852e58acaf2831f06360544098939703aa0e842aa8763014a0b3c02185f70ac650f2052c151052e04c49cb81d507420dfc0aa866b28aa24f42b181b105a609ac022820b1206047a017c00f07420a5c098962b1c2605d40bc837f02aa00bcb2788a72b92054c082810b0dfa24dc27282290a0a141c06982c1014a05bc19b80a70a3a1fec122823d054e54cc0d384e101d9069e2af884f0f460582017c00f052e04c49cb81d52c560e840ba81790aaa1d8c02d815308761baca2a810f0216162c2ec81b523b23fc4899925722fa00bc1ee944530950126270804882df0b1412a404989ba012202dc1330e82158a007c2b502ea05e41bf800f0456016c714816f029e0544167820d0dfe1124138826f0c9240ec272416f8e0638a4115837f02aa085c42d95150dfe08643de80030ce205bc16082290df905be122837f02aa054cb0f946702de16d4a80849b0cae506420b82532f3e03b626e98131ac634b46b984690f0d016e15a800f0456016c0a882cf0086097a02dc2b52b9214740bc800f045609140d380ed09c2137402d82c7051634b2163c25f08e25abc161c801082d03b628e800f04561fec0bc82450abe5f0c076425f836a097c37f41a7801e042c45e837f02a6587c16b40ed909e1e8c42688ad29e22cbc8c18b1c801f0ad40ba81790cf21a740078497048a03b427084dd0092022c10c81a7058d03b615a800f0d3a1a2c34d817501da053c041808b02a2021c01a927f05860a54108823b0a910b0e0f1869d0d360dfc0aa8257054a0b0c97d88a3041a0cd42e482290166009c07a84fb0a16589c220865923b244cc9a991a681db0ad4007869d02ea03b410c82c786fe055400182c325f60b1c19a843502a503b6345869b06fe042c2a6400f82ea0ad434e851d0cf205e422b8245001e1374076884d109e22b493c928104f3344c8c18db481db10dc69c8289180d016e25d8437170d003e0bc8175056a147422b87fb001e1a6c0da868b0cf20dfc2af85832f86053c0a882950d42016c11d808d2c1209e202dc17902ea1a6c345869d0cf209143fd851d0abe160cbe1808507ba06d414a878d109e49e43d1837f02aa1bdc076823b00b61a3c062860f066e1c543f2468f86fe599a2c1c84f24f21e8ca788b1f04f62cb2007c179056a115c122869d0cf205d400784e109ba012404483b08093604caf38bfc801f042c005800f001a0ad422b87fb02f2091428e855f109e1e8c024816d2c3e227c02193030b061a3c350d1d922fa0804927468f848a1bdc3ea80ed0d461f9a2c1d4f1163e2cbc44a8b1c8093042c1bf804900860a54b3340498216054c1bf97e700920a5416b44bb909e1e8ca788b2488af0dfc09993470ac6042c0d8815312a260e402284fb0a16589c22086590b5a1c0215ac4bb02f20dfc15a8e290ac61bbc22b961b2f6a588448281a90b06216c01345639c8a06b215ac4bb06fe0ad435286910ac624142c185ebac3616d401380832a25160e11483108ac7043c1bf80870a9b069cb0f82950621115e3fd82450a3a115a25dc4bb0a9a05e42c1454d88d22e3225dc1790b06147425d8562856b05d40bc851d2f320ad412287fb08af17642af884d109e22b43d18456857b147425d8560856b0dfc2a78133268e391406280c7035a1bf40d882d302b906c6044815282eb1c2c1aa8175052e04c47099555272e08a40ea86fd036105d6a2e81748457153c0998e45126e042cb6582ce82eb0af424b86ef06aa596c15a86250d421a3c11d8471045620142f58174892f0dfc2a78133268e391449b810b010e587a22bc9432306108215ec17908ae091429983552cb614bc24b86250cf2176415e84650d5a15341d18443087e1094059803f0746119420c86a28d5b11a44d2454d8a32610423c8898857b05e422b84970bb20d54b2d86ef048a1534be1814f02a25a7415e80ed247644940ef84bd0d5a10ec90740ed88e2201407645d9848a5e1c26e8289182915362a681192f0d160e143828b17e9158e2b084370b0515362b184bb909e1e8ca788b2a88af0ad41aa965b0d1e08ec1bf9347018e031437e813308ae590413883292bca) (ReplayFast.packedGroup 6 0x49cc383816b030e0a4a003c175001e15540bf851d05320d3406981950036047c00380490a7200bc087856108ca045c3d088a1127260641a481a8822f043c939811702ce55446934195801e15540bf851d069a00bc08f8007009214e4087856108ca06541a481cd114260640d4c7170cf21834b1082cd03520a6c3ba41cd85320124017810f022e5a1c4ca4195805e034c133411f800e213c3d194f0822f0dcc1a688ad24e64be40ca81cd05ad001e0698539005e147400385610abe119408b801b09c230a438d8c00822f012408f8202800f01240698539109a49cc003801b022e059e14b837903925da470982f52ee2009c08a82292dce059a08bd55117c9001e069851d00920a94017810f023e30a4227884f0f462134939853909120ad41b3816902d6256402e8117000d0b5e3e6869108910b2e5698b1723062c2215ec74729910ad64918be883bf146c28c8c16836b1374b3d8bde8293306426e8c20826f1d444aa402f81a600ba08fc379056902561a587a324f259540af40778c961d1c32e402f801e15540178239036900be15e851d026e00bc04a807703be006c1b982b5023d025609b82bd13e602540a488672f0d0526a76878f1a7d025615e8137005e003c0a48fc90036532c04a4149826e00bc15e94ed13e61474a6e87a11a7e0dcc15a83471b3e0c342104137857a14740a489f3059604dc00d84dd0b362fba09bc0c912a604da165c9f30b362fe44888bec82930af42cd851d29ba1ea445587a124e627cca7682cb11ce52dc0a495511a750b2e45689f3059619e49408d408597350cb1193d0858f1b6c4a442bd857a05d62cd8174858b1f44a8342bd801e2a8414ad4ed15ed06d614a853929de06d215ac1c92f8d06d628e82950a72157c42781b5069a30a49de829704050a663a7856c836b0a5429c81df051206d214ac00f09a2097ea778aa084ab01dc60e41df93e62fd2024c0d3005e043c0ef825502ea0124ae5867904be006caf382678a7253ac23594ed0c3635aa12fd5e712725dfc692425583be00bc087800f2b96094e33c95e70501077e0ef81750092080a0efc02f001e147455181df01db213c21b8a98805f03b40ba8049040600bc115d4ed1b3900be01780ed02ea0124101820d003653b44ab87a10f1e253c6cf420d89ba082ea768d888407147408fcbe506ce042c606407789ba3052024c34d00ee0122076c00f15420a1c545402f805e043c0768049001e047c1a6969d052e082c29c820329de2f9c1b394a5181d080e29c851b0405082e007820b151a0a1c551420b805e043c0ee96612b9507760078aa0823f14740ee8539023e14e4101c55f109e077e93c92810cf221920eeca95094e53ba08fd4ef17ed00be017853901da01240da811f069a579428e83672a3e02d416a83730652599a08fc373069a14e428e855f109a53bc5f2829721e25a74615870d023d06d6a778bf480ef0a5caf2402f809203b4017801b001e5e341a68373071e053c0a880772d3a0ca414b829b239a599c0828271270e135ca7189a90b2e4e04220402f801e130c299855f109a213c45687a3001e130c56f834d06e60e3c3a7891d029e05448c1802f15a103b607681a70a3a61520d3c28b05122c8a076c38501d90526a768cee826f2f643d58bec821711a405f89c881db003cbc640498092034e2aa800f1cca57cc0bf40959f925f0426e967b1a2101dea0e8979059d016e33c92c0809305d40248555001e39940d3805b00ee043c0a5809503be07ba04ac1a7001e006c07697c280ef39941b9815300ee04dc72280952b961a94069841b0d0d034ebbb81b50405025604a81ee80b705d42aa800f1cca4ad41b98049034e14740b780d31c8a016c087810b02960524343801503be077402341df9002135cb4496410b1656b20a4c14b021e05bc28e8555001e399402b814900e601d426b968903ba077c32492a504ce0574284958483bf09c419495ab0cbd0776c0a84650cae15841389809109d052600786fd255e4c1c1149585020a09c432b92a50ca626a4222411183be4094595410590021d6ca06405b8aaa003c732804902ea0dcc069816f034e605428e815300b611ecae586a50d2208ec08282d704e60a5441988c6820b04dc0658105045209c2082c47b1002231c27c810508ca105c1df41058ac222bc427405b801e1554732804902ea0dcc95a80d302a604dc04a805b05ae09cc1948657291a011a02dc555001e3994024817506e64ad40698153026e045428e81a7016a5ddc06594d904520a6c02d865704760414088941d2f89044620c814317010416a6f855714f1034e00780d300ee054a069c1a70a3a05bc00780f7020a005408880731e7a1e843d19273115a213c0698195086e2bda088c04708ca0772082c10f0036003cc0a86fd04520444076cfc92f8259ec210409581da5034194864900b501de46e94d906420a6403b40498aaa003c732804901ee047c1998331059619e435895ed02dd012614b8e1306f2069c007949f27d2054cad094d9283a025409c97770d9260340248691102a1c9a024c01b0cf25e649718415020a0124be14105840a1054082411f852e384c08f86fc80ef23740a494d92f2e01dca1f41dda4d20af20d3c555001e3994b3981758aaa003c0bf40eda9b203b4166411f82b2220a088c51d0abe213493988ad01a6))) (q (ReplayFast.packedGroup 6 0x134c295895100ea03341d684712b35015e23d854f0266134c1bf934712a201d40628108809b05e404080f902d614ac00382450a9e04cc23d84d327ae0134b22883912a201d41d696311446241c02b858f27361094b9e404d810203e4122854f02664f5c23d84d302d614ac0aa868d009a288cc1b941712a244eca0c8429008d05ae44b81178a5605542a7813308f6045a0b3c1c50d81045e4c286150846217207cc081022e03e4232846b08d2059c60797070c4a1b0460041678e362fea07cc1790a3a14cc2b0884d115a045c07c8c2b23062fd45f297a1050a04c4359828b177e534459540f98a3a14cc2b088570f022144409884f24f21e8c42688ad022e02042958489000e5c1c19d839502be029c05480ab02ce1c1c7128715115e18342d7867908ee140c23f96270d82026440b83a30bfa184443788750fa622340b580f92d7219f40ba91830a2221c45ec8bb5026224da0bac963180a0f04270816f81be101a0b5cbd7178e1a1433497a082cf14cc2b0884d115a30b45fb91832f420a145f3828b0d662f0409894d11659016e28d853309c21c0c02d855a822f05e4040811708ca11ac14481671a661b0438d86251ab9059e234846501025c1c6a081498e36067a08bc53329d504260fd963081a7449c91d84b7242d02660868970810302640b780810132034c1428bb881a753b413e8c728103026404080d302f22fba069c099010205e40b340818132020400380d3026614741448bcd180e10dc42b87810d8a0a2c5ef81091649034e04c889701a63054299820d29dd034e71680808133020404c8179022e034c4c984a518bd034e0bc8981000e034c69f94ed17e9045e04c80810a32045c12e89932d8a1e8c4278285086e31e208bc0990102260428c800701a6045cb6287a3109e10dc1448c0c822f001c1448bd281a705e4411835901a5042637394d081a70e0c4a583b70da618240ed93aa8133026444b85333082213c3d196c501a502660408007070a091429984dd3082213c3d196c529de2f4c716825c810302040bc8099021205240b54109822e353204cc109026605e4040809902d614740038289179a301c23484372f42215c359828b0f022c9436294d117bd0426084808102df05e40b5cbef02cf53b469c410981020e141228109022e05261448bb90a22301a08bcc1904fa3212084c081000e02641448bcd00922f7c008828b1649026660c94ed1b19020628c8099010214dc08496c52e421e8c427856108ca05e421b8d411a7e1d4431286648213001c0bc8bc729da32b2069c179000e09144cd8bc68103001c04087a3109e14640bc898e813314641c2833d01a60974b6281010f421e943d188ad0fb61fd442786c53082091409981090e1214dc1b197df0ac2008c35985d3275611dc40b8601089a045c1bd82f9051e1fa404c82590c8221f444087cf108208cc36386690571045e14482851765042612e96c50f46213c28c843712d9034e1c2851906fe034c09881090a6e045c12281492d8a0404b9087a10f461684456884f060e5f7c2b081770d661194a6882f911f626a4a71816f077e0a7c0d681f30362013c21f41498a32001c1448bcb08d25e84359828b29a22c6a08bc3630e120cf428c800709ba61042ca884d109e1acc3d194d105f25b140b0828f0fd208d43ef41098a32001c04087a3109e10dc1448c1081a70e1428c80d3048a042429b81172d8a0404b9087a10f461684456884f06025f7c2b084210d6623b448d4117826614640038289179611a4bd086b3051604f458d95110359042628c800701021e8c3fa884f02121b144874109800e23e45eb40d3800e6104426884f115a1e8cb62808123060a245e24081ad8a4dec5eb4049a30649ac362402f89ba2342015c5f7059d003e1ea860a800f0a94003825d001e01240178517005655040ff84c2805700bc28d85170092003c152800704ba00ac084842a805f00bc0248116805f003c2b382a5000e02040a484dd005e034c024800f04ba236c5804149854a001c040853329de034e02482a5000e0974bce8049054a001c12e800f069a034c552813786ee25f2069c049054a003c003808104ba00ac2b38a9b09ba1adc7528aa30d6604da024c51d00920a94003827f0055012600780490bb60a9400380490b1a0a5c06982a5001e001c04084b1069a5d9c0b3916f308205240c78c1682cf0dc41a68297109a213c87884511859012615280070056003c040804903fe0dac1b284dd0216301a024c2a5000e09742aa817f054a001c015800f0102159c024836482131d443e440d3a8ba003a024c4b1036a0522017c697001f05ac017800f054a001c040825d009214cc0b34049854a034c017c51d054a001c040802b005e0a940038081021213840b5802b06d6003c08784890a6605d4614834b00924a020bacc010cf254b2084c51d021105ae1528007005609fc0b582a5000e00ac1428bf482d71e140074117854a001c3234109854a001c1b2802a81a7001c12e8aa0805f22ecaf4400f854a001c04085330962097400797c104bd003e15280070056020428e800f0a3a08341b2400f896209541b24007801e155411c8109000e00bc00780d3003614cc08b8167a9de047e2708b13130e2baa084c02f021211ec003810f001e045c1299466822f001c0ee4049914222a4939877f02d2) (q (ReplayFast.packedGroup 6 0x1c0211ac1fd0e0108ce1538700845f02fc05e8c7884570d0c15281932d764cb4115401989c200620dec58708e256ea086c5890b0e213442787dd0f4606f40868161304e17d425641bd860606f2116c25b28ce1a243a9422b8566609a048c4dd012104be0978d5e844b11e43e341cd844614e428e8561039a1e6c427420d837e5c8462c420b837e3214b908c98840b5c9400642039602610458441f3909e07cc3d1835d2d8a31220ffcd2b09c234ea0f9c84f10ae076c3d187812d8a1b1468941df867a215c0ed87810d8a0e241838b6483bb15ec42681db115a2adc58b925915f1076e1a1884f2aba215a0e6c5370a3a24520bbc5370a3a05da0dccc6f005a35aa0dacadf13122c4a04ec09d120d02562918094835714ac3ec412f8962218207cc5390c5503ce3a884f081db06fc61d40c38462030a03bc0af044900360d580ed0036003407c8077018604bc06481b881db003429c81ab0a3a01dc29580c3000e03b41d681b5109e1e8c93c81cd02ce03cc5ea4167875a609c4c180f7014e059ca9685bb031d073606180770356003429c80ed036a0eb409780f90e9607320dac51d0369073629c851d0a56213442792730f4649e4aa895f101e625ac5f386d509d24e9a076c12f001a03b428e807701862fec085836718021fbc5ed41b188ca158442787a324f203ca097c00d035603b428e8077018604bc1d685390a3a06c40dac561086e119438d8c0e836314ac426884f24e61e8c93c80f3036100360d580ed00ee00340618aa3130e2a5a097cbfb12223012076c077001a030c09780ed0356006c55081b503731abc10141b58a3a30344888c2a81db244c42792790f46213441692d724e604bc28e807701f20034061800703562a8407681b506963cbc79e87170e2a029c07b860d0cf25a7c9a7874f11b22f4a0dac4e10a66303caf480bf07761d3c4b5845b1dba13d4464412f80ee03e4bb1851d0a56003406181b5003603243bc812f109a213c93985ab03622a8a0dac0f900ee5d8c28e800d0186244c426884f24e606d4551955103621fbc5f341b5a4f20d2c47141b1981e221461640ed9226213c93c84e10a721474614870706961c5c38a85af012e30aa061c07701da030c07c962d08e21c6c1154167aa5a58c423e86a8818703e4b3f86792bce01dc07680f92cfe1a2434c80c305d6059a061c0f901da247c35980772cfe1a243af9763018653c43d09273115a233c9e88827193103ce4bb88ae81db03b407994ed1ad103ce07680f900ee5d8c46d94ed1ad503b6061853911a5030e0068077018606ac4c382808187003407980ed01f203cc0d88077001a001cbb1875f0e021c0c9d896c70cf2535c2f38103118a1194af380c3162d03ce07c800d0e9e03cc0da8341052a03e403b800d2ec60324140805b003506d6a768ae480b711ac02d40f3801a03ca0d8c00d036203b657580ed162906c600680f900ee5d8c0da81b1050e2a0a0d8c0f90ebe1c0c0d8867911524a020dac287151906c6006851d0efe1fc409784ef0a6e2472076c46b018714dca754077801a06c403b8a9b0356077c07680c3183103b6603846902161e0c1b38bb917be52dc60a40c380ee06c40d581df001a2a6c4888c0680ef06c407681ab036a146407c80770186137400d80c903722444b908c0e83735c8461640c3832a01de29c851901f2001c5ea834b0186233c0df837330b20c6c40e884d109e4be493c8bd70e2e183403b41b5800e2f4cb908c28832b0d0c0ca40ed836200340038a930a325b143d180ec836306d40d8820a836b06c407c81ab29da236c6c541b1836206e40e681b528c507360d581b1045506e600394ed199906c607c967f0cf214640d883490e2a06d6454877f29e106c607c967f03561d7c00383930b76003414085390cca1194a7541abac5a03e20d4c3512be5065628c81010329067e8c891f722d244520cac5390bda157a0bbd2f927fd05d605a863323bd00c629b8030825f11ac2b0412b8c021f5a094c1c929ad044622c984080630d8c018410d837e5b1462c4109825620e202bc8b10f5a213c02b855e81f300343b740f3800e2a4ca768abe818f31e415d8c7a813b056407c4081a4e622b402bc97b2d4d013635981bb05cd00360bc8081009a003402b8980801b0134040800d08ca11ac23481771ad20eb4360873913663dfa006c00702120d6402683830aa21c340408155018e05dc04e8277001a3b0cba396f9273a05d437286df11be071423880f3031e589c0a8983701f2383403993fb03de08145c040f3809a0204003934f07660e1cafc822d019a4fecbcd400d800e0204026810906b2031c04e81770706154438681550aaa04c409480f318ee5a54a948175066a585c117800d03720854bcd409d82ee14ac1c185510e1a3dfcab486570c86194c04e8ec32e8e5be49ce87d908862024aba8073269e608c1098110818f001c0848359009a0e0c2a8870d0102029415e85ff021a3b0c06280c703f605ac9cc939b035654a44b086c1031e60e4b0f409d8a560554098812f025203e43ec96eb0139063eb1392e682ef0f143a396c682eb5a54bb7956c82d714ac25484ab08fe0ed449b410d82aa04c409780f32a520cd49cd822903f625c42da4109809a042404041078296043408389368213189415b40f98a561454212890680af015c23d854f0266) (ReplayFast.packedGroup 6 0xbe02b801904ba147402d800d018600bc070836318e6320c0ed84368187006402b825d13da0384640402f862631840178c5880b7006402b825d01560384642401980b6006402b825d050a00342f8851113ba038469c8d3f0a565c1c6a0812b08ca0522048c13105f5006602b8179050a015c12e8091001a17c4088853301860d1428d8707015627ec6a6852b0c52350c4d18437109e49e445787150e2e11dc285867d0d021fac11f85fd1a6e184400c886f0c7a2062048c28500ae02440bc800d01563584b928d5e8123015c12e805b001a17c40558d6112ca0242070c29b2d89016e0bc805780b6015c07080ab157206fc00685f1156a047442688ad2306077455487b51555047602b805b01c22adc46a8aac81c3003402b805b13da2ad202dc057001a17c4070805b0a2218a408e834f15ee0e643da875f2e860c8c12880a71e5e1e843d188ad109e460c4898aca823b14441428ad88217042c4c58ac880b7038400685f100ae02ac1a5811d050a2b8c1cc875f00b62bba08ec05701562c52070c00d002e015c070811d083e02acb83842a823b02ac0c589ed04062134456811d0595062e589962d050a2b7a08ec2850f6a2b82070c05701562c5cb1680e082172af40888ada80af062c08e8539001a17c408581bf032a0dbc0dc851b068a244402b81ed24f2244c2b0846509ee31920dcd67b18a227cc63087b51929065600680ab193206541a58c9707321d7c02d8c70821700342f8818b023a14e41b588cf017a1eb493987b3109a22dc489810b0e1200b4986872f0d721ad431b81b90a360d9425987eb24f21e8c1a58f2f2502389424a82928373003431482530371042e4679273109a244c1b580ab0216146c46a878308ca1c6c6b6410b815614740858da080af14e402b41ed868a1c2429c884d109e22b4040818724f21cbc39680590e2a1ae435a85fb0d0221fa0c5c11d031608140f687bb001907b64f98c5e832b02ac4f98c628317003408e87bb2e4a233c3d988b7050a02ac42c411d83da04740f98195190627cc106800d0be20d3cb3d818b02c631220cac267032a06fa0f9c0ab041504760f6851d06ca07cc28e83650f0611ac46787ad0f4609dc3d988b70a720dac3978637017a4c342e986330d661c2493c8465021600342f886290d6a12cc3f5827b023a19843af8a371e5e4a047128293815216bc3e8411d817a4c3435988cf0f5a49e44ad811c84f736c44f9891f1a9509de0558d7313e653c46a68c19002e0e647e441f389ba099a0f6c555032f58b40bf411d919e49cc4269841023a35220c5c1bf032a3202095c34b0a360db428885370ac25194bf1884f0c7618dc35a87a324f222bc0b0928108ee02a434082c481c30a1457140c786de1c2429c851909ba11e44888f932a3e52249fc86b9016e04aa055c0c70156001c1a9801705261b0c12e40ab83da031c0c5825d0aa2065c359864b057a00342f880170446528c361851d0a66523c18c833703e61c1c31489ad199a2354426884f105a1e8c93c81611e7a138c13d80ab015219e42d780e112ba335423c853b01f619ec12fc4bf083a0f020f9c0c7031609743268551057a339a0f6c0c704be062c12e8551057a32d20c5c0c7001a062c0d281ed13e62b120f6c18b001a0694063825f1969062e06381bf050a031c12f851d157a0dac0858cac823b1474c2a8d88821b139403b85b481e714d426e84790b0a0f0c08e84c0805f14cc01740c78526062c00680170be21d1c1e296571c5a03cc42f974d021a031cb63811103e6244c46a81bd1ac5031e006818b01e617c428e8277084e077c21b81ed018d09de28e81f3308210dc6c541f3850a07ca086c18b078a0034716965710be5d343a38f7f0d66097c07983430c4617c428e893f02225b1c69c8b6d19e2043446a419589ba06520c5c00d031609da14dc7a30ab90a6662a851d304e260c1d680f7014e063a149c25f0edd0a3e1a1926f02c10a0646a8d8884ef0a3c13b828104be003400b824502220a4c6c488d503b60d741458d110e562e5a149c00d04ee088c140825f002e09141a2851b05260a5442787a324f2609c0b087170e2a03dc053860d0cf25a7c95383b5063257f43258592852b14cc28d88d5122615843018d68852727cc57b88d503b60d741458ad10e562a2a147c28104be003400b824502220d1428d82a51a9234fc23488d5109e21443d192791026609c0b081670e2e1c5407b80a71a6610cc306867907765a7c1d1816e84ef09dc140825f001a005c122828518f2044464083450a360a9423488d5109e21443d192791026609c0b081670e2e1c5407b80a701be31b4306867909c226f213bc25f18be097c140800d002e34fc12f824502223524299851b051e2b7c15288d5109a213c96b882d0f46059c699843304ed0a3e28d83650f06180c2194281801a097c00b8245054a0a041478285192a02946ce851d0d6610dc426884f10ae4b5c41687a30f025b143628db11a4a059cb808d83016a13844d040e1818a57f40fd84e501620382147c28113e62c4a140c25f1ab909de06088908497088c1a792bd065e092a133c5f10019097e3a783772e86003212cd5952bf633e212ac0bf0e76565210fc7030e024ec434c85ad043d02460488d4c84a7270c11f88f5010a259a0f0c7030e02535cb2f965d03c238340a94239acbe))))) (q (q (q (ReplayFast.packedGroup 6 0x1474133800d0062006402c8cb7199e11a4bec97a10c661af4145802e8067147400c800d04ce00c40558cb913e62b1c1bf8cd108d210dc426884f10a21e8c93c88132f9e49940538033015203dc317862919d64a8494083190cf2015c66b95cd2d3e33141d184e1077605ba02bd2791c4a4a042d78707105a00c405589b70a3a099c29980fb091a19ec04a853b0bfa0f040798765097e439c654403180b6006400680810062015c02d80c30a3a099c299800d002e03c408383631092076c319856108ca4152083c00d003200c402b80f10a3a099c2708223021a14ac083811115ae0dfc08581fe8223147448881fe821b003400c826709ba265c23890550c6619143248d39037a040c23489110b3a519456d8cf106b604c445340f184ce138426e800d003203c402489f3021a02c46818aed00220a2c5c1410d801a35c468997fb08e20de40989055037a229c11d40f1801a5ff40588d348187003402d80190102030c28e803104ce138400c800d044602ac078852b020e34dc4f98aef06fe35b4085c437109e1e8c93c88af12ee11fc23e83b50766139418841078a5614741338533020d03c6061851d0062099c27084dd001a005c02b8019015603c46a684711b1a415421b8649109e076cab98e1506ba5aecab18d14820f0eb40d8871a818700c413384e109ba003400b8057015636d46c380b1875a270c238808520aa45ec2084081869e616202dc05b00ae00c400c800d04ce0d3c29984e10a3a026406180812dae4a9c458884f23061584232871b006a2bac6808629016102066c181670f4202040bc8b12818700c413384dd001a006402b8db12dae05e457f409984ce14742708533001a005c00c80ab1f9236146e4871b254e1194c01405b8a3a016c02b834300620034133801709c202640618295109e215c3d196b90f02059c3f0843281870034314826709c200646ae8d8313e60eb423888f5023e083c0834099815636144c38dc880b700c402b80ab001a099c00b84dd2f0e3f246d8836303b60a0202bc05700b300642aa866f001900c6018805b00b20064055800d04ce005c111916f109a22b4061809906e6025c97c811c8133099c8b7851d109e1e8cc1380f724f2003400c85550132099c8b7884d115a030c8c1851d109e1e8c4c180a70a66003400c8cf706c616540ef872f0d66349478d80e18c661bfc91786f28187099c8b7884d115a49cc00680170156030c04b8d292aa20472061c51d04ce45bc42787a3304e03dc42b878124f2003400c855501860266940867928ce0264281847f02fe04340b540c3815635843628d28812f00642f8834f093245ba02cc059001a099c28e916f109e1e8c4c180a7122e006202cc0e100320de402d8031001a099c111851d22de213c02c80c3012e0d8c4f9859529120a2c3598633126604d413a92ad02162a3204bc03100b60034133916f109e030c070851d0f46609c07b8983014e006411183790c524a840bb824f031e0c64570962b2d75016602d80e104ce45bc28e801900b20d8c2ca81db29120a2c359863312662eaa02cc0e10062016c28e826722de213c3d1982701ee260c05388570f0249e400c800d0446042429b870906860de408880592502183433c86812d3e025c1da81b509ca5b84316411180b63572085c0c5072d0386018805b0a3a0064055800d04ce45bc42787a31306609c05380f7018635844f98629162e093c0c7801101f9030e00c851d0f46609c93c85552d724a0470a8679055208ac008817e80b70064006851d04ce45bc42787a3022100c600c80ab02561474018805b0a6e157c426884f10ae22b43d187810686099c4c196c52306029c13c800d00b25ae43068871257a33c202dc031025602ac133813b0186275a018c12b0a3a016c29b855f109e1e8cb6283430032003408580e106c600c4a4481db060e18ccb998b988217006400682230a3a14dc2af884f06f20d3c0bb92a702f22c02070c00d0256147402d85370abe213c3d18983014e099c25896c5068649e4384801905aa352c02c96b9250218342d7809702164a840088e1506325aec7af8443087611c44f4985b0be502c60aa837904460d3c95e8335016202bc14e84e50486009a02dc12b003202ac133813b01c2275c4f98b030516004402d413b803202ac0068267069e03848b784991b6904ae0958537003200341ab82230c6214742af884f0f460a3a061c3390a3a14cc061835d135d04ae133800d06ae1474299855f109e1e8c055839f137d04760bc82ca822318bc0538982818702ac0708d1480b702ac0708b9a80af003444d8018805f068c653401984ce015c0bc805b005e015c299801904ba00340618363009218a4088851d023a076c46a85611226119438d8c64823b1474006801900ae09746288c7b06f604c423484372f42213c359828b0f460be45a08983063204ea088c00d0032015c12e820506ae313c63c851d06f611a421b97a1109e1acc14587a31c0204ec4c140c3801a016c01780570032097462b851d086e18a4426884f115a1e8c8c198270532310c07b83dd09c20eec098811101863182088c0ab040a216202dc02f00ae006412e80ab18c631f4006851d086e213c42b87a30f02260cc1386c5014e03dc62986290262573463884e10776016c64c80c3ad72054c1e891be80b700640558205192d) (ReplayFast.packedGroup 6 0x1a0cb6287a124e655ac6ce41bf878e06fc10d89b91b62065c6c489e12bf5065e0cb821b82fa0f1a0cbc3c7032e06fe0bd88f6832f26e46738cd50cfe19ec28f833f135a0f1c144828517a630f40cb838d194a33a4ae9891911ae52fc71285d3037d065e4dc8ce7078e05ec47b89d9071a33a4b9a828b08b1065609c86e1053e4f5c0ca40c986860cf416540138192065c162801304c2025c144962d058a005a063d3d9087611c42259346802758b416283150c4a14bc1898013089e008c063835704a6082c12182cb05220d0c384821b24b10c4eb16811e858b0b14b1682e393da047a0cbc19701910b1631287512dfa14fc4784271856a09fc1cc426781e209fc04b414385c640fa052c471011637aa026c38304460294325804d04e103262358031019205e4079c2eb01e60a141ca40f380460bac07980c9058a024c0a1820306925c7c11182670a820ce40f7804908ae1acc189813d0b250326107817f0ebe0cbc1ca839101921c0410186b308d10e4619780230ebe1c049d881e1110e0d9eb1e8830865f1d7c1a4836700460e442df80c30ebe008c1c882030a8a16fc15b87030e024ec4359821f065e5dac9bd846d8cba1e8431988ad0e61087e3af821e88d70a04018846d08d61d7c1b99743050e0ada236c28105060e52235c28b05d504ee165828905c1030612980c1048504ae09d812a88d359bc133443782f2252c00b894b086e1cac145810c886f016409d44358a5610ce0118448885710ac21a8433086e3f82232c4591755116e2c587ec88b32e5c3418b5288af18cc3258203111e099a228c5d70f2d113e227824306da082a227c36306be07ca012c02501d9107613f841c889b1c243838202831312440c4444985960cd4b9082ea888301149f9443f95be1afc62f4437886a0fa47f74435885610cc1ff83e71fc510ce201840111f910ae46597af080a0fbc9084427921a471a210c4b5096e44e220fd18d03d606d2196c4850d4d07be1b195ea825f21840978d5482ab4abc18e850902aa0dcc0398069256a20a43b0821703de122c13d82952cb20052164c32d00060b2220ec2830531106e02d86cf0d9510561a79618880f0dcc1a7838f07ef1d7c1774315862a0ed601183b4862b005c011831502fe004406342f3a67a0aca163c139095e0b1c17996d483130fe495d87fc800f001c0c44315800e0c521f2c0070fc50f5600387c2878f001c49543c3800e242a1e0c0072d6d0efe0039758876f001cb8543b5800e5c3a1d1c00715e90e86003915e873f001c5de4399800e2aca1cac00719210e4e00384e68713001c2754387800e13b21b5c00718990d960038ca286b3001c67f4357800e33ca1a6c0071a3d0d260038d20868b001c6914341800e35ba19dc00715f90cde0038d0e866b001c6a34333800e31fa198c0071b550cbe0038dac8653001c6ba4313800e36e2188c0071b750c2e0038ae8860b001c56742f5800e2b0a177c00716190bae0038d5885cf001c69842e1800e2f4216bc00719a50b2e0038cb2858b001c67142bd800e339215dc00717c50ade0038c24856b001c54f42b3800e302a154c00717e50a9e0038c12853b001c5a8429b800e2cf214cc00716510a560038a888527001c5b0428f800e2dc2140c007174d09ee0038ba884f3001c5ca4277800e2dfa13ac00708d9099e0038d9884bb001c6834253800e34f2128c0071715090e0038c5c847f001c665422b800e365a107c007161d08360038d7e8417001c6ad4205800e2c42101c0071b8d07fe0038dc483e7001c64941ed800e309a0efc0071b0107760038d6683b7001c63541cd800e2ffa0dfc5fb105d06e610081f5229106d68d5918103ce476a0d8c0692b1d068e2b98418832b1aac33b418b86c621da0c3c74d22ed05de3878711020505be11d89a682d7001c6e38d2319ca24bc6d741678cf21c0a0a4c5910469050e003961c8277001cac541358e3e050c09a882b07ee47da09ac4032fa9015e00380568257001cacf411f800e564a08ec92501ba03947d54107800e041c6984111800e35f2086c0071749042e0039578820f0a1463540f3800e0bba078c007191d031e003957a81871c0ca6b93b1114902ae3678304813319cc32486ea812f001c61140938e8e0e42040c1bd0725016eb9981c92e9a08ea02cc64b07020724138822912c1015eaea801680670724b794031800e370a017c8790e29009600382851965008e00380928043001c67040198106546200bc0071aad00366cd8007803200340038745001a001c00c80210edd00360188019001a099c00b889b069e61640118179004a025cb6b811f12b900960188ce68047005c00c800d069e616444d8031015633ac04c8096802f0064006801704ce00c4019802f00460dfc012828b00ae119423488451696022c42d922f25c6105a02bc36306961c2428e85332fb25e842b085d30d7a1ad4426884f10ae061c93c87812502389443885af0bf60c2a012c00d0032099c011837f069614742998031195a10dc426884f115a20b43d192791c2a4a9c8c1815f25020c6464d80f70cf2004409896bb05f212ac35983c7195d008e1a5851d04ce14cc00680310032015c1b189f3051629f401188b1116e1e8c3f880248047460c01197531575015e133800d0062006412b8abd039a031c232846b195e1c6c655402f8066)) (q (ReplayFast.packedGroup 6 0x9c014817102da03149719171098e51ea014c0511c7e17a403093d90812077c023807b004e028400e934f00520b0413480ce8053011c0a984c91d79007600180511c7e4f641d685c50bd20184204802903be059402381a10196007405080a3022604f431488cc827b102402385e900f607f409e84cd02a504f621c8515073a149c1a7961f02fd032e2f480610812011c03d802703fa032c066813d04d607242cf846302d107f62048ebd008d077e0288e3f0bd201ec2e2800303be026c013959103fa50643b592e283fb120c242821b0d75078e2f4807b11d5077e01485e900c24f64204979f07ba078c03d81fd01b603940ef908883fb00a42f4806127b21024bcf81e300f607f411383dd03bd07f601485e900c24f64204979f07ba078c03d80dd1f62077e2fc8869261252141c441dd81ba3e9a09ac135083200b20edc43b1d7a09ba0eac3bb005902ae27f875d024e581c055823c83a730ac35e8be4835f18840d781c4839b45ec32f41af82ee5d7a0d2c08b020d064e0d781c482d305ec0bc83b482cb3e7c07280df202505561bf92ad30b6093a07ec0fd049d04de1aa811b8eae1c92088c281051e062c13d4107882e10ac01640e78a56148c1a587a324f222bc0b08e250a161db2016c0e7026e0b9c01682d11a6d00b609b80e7020e046c33c802d026e039c17381111a560dd4281854b28ce055407b92528237039c09b811b020f041c69a414d88e61894296411b826e039c94088a124e6053408d402d826e039c173802d02f62b5a0a6c0e7026e05ec173402d822204dc073802d1a5e039c09b818105cd00b609b80e702ca00b43d6811b82aa34aa016c13701ce34b408d802d0a421e8ca6e8beb0222039c09b87a313d20d4c14b82e729664ef469a411b88f2151409b80e70a421c2435e955102361cd43d687af0fd61dec26284551a5504de0be8137015a05343d687a31e5e58b4106414d82fa05a413b8179061605340ef81dd2b2a4cf4016805903b505360be8179029a0c2a0b4c17d050e04da0aac0e7110a2b5a09bc05b0399039e09b82d101cd04de09b8155032605a4073828917f62a5c05f888525c21eb4319927908e63894306865e8327041c0b48289180505a6088878b01cd05560bd80e78512039c106810782020442073c0e706ba0d8c1af8361005a077c0ed84370615039e08881cd01ce00b408389ab0651041e1e18111039a039c01683850bb6077c29e971d0e5a1cbc359863302aa19e410e8307020e24cc13b415587865c7439686b30dfe0442073c111070a039c1228155034a041a0aac3c30092077a073c3c3125e0d0418081110a46039c23d81df0b420cac07b82de829b22140ee411182aa34cc19e81691b0a04440a68aeb050a31b40e98c0128ea18a46c185231ad2064c44280a70f5a49cc87587f305ca33020e9c155051234ca0c9c1691b0a2bac0b09403110905a6168811082ab05f4088414d82f6044209bc1df02f6361409b8d3715de05340ef81010eba361c2938f1f0a0a35b4afd87ad0f463cbcaa580a70f2a30120a6c47303bd04de0be81de824f13ecc1d40e98a8e03a2080c71302021a5400941018202184c30f8751046904063a8865d024e1d443328713026e004cb8b861f0c2607f431387510df6040408f4137826e1d440a6871d0e0505363a88529029a1c0209bc1270ea21992093c713024e11cc009412788e65c5c9b782e302031a4c4b4402d805a33b40be8358805b049c5658101005a3412093c17b06b104061ac8285071a3112016ccfb005a31141ac83632ad61eb493987f305122f6ca3a8d030ad24a9cb5c8353193903b693f885308461272019c3790065016e0768127020204dc02d80ed0ebe0a0c078412781da1d3c093815501da05e41b883f72cb207541118371069e105412580af03a505560aa80ec80b705e4080805b04f6008c076829502d200b43af822a82d30a6c11196d72d660a0202dc0ed00b605560aa80ed0ebe049c0bc82ef005a08aa0aac75f01e1049e076875f03fd016e1a7822302d23e2c0aa812700b505a6076813782f2101c009875f2dae07fa080c74f01db0d3c0768101061e04dc078410181da0d3c9fe801302f20c4cc2c974303e60e641ad85450e021acc31489d3014e11b479740ed869e4ff40098179020203b41828169068903b61418179069e4ff4080801301da07fc1778169ab02064cba140ed82025d0c076816883271eb44af8f1a82d305e40808169052a09ecb69966e81db0d3c9fe83a304ae004c291834b02f203b41028193062255443d687010e0649e49d886790e3258f4306865c8327004c11c837d0c2e274c00680a711e655aa076c34f27fa03b429582c482d30a0c128410186ee5d0a076c34f27fa004c0bc80230326040401082f530b25d0c0b480ec832705e41a793fd00260cc419d98592e860ccc0b4c3230c521fe2080c34f27fa004c1a581792d8a05a408086830f421e9430692730fb60cbcc2c960b03260ae414883052b020daa197d6c50f4249cc1779581062716fc07842c580260db438096c7058a4ec41b342c58d660c9423d84630b46274c0538f2f0f42197445686330c0e14c4398429f86a24ff20b4d6c525521ec208ac31b06320dcc2a2836f24e622b40b48e2f022a02d417c963b23bd09863ab83bc843701d48bd41bf8436065c4dc8361037e) (q (ReplayFast.packedGroup 6 0x1c0c03982050cf20c14948829106d202c203fc03300b6001c12b827104fe0bcc3d6827f0066016c01182e1000e095c20e87a32d8a0a9cb1682b71e5e029c245807f02a6021c04b80a500b61d7c380870303c24ff411986d90db61b5418f818f0aa603b203fc05b012e1d7c0a788e9042d01ce20d81290e05013615b827f050e01341ca40578eb20a7a026c1a9041e080ca6582808063016c04b80310036001c13f80f10032552c3d09273069a55441774019821a016400c400d801a0912024c1bf11ed0096012804916e651d408c4049804a0a2c1438041a8ea2fd2019c00702fd00be1c6979a804b119414589b8804308a411180b2803300cca6880992769005e00b823d041a482200bd24d043647fa003c17b02f2005c003811f02160064b2b83c510be5d3200cc017000e113c08f810b2e3e0084142820b0c520304129863f0a820094098837b003200bc08b80a50212091413b862d03aa0f6c06583190efa59c417c402f820210ca012c017000e042c12980c102020bac011802506ae00bc1228117086500be88888b1116a1e8c3be96c51e5e0cd407180a503aa032a010c007089e047c0858023004a005c0808243072a07ccb8e97210666090c08b82452e560124a53872f06d61acc31980910dfe167c0e885f4802f001c0788179050a005a003c17b000d00465b186bd17590036097828903a5001e0bc8007001a015c0bc8011002e008c0bc8013005e0d340268020805f1c4c18a8023002e0d3411581ff00420d8c10e80490a825c7439683c72e1a0912006c10d000f05e4011837f020238b4020828b000e04ac13d829d05020d8cb8e972104a209e42a094a70e5e1acc31992ad25d201cc062816903f60f0408840079c5a010400883b7020205e4079885b0512008c064837f005e045c052824501864c0c03f81ed001a001c291862904ee07548df91bd238223bc32b81df014e05547e6407f8a560edcb95809505c201fc1b24095ae3a0124a53872f05761acc070402f820205e400880f30082008c716816b0a460a24064802f02765c84153402f8046004408080f3015238b4226837f2e3e48bc01786790dfe031cb9580950289031e314971f00220dfc2a78133268e06b4241895109a6022c0638216805f0dfcaf6802f01ee09140999347035a5c24241895081530d94b908336812b5cac12283b700461acc37a94a703de199c45888b32e3a08fc3d19279092a1dec16b97cf2c8e03ec07f867f091a025449080a904bd05160af95ed0f4219e445689fc8187030c91782be808304040bc80230892008c0bc8041059600441ab82911c5a082c1b4810105d6148c21a844d01920dfc08b824500fe0aa46eb80b1846e06ca03fc523245e460c01788b10cf2051437f86710de901060bc8253051e04040118435089205e409586290446008c1bf8117016209140d081d500fe063409881f7040e3f8c8e6808d088200fcb13804083ef088c7e691cd011a390ca37418d84460f047e691cd2cce07dc3b9411180260404011811107ca0a3c149829d014e20840c6862904f25aec0c7423f847e0974180825282230f04088410d821a0a2c143801700b6025a1a7d36d1079017e22985d700be098c93043498f3e0b8a1a1c54726310d06093819a867b173c19dc2e325ea0b1219cc55904e9079646181e5237e12f48eb41e5896e109a029c1e500a50cc623a8260865f50748a78a0b25a10cae21280b286471c0c38083230cc504b6322812c86530ca41958ada86530cec144828515362abc194838d16050cae0be833a86530ceca3a8b0106c60ca4458971d24ba2b02194c33b08e618a457885412c221cba191c66b0d3d0c4e23a833d05160a245c68b2b2bf651d43d68bab24f2148c94084f724ba06fa0f2c1e50b664952188c15902ae227a187c4fb135244ec0cd430b86160c3c8f9820d24710c3e11381fd23f90c2e91091eb019a4852183d207019a492a0f2c4b7096a44f20e1c1c30df20724066919303ca4572173c3dd0bdd0b961ee839285c70f741c442df87ba0ea216ec3dd074d0b261ee8386858b0f741e442c187ba17e213ac3dd04e900b61fd802c85730ff401642a187f200b203fc07f005909de233802c84d70fd40164269880200b2132c4df005909661f8802c84970fbc016423d87da00b211cc3eb005908d61f4802c844f0f9c016421b87c600b2106c3e1005907f61ef802c83bf101401641db880600b20e4c3ff005905262c381488287221412c40a18e8e050a03dc0a100f5068697f81da82e31d7c32e405f80be114209bc137004505b618f82c882d30e5c04841458a4622ba0a1c3810da104f60bb8900825b05dc2474113a7c204d2066c3f30059032e23084f308b902f605e80cb20920b6c83840cb85ba050a05ecf0d20c5028e4258245298a006a04ec47b08be4f5c096809c8143108489584bd2499014e91892212246135c25c824500a6006a03dd11f243612e4915406180c2051453d4061817a02fc59c4051919a54d422284d508460a82014c4c9099a10e200ec0030b8a014471f85e900c24f6420481df008e01ec00e934f0046149c0f180290a2a4b8c2118425260e040c01380cd02e205b44e28265058100a600193d9081217a403081df003a4d3c011852703c6011c285802913a23af2014c01d269e01442f4806127b210240ef804700f6) (ReplayFast.packedGroup 6 0x1454258847500a64d64243849d082101de009801708ea028401987a7024e03a4122807d009a0214044809102a24b8c01080532d260c8418b80f5004e01dcb18811b29b21aaa03ec013002e11d407487a70066001c04d977727024c9c05988e5037a01a403e89c31ba50286009875d0e01025e019938100d2028203ec5090ad6196c136812c80f71d74080838d0f6e1c843d387490c8a0afc9d884130bea5daa03cd78d017e069c5b5828717d901360268047014e01e406e8013000e005c03d875d0e9202940234079af3e041c0268fb11002025c2e880a9023a3eb40e482c110c60344a14807d00f221a49848135008e0b8c258843d039902a608e804d040e3ec204bcfa901ba3f1203ec1dd1f690136009809700fa011c06d80e5009a028416885271cae38643b0856b014a026409a9419085e0ebc08390890cbe08242f08645047604f433686750cee422c0088244814b10f409a40a18eba24b421e8748812f01f405d40918066005c0038085270202440a78151012d0266700828b0506317a04bc0dd002e024c837906d207e40c424983a10592419c41a840b26ba41a42e787668127005c0428019000e5e24049828b03f2081c67a9057208e282cb48865e8127004c1898b728123001c019807d014e006403dc07b051634fc67a825515bd01ee5b18b8d04aa2a2a019c0070026006400b847501220b443aa803300f65e340498b6b16ea2c7cace814281270a2411081a7165e2cb42a185231656246441f4091850e0a2c00380130032005c23a82d1006601ecbc68bf917b22fd40c087b703b2091203dc62901fa4e92019c013000e5e6c0678629008e01dc9d2824f119a02140a78151113e5aec32a80f480632314191401ba0fe12dc821401780ae00cc00980170036011c083889d0cc6197c3ae87570e9a1834018807b01ca3e8c0e48fa480f740847d081df204500c600c800701c6037c16c81652f122eac5b18b73175a0cfcae98e248037015c019800700f601bc046804500364a6401880e320ee1cdc150908880f7015c019800700f64a64039407b81ba035c8108023a03608f4811401b81ba035c00d401780ae00cc00c80131002041cb24806d2ae2178c2f3808d071a198c022875d029e0414122807b03ca008c10380e30022005c90b407f9fe60a847ee405788e6004a019c01308e600cc003938100ea041c01f96088067029c0098019000e00cc01f9839011a01b4037806b08e601fc06e8057071a075ca3a80910516024c04a875d057d025669f80bf15bd024e1c685470302050478f4091812202fc5b58b5d17222e3c0c592df1e5d02465408a7f151e2a340c597890eba467a03fc06f00e701cc03f9089044e420a03fc1c9047a41fa039d087210208d4847405b80b641e4840821b211d016e02d90750542420a02dc20d047a41ea02ccff11fe608f47f240338066037406d80130032001c02b805b0016005401081d708e618a43828def00b20f4c400826f062e093409a9097085e0d0a02dc0570ee20166239810680af0184145857e8067004c01980e508e6013684381df211100ce0098faf08e63eb40e48fb080633fe47fe82a11ffd008e011901904364072011c23d0542405200dd01720460a84810401982fa004e0118257012200cc00c8013003603dc1a5804d0062004c79e87a106e61d3c0ff830d069900c6019801900460134009801b01ee3cf412b80910e264ad40a5831b0152211c018404d8046095c04880190026006c07b803300b61d7cc2c80930636028479e80950f420aec93995950565008e01180190066016c133875f03c2107414d8287073d0066026827f0066008c048801900ae0164a6581ff0ebe01ca02cc04d04fe026407840578bb601640784019809a09fc04882870066015c00d829b0502552c3d0807f04f61e3c2ed814b00310136019800700ae006c07b805b056a0adc79e87a124e60bcc1cf804d00fe07b42ed809680ff04540b1810c809b016ca65805903d9006e019804d00b6025c019804d014a01fc009834b012202b4aa5801b0f421d3cade823703fe0a341a6401b8066013403f80a500261c4c0788373071e0c6c048954b0f4249cc054878f003655441a640a98f4200cc1b992f903fd0296026807f012203c405294cb00b207fa052c10d009b01fc04880230066016c00381010ebe02942ed8163009a0c6418d809900e6052470980a905c207b408a87a11e5e5b1405382a704660424498818f03560ecc214816e81530a1caa5827b022a1e8204cc5db012200cc1b881630632551c07c80070202016c026875f073e07cc380836f0d66059c04c40a580661d7c011807f00b602941cf828703c20a6a052c01300661d7c03f80910046016cc2c831b0126028404a82e1057607b414c829106060ba441083d5054e11eca33825b045a4b9c344823b0862197204ac523077e1c1c0118287015a552c1f2827b0f4606cc05282370d665b3c948409380660dcc02d875f0046024c3818701018619e43598094814b151445887ad0e6205d47174095877e004c38380230a46025415e81ed068a02b414880b12521025601185450132025406b8e2f043e1eb415387a32d8a0b8204ac0951e5d0266056954b012b4a443d0860d115a58e40b84091804600cc02d8007056a0e6417a8287052a06a410787070a4602b4177875f0126)))) (q (q (ReplayFast.packedGroup 6 0x64402d411b8052053c00c860d01fe01142de80e700aa0204a4d84d9085a022c26b81af0dd20032040c149128e046a014c0ff026a058c0838081005211ec01a84388053526c22080350051058e09a85bd0c1a03fcb4c817700aa064a00ec01d042d011ebbb804681cb058c0b3822701c9059e8d8820d237905960b28167246e08f49094167839208d490f4165a492489c113923e82c746fc8e481fd2365055606391ef23c608d48fb40c7818e483c10d9232818f07f4135921a8027031c00940bb8176004a058c0b1002501e603c8012804b0094009414d88de004a04bc09700250526c1e8012828b0d0400940418082004a0a1c3310025014e02980128277066c009413383c6004a098c181002504be9688012825b453c0094127824e004a095c261002503a607480128253224c009411f8d9a004a08ec7210025046e4b9801282330dd4009411785a2004a08ac755002504461d58012821b60c4009410b9e3e004a080d475002503fe2a3801281fb1d3400940fb8ec2004a07cc575002503d62b9801281e715c400940f18ade004a076c56b0025039e293801281cb03348d7402d802615cc01640e1802614944c840dfa616598a06dc1b12701016602c801281a75aec09a40c78a5205ca05dc483033502c603b8411098e15c43ae85470a2a000c0634079827201c403c875702fa061c058875d096201c409c84d705f6385c4a486ab0a8e01dc26a848306f212840a9840b02f6012405d80c909020f34069865f03f2081c12094bd2301034e03885470272135424182fb09ae05ec25882d51c2e412c1bc894909421aac0a9840b0092031405d80c9040e44dc871924b00ba032e075834881932d4c5d59721172d031e2b880770eae10440d185c7282e05440b686aa80f302242208078818b425483e9091031240e205dd1b923b647540c490c2816301c4045821700e202a43b18077011601e4083801d803a0862054c75d0025026e04d81b9036901fe92091f3054248e2038c013015a15cc038402d80fe00b436682b9249d00b60ef802d241501fe03f8ff080e301c400985470a4e15d2038c0a900e2041a055c4650eae004a038c139015201c44d580b1010e020c009817b061e60f40cd80ab02a205f428584830176009a061c27719990306249930481771d5c05d8049242a48e411e9240817702ec06081fd046a47dc92591cf21b2526c4dc82af088a02bc13b8289179503068df90cd24420abc0cb40bb8392089c02492288163004c09c80a900e226ac0bd983d033602ac0be80b100da023422080ba8163136c05880bb804a0c2a058d299008a5aec039808d2936233400a892700c20de42b240a982720f4409c93d905f61ba426584c705a6020409a80352832011a038c139015a00d400985470ae601c44b9941f0dd244ec980800b026a03b4040c08101523d640ef8dee815309a40e48df8810302046f94071815a004c3ab80ad002615cc2a38035135604e435597990162054485580a90336135c18e850b0902049403887f6816302b400985730272054c9f68134815b004c2a38f1e81570544a4f82cf062e616cbe340a9852e02a409c953b27d215cc163985b05f60984aeb40a98a8e04e4087941f07a254ea052c1c503a22302050c6ab2441026e20f915281334c2c17340978a4e3aea049c2db226502469c09307088d02067a981db1ecd01e62b9813480b3041c2b9805900f2092c12c924e80f74a04712954b12fd01e67f2922d03be488a03bc475002501c624e97aa805f04ac03a8079005e06045fa402f825601d403880072f1a00bc03b407980ea01c4003978d025600bc03c8077850e2ddc1b7954b00ee1e8203cc07500e2001cbc6812b005e2fe403c847317da221407387ac80f304ac03a8071048a5e6c0068bf50eba2fbc389847301562f1c0408265044901de939956b16d501d60388289025600bc1458b2f067e001cbc6979b001a235c29186b316565b6445087150eba5b3a038c07105120a2c5968101165501c6038812b2f3601dc1438b6d00ea2dd203bc07102565e6c5fb8bef00eb1d5c0a64071800e5e34095802f00e20a1c5fc8bf717da22143d687a32d8a04dc5e34071800e5e34095802f163e2ddc3948b6a80d303f4221401b8036421a019c03301ba0136069881f097212d488d4033812200cc25c84bd210100ce77e9040801b001c01980cf00260e340198013000e005c04b804d0066003400980170dde151c034800700f101a6377806900e201d42db815c809b004c23a80168067004c00b8475002600ccbcd88b9013100ce00b804d011202141888033001a004c010838d00f65a4c37780ef0642151c03b82730bbe1914293807d065604f203ec089010a073a03bcfbd0209003603b800d000e01c403cd381006501de00b801308ea00340a7804c801b028404c8017002611d40198007001a4e040348075020d0036009838d002e11d40508033000e0134042808900ee02cc03c809f065e01f4122809b001a02468429093096e412203ec085002611d408280bd012641345b14077802e004c23a804d010a022403b82450a8e1354241862c80ef005c0098475009a0214019808900425a4c19080a1012201dc3ab84b10ad615c40a8809b00a601f407a9487037a0cb203ec089010a009c04f807c813720048bd827280fb0c440429693064e) (q (ReplayFast.packedGroup 6 0xce416e405f80c200a4012805d000a0544024814f000e12c4038929900fa09ac847924923420204063913b2f5a02b4923890900bd0206131845304e6311a03ed19b246e4354892899d210e018c2eb80eb04c64ebc091406180c2009402e800502a2001c93b807f005200140a780ff016a020401f804301ce04b43fb88bf0a26538c03e84d2810302d406e873680ff417c8369035210e423c01d85d103ea1662030c029084a04b2012c15100fe01240a7806d0f7201c409f8311113e009497885e300c200a4322866500f21b84081842501610186024814f0f7201dc038402582a2053c02487b9027e01c444f808f06220b5402e80050962009486d91d3225e020420684d7243e179c0328060804b053c02487b9004a01c42068080804b053c02487b902a204fc038889f06220b54036805d000a01fc00c84b109ae04ecc0b96690bce0bc4176850d004a021c8df90bf00ca175404ec0eb005f4f141624025845200bca0a82f7004a1aac89840878452023c036808700ca00bca0a82f7004a0282043c2d500c2104407a90de80c300ec07581230f324eb43c88769101a1cfc2c08183058a4584327922080bb0014024814f02a212c48d99115219203ac043809d0f7201c402e91e300c201948fd81230baa4eb440682c480c30274024904b00c101760a78049013a1ee4038805d081a412c040409d829e012400291b3010e0544864911501d612c48c8806302461e743e5819e810f445416a82db0f72464202ec0051e320544864814f222a46cc78a804909620174078840d00e25eb4072880122b6505c8c881e7289647fa02ec061029e001488a907900ba46cc0248151005247bc04380d92031021e8fd91f900de432488a84b1007e010c04691f70b4e172c04391ff098e066404e8e4f2321027670b880105e204fc1844087818a2222030c14f000a445483c805d1e32054486491b31e2a01242588087007e018401491f900860274037808d23ee169c04f807d23fe22242e680c58f3a02ce43582e6813f03cc900407d829e00fc0378151098e0664024808d0bc203fc07c94170c0e1ccc04f8651033a01f4190826e813b00a40a787f70275021e002901901b247bc030c005023d00f60fa8e20800b01240028071002d00160028049029e054400384b101121034014803d010e018485e809d01ba40c204ed0bd01b6038c8024087807a001420680072362021c83380db01c64042043c03d000a46d42068029236e169c0a890b9029e441c075804909620174171834910760b54435880105ce17448c2403d829e0544258803d010e027488b80eb0166464c16d8063069102ce2588151029e00142068029007a021c024809d222e03ac037810505aa02cc83d805d069102ce206904b0cbd021e04390ca807b001401e809d8962021e171883b10d6081c16040438166027c096403d8962053c0248089081a00a4030815121c2010c857969b007a201c3bb812080870544258814f00920224206802900c2435c870804321c6428c188806f0b86021a021c0430e79021e87085b1079a12c442a90b505b6018c1718837106a4b34a1a940b05b90186248818900760b9441b92cd0f220b7c2d285b90b6244d4066917e800b01240a7815109620184044841101ea021c04e80c50922062401d82e5106e4b343c882df0b4a16e4002911f22c60336066945a800b00ec24882e5106e4b3416f85b90b4a15dc41a935d0f220624162800500ca516487a80cd854a06da062d0e509620b8c41d886b21a6081ca97409d80c2104407a920b00c2104407a84b105c620d49ae91ed029e12c42e782c500ca4462043c061082203d40a884b123ba43140c491ba80c3021c07a805b80c2072402d406180c2089c06691e480c301848f84087829e04ec27d80ff01f2031406b82a12459012604580710106021c0a780ff0232045c02b809d009251142c3930102b90126014808b029e03fc3fb804909a503a619480bf198d0396285804881af086c106924e818b47b408f823d241502b68d9826b239d027600c8002810300a432f4061841a484202dc155047a0a848f04043a5720b8a001c00300fe054409a40038006053c040400380b6128c23d804301fe054c267806100060272030c05b0432128c0a981390019016e23d8043005204440868151029a01c400e800c80ab039c0ac929e809303fc89d8e54808704ec0a78106805756f471280d7126900a60218029023604ac072805b082202b4310865301e6022c044860d00aa054403f8177005651ac02481030c0a505c03c9649124e0322024c15100fe1aac042808b000e03fc2588481032a1454b249307124e01241398061018900ae07e808b0112054403f80ff0056120472a86e101d100ae03f81e90d4e00aa074c1250dda0b3c33982472bad039605487030b7600c203fc47b25cd016e014814f01fe016c17f80f880b7010c014814f01fe01c407e90ab02b9010e08d8029029e05440958007003203fca72807100864f5ca7180e909ae02a407e85e92f32016c03f80492bea04bca4c87c1017b10fc0c880bd17ca09f4627407f80fe0c1c0e4826b23f9016ebd681c3059e0322021c11b29ca01c4014814f02a204ac003801901fe1b5c2f286e3027605240a280e50a165e641858049059e010c0b196092f120504117805a82c7001c09794990f82) (ReplayFast.packedGroup 6 0x53c0248005004a052426b813b017614342878481002e007c0008009081e227c014802f006e45848ca8723219a1ee4b3482f100720b54c0b822907ae5d2c9104037809200140a780250292002420780bb113e00a40178001003e005c09d84810a1e143426b8151096200dc3dc966905e20b54c0b82292e960b3c01d90a90182459a01dc03b219e48a4155805e80771404100805d21a100de8cb90b122824b7498882e2805f507405780968013000400f8017000a053c0248025029201140a88071212e49fc3dc9141233243fc8ca9197216208042bc4001803e005c002814f009200940a4804502a2001c2588001005e0024b04909724fe0b3c01b823d20c2451c8d582ab092603a201bd1012342417c8a280eb030600e415592dd04021efc01b8a7c801312c40a8814f000a01240128017003e0004017800909ae103c01481450076468c88091a10b4e01942e782c5101e02ca01dc03b233a440c01e85770afa17548d4939123560b8c1578493111500f602187668077173c171883510764d7443582c500ca44142d382e6805f42cc84e90b500ca0cf411e40098002007c00b814f00920014012813b090213ec0a480bb09ae054425882d500e212bc26d86e9081e227c0148145011e00bc9f4974f007a002485a90a7216e0804055402f8b8a507405780508013136c16a93e92e9e00242e78501005e43a2000c01f029e0124002802502761204287850d09ae052405d804502a212c430e806d0f7259a4178808d004e0b54c0b8229011e5d2c167803d00c2173c171883526ba0b14000806500c6140487c85a90075018e84d83d721490186258800921c642bc1568143032d002600490f500ca032a004c2ab001244dc02fc49319a900f601e912b21b245e4004c06501d6002201ec03d215a4374100805d855a2d4a01ec5cf005e43cc898803907ad00be032809c803f005c002814f009200940a884b1003e00f48c490bf221646fc8e787b901d601942e782d5005d00f60a78049000a009405d801f113e023c00b813b0a1e135c0a884b1007a47048c590c1221a18743dc80eb00ca454416a8009a856060c01c8008807b053c0248005004a02ec00f889f002e04ec240850f0a1a135c0a48151007a461c85d861d0f7259a4178914b302e08a4ba582cf238a124c1588cd4807b053c0248005004a007c20780290176227c00b813b0a1e142c27d84d7007a59a42f380ff075e04f432283a4807b12c487e80650679007e00b8005029e012401280710f7246248c3823d2315005e00b801f007a0174113823d0252477202ec01f002e12c42ee8067067500f600f85dd00ce005c258833b0079010e406930905c500f600f8017000a053c0248025029201140a88007096201c411e9609212e49fc167803d214643d489b82ab03ce613a01ec2cf03760b6c01e81e701360e2c857403d85b6388453f8b5d017e40da00fc017000a053c0248025029201140a880070962007c01e80712c12425c93f82cf0086017486791632452079c2bc405d85b607d44368a7f16ba02fc8194043a13e447c877912303ea614201ec01f002e00140a78049004a0544258840f005200f488f91210ba207d42d380df05c500f6258806305b600f406590ce807b45a41a782e2803f005c0a78049000a009426b8149008a054425890bb221247042e8801f081e00a40a291c30b4e00ec8e285c10dee050c969403b89260264172401fa12e49fc8a591c503d615e200bc049000a00940a78151002e007c8df4025808a01bc205808c803f011407f84b1003e02340a3806f24fe4474866921b265e488200fc40b0e46447415190cc802f00140228049029e054425880670bba005c885912b03ea007c20782c50052203c896886b0b4e598a00fd12b0772052484b927f046a007c167912516a603d43814017800a053c1dc81490bba019c0dd80450092054400384b1002e0b6c01282c5079601c4b0490970076388401e81e722f100ee0e59035017e29fa012c2db0376203440893ad26da048c3c480eb0395005e00285dd00ce12c48e78017081e0b14014880f23a221ac2d381f12cc5005e8e78235239203d48ec40058092017c16a8017004a017c02180f500ba00140a781510962103405d889f011e00ec88e82db237d00ee0c280670bba0b144058093217e442c01d80eb0ed1009602180f5004a00148d3405f808603d40128005234e010c07a8005029e44cc0c2804301ea017400281510092001c258806300c201c486f80eb00be048c3ce87cb00fe4a6456680b700f901fe94c80b900fb41b48b4908e80c3018c0c2804300ba00140a781510962103405d889f011e017c85f90cd21b2177416293e722d1017e01d82488087009402e8005029e0544258802900be010c91a919b21aa44944ce807e8087017c04480610052009402e8005029e05442588081008601f486d912f24a201fe03185b1010d01f60038151029e001402e80250052018402f80890102010c2eb807f2142442c896807d007616c422982dd208a1ffc06780d12256095c0fa81c080ff001c0a8800500ba0094014806100be0224040804300c6021404f80e7012201fa04fc5d704c6114c0e3882504e9021e01d80eb28720b72021d0b32346469401d85b105ba200c439942d0462010c22140818092006416a800c80fb4284896803b0b62))) (q (ReplayFast.packedGroup 5 0xc00093e10039000e00581070006053c00080150489000e0088107008a045c000845b288a001408380830006045c00086ef021206ac3148615002210b402283b301ce23fc01a801730b65c8c08782970072040c2ef866300360b340a784da803703b424e4017800a045c00080172c4251542f38210802f001408380830006045c00086ef021206ac31480a502a200e200ac0e30099002e00180170046089c0e4901e800b00040028113001e00160058005000209140018117022a001c00a80452c12023403580730036054401986b308b6511401c86eb0bbe05942298b8f150a2dac46b8b9080370114b048073011a01b4493887b0c5201a40c84015820e002e002800107b2009400a96af212e5aec087800a802b09dc5c6400b9fea054a002c001048a004400a800124be045c001802500020f6498183d31fea210c005858702a65114087849f01c2001406a4015800209140088117000e041c022814f02a25824046804d003601b422d944500721bac2ef8273032100460008113001d001610a96af05f60042001c003004e003c073800700525264039803f087a007c21783b3000a00540c880210cca197c3e291cd01da08ec192847d2831001600783b311fe02340a88073000e00b40c880050cca03b49ac402d80e6519c23e8191000b1f0400240298002000c00780e7087a028c013803f003e49fca2290970b16161c08b86eb029e054402680530faa0b3c0f282ad0185009e0018106803f000c017803b001d000e00089750c5200049bc865e800303fc0138071005a015c08580fb0002000c84b80290096511402c8587003e0032014c043005a009c02b80ff021603ec00190970052093a021c02701ce015c0038029026200b407f8001021603ec0018043022e3aec466804700e203fca2288e101de1352021c04b002a51149448058805b009c000802d000204d201ec34b017e147c383836f110a4b843d686390c6a1e8c93c84950e2a19ec03d40278002009c0a980770002041c2649699026a03fc1d883af11c205dc02a402780ee000408383cf2d3204d400380290032052c0278131000600f428581270906120426380fd00f2009c1d788cd015e00149c09171017900f60008077026a013c0a58107079e5a64095802901fe006400180e7075e05dc02a80270dfa055ca0c8051003a034c16196af019100ee0548045007649fc381403b876602a4018403988fa19aca334037a6f2198a00bc017204100be054802f247a3fc411c9222805f00bc134824b243100be7f282271fd9007e9ec90ab0425005e80e82352055003e02d8154801300641224005820608ec007400182a2) (q (ReplayFast.packedGroup 3 0x140038003003201dc56f8d5f06de002c6ae834b0a4600240af816101ee029cb688d49007a34fa004c019000e2b7c00487a124e60254aad400b80060064004800715be01dc0098041012a0d1caad87ad0f46056c9bd8d48800b0064005810100ea000c03b800b002604040458005026a04cc10a8137269d002e005800d001e000a005c00300ee002c001828b00ee1c6c5d5400d800e00641458a8b175a0a2c5d5800d00ea0a2c142802b0c1a03241cd8b3e80130004004400f80ee002e0458135003a001600180770349000e02b8001000602a4002803b001e0bf43804005800602a40008037020d000e00c80050022) (ReplayFast.packedGroup 1 0x3000a02a403b8001000e1ce43804007800600140548077023a17040184005822e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38106 : (runProg 6 (evenMask 217) (s38106,get4 s38106 0) p38106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h60 h64 h76 h78 h80 h92 h102 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R Z6900 u64 64),(R u1 Z3 1)⟩,⟨Z1004,(R Z4559 u103 103),(R (R Z7753 u64 64) u108 108),Z1004⟩,⟨Z1836,(R Z5470 u60 60),Z1836,Z1836⟩,⟨(R u49 Z2693 49),Z6014,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3822,(R Z7138 u108 108),(R Z165 u12 12)⟩,⟨(R u24 Z1206 24),Z5197,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2121 109),(R Z5569 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,(R Z6208 u108 108),Z2964,Z2964⟩⟩,⟨⟨(R u14 Z478 14),Z4256,(R Z7325 u108 108),(R u14 Z478 14)⟩,⟨Z1414,Z5296,Z1414,Z1414⟩,⟨(R u109 Z2317 109),(R Z5669 u60 60),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u116 116),(R Z6516 u92 92),(R (R (R Z3103 u92 92) u108 108) u116 116),(R (R (R Z3103 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z830,Z4400,(R Z7554 u116 116),Z830⟩,⟨(R u93 Z1594 93),(R Z5379 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),Z5782,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R Z6660 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7009 u108 108),(R u65 Z30 65)⟩,⟨Z1065,(R Z4631 u103 103),(R Z7779 u108 108),Z1065⟩,⟨(R Z1894 u38 38),Z5498,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R u102 Z2772 102) 120),Z6062,(R u120 (R u102 Z2772 102) 120),(R u120 (R u102 Z2772 102) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7181 u108 108),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z5219 u60 60),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2179,Z5592,Z2179,Z2179⟩,⟨Z2990,Z6280,Z2990,Z2990⟩⟩,⟨⟨(R Z534 u12 12),Z4292,Z7365,(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),Z5317,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5700,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3206,Z6552,Z3206,Z3206⟩⟩,⟨⟨Z920,Z4445,(R (R Z7612 u108 108) u116 116),Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5406,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),(R Z5837 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,Z6723,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,Z7059,(R u65 Z63 65)⟩,⟨Z1114,Z4667,(R Z7805 u116 116),Z1114⟩,⟨(R u102 Z1972 102),Z5520,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2810 u56 56),Z6108,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 Z310 8),(R Z3963 u60 60),(R (R Z7242 u92 92) u116 116),(R u8 Z310 8)⟩,⟨Z1350,Z5240,Z1350,Z1350⟩,⟨Z2211,(R Z5614 u60 60),Z2211,Z2211⟩,⟨(R Z3020 u60 60),(R Z6376 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z555,Z4332,Z7492,Z555⟩,⟨(R u29 Z1505 29),Z5338,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),(R Z5730 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u120 Z3292 120),Z6586,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z958,Z4476,(R (R Z7699 u92 92) u116 116),Z958⟩,⟨Z1782,Z5429,Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z5862,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3496,(R Z6800 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R Z7101 u116 116),(R u1 Z101 1)⟩,⟨Z1161,Z4704,Z1161,Z1161⟩,⟨Z2002,Z5540,Z2002,Z2002⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6150,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4222 u103 103),(R Z7278 u116 116),(R u8 Z366 8)⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2247,(R Z5644 u60 60),Z2247,Z2247⟩,⟨Z3041,(R Z6424 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4364,(R Z7532 u108 108),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),Z5358,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5752,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u120 Z3310 120),Z6616,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z988,(R Z4523 u103 103),Z7733,Z988⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z5980,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3581,(R Z6849 u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z6950,(R u1 Z18 1)⟩,⟨(R u24 Z1008 24),Z4565,(R Z7757 u116 116),(R u24 Z1008 24)⟩,⟨Z1845,(R Z5482 u103 103),Z1845,Z1845⟩,⟨(R u113 Z2720 113),Z6022,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3830,(R Z7146 u116 116),(R u76 Z182 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5203,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2136,(R Z5574 u60 60),Z2136,Z2136⟩,⟨Z2975,Z6224,Z2975,Z2975⟩⟩,⟨⟨Z495,Z4266,(R Z7344 u92 92),Z495⟩,⟨(R Z1434 u12 12),Z5301,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2321 109),(R (R Z5684 u60 60) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6528 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4410 u60 60),(R (R Z7581 u92 92) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5391 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z5820 u60 60) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,(R (R Z6672 u64 64) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7015 u64 64),Z35⟩,⟨(R u93 Z1082 93),(R Z4643 u103 103),(R Z7784 u116 116),(R u93 Z1082 93)⟩,⟨(R u102 Z1951 102),(R Z5506 u60 60),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 (R u102 Z2776 102) 120),Z6070,(R u120 (R u102 Z2776 102) 120),(R u120 (R u102 Z2776 102) 120)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3878,Z7206,(R u14 (R u8 Z249 8) 14)⟩,⟨Z1317,Z5223,Z1317,Z1317⟩,⟨(R Z2185 u108 108),Z5597,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2994,(R Z6292 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z539 76),(R Z4302 u60 60),(R Z7376 u64 64),(R u76 Z539 76)⟩,⟨(R u93 Z1493 93),Z5322,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z5707,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R Z6566 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z924,Z4451,(R Z7619 u116 116),Z924⟩,⟨Z1736,Z5411,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z5842,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z6735,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7066,(R u65 Z67 65)⟩,⟨Z1140,Z4676,(R (R Z7819 u108 108) u116 116),Z1140⟩,⟨(R u102 Z1976 102),Z5525,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u120 Z2820 120),Z6120,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4195,(R Z7250 u108 108),(R Z347 u72 72)⟩,⟨(R Z1354 u92 92),Z5247,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2230,(R Z5626 u103 103),Z2230,Z2230⟩,⟨(R Z3024 u60 60),Z6384,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z564,Z4342,Z7498,Z564⟩,⟨(R u29 Z1509 29),Z5342,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),(R Z5735 u60 60),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3296,Z6595,Z3296,Z3296⟩⟩,⟨⟨Z967,Z4491,(R (R Z7705 u92 92) u108 108),Z967⟩,⟨Z1789,Z5433,Z1789,Z1789⟩,⟨Z2575,(R Z5872 u60 60),Z2575,Z2575⟩,⟨Z3503,(R Z6812 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3797,(R Z7119 u92 92),(R u65 Z115 65)⟩,⟨Z1191,(R Z4722 u60 60),Z1191,Z1191⟩,⟨(R u8 Z2039 8),Z5545,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u49 Z2895 49),Z6164,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z406,Z4231,Z7307,Z406⟩,⟨Z1383,Z5272,Z1383,Z1383⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5651 u60 60),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3045,Z6432,Z3045,Z3045⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4370,Z7537,(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z5363,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),(R (R Z5765 u60 60) u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3319,(R (R Z6632 u108 108) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z992,Z4531,Z7737,Z992⟩,⟨Z1824,Z5453,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z5992,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,(R Z6857 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z6982 u92 92),(R u65 Z22 65)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z4579 u60 60),(R Z7770 u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5487 u103 103),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6028 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3853,(R Z7155 u108 108),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),Z5208,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z5579,Z2151,Z2151⟩,⟨Z2982,Z6244,Z2982,Z2982⟩⟩,⟨⟨Z505,Z4274,(R (R Z7352 u64 64) u92 92),Z505⟩,⟨(R u29 Z1472 29),Z5306,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),(R Z5690 u60 60),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6538,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4416,(R Z7590 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R Z5396 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R (R Z5825 u60 60) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,Z6682,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7042 u92 92),(R u1 Z39 1)⟩,⟨Z1095,Z4652,Z7794,Z1095⟩,⟨(R u102 Z1962 102),Z5510,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2780 102),(R Z6080 u116 116),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u102 Z292 102),Z3882,Z7218,(R u102 Z292 102)⟩,⟨Z1327,Z5229,Z1327,Z1327⟩,⟨Z2189,Z5602,Z2189,Z2189⟩,⟨Z2998,Z6362,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z544 76),Z4310,(R Z7380 u108 108),(R u76 Z544 76)⟩,⟨(R u93 Z1497 93),Z5327,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z5712,Z2382,Z2382⟩,⟨Z3237,Z6572,Z3237,Z3237⟩⟩,⟨⟨Z928,(R Z4459 u60 60),(R Z7689 u92 92),Z928⟩,⟨(R u102 Z1751 102),Z5418,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2528 49),(R Z5850 u60 60),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3464,(R Z6742 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,Z7086,(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),Z4687,(R Z7823 u108 108),(R Z1145 u88 88)⟩,⟨Z1984,Z5530,Z1984,Z1984⟩,⟨(R Z2839 u103 103),Z6134,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4202,Z7262,(R (R Z351 u72 72) u103 103)⟩,⟨Z1358,(R Z5255 u60 60),Z1358,Z1358⟩,⟨(R Z2236 u108 108),(R Z5631 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3030,(R Z6400 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4348,(R (R Z7516 u92 92) u116 116),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1530 93),Z5347,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2424 109),(R Z5740 u60 60),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u120 Z3301 120),(R Z6600 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z971,(R Z4503 u60 60),(R (R Z7713 u92 92) u108 108),Z971⟩,⟨Z1811,Z5438,Z1811,Z1811⟩,⟨(R u49 Z2579 49),Z5960,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3521,(R (R Z6832 u92 92) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,(R Z7126 u92 92),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),(R Z4727 u60 60),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5550,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u113 Z2933 113),Z6178,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4242 u60 60),Z7312,(R u65 Z441 65)⟩,⟨Z1404,(R Z5285 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z5656,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3049,Z6444,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z758 80),Z4379,Z7542,(R u80 Z758 80)⟩,⟨(R u93 Z1580 93),Z5368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),Z5772,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3325,(R Z6644 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u24 Z996 24),(R Z4542 u60 60),(R Z7742 u116 116),(R u24 Z996 24)⟩,⟨Z1828,Z5458,Z1828,Z1828⟩,⟨(R (R Z2650 u56 56) u60 60),Z6000,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3613,(R (R Z6868 u64 64) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R Z6994 u108 108),(R u65 Z26 65)⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),Z4588,(R Z7775 u64 64),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5493,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u102 Z2768 102),Z6046,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3857,(R Z7172 u64 64),(R u1 Z213 1)⟩,⟨(R u93 Z1286 93),(R Z5214 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z5586,Z2158,Z2158⟩,⟨Z2986,(R Z6268 u108 108),Z2986,Z2986⟩⟩,⟨⟨Z530,(R Z4284 u103 103),(R Z7361 u64 64),Z530⟩,⟨(R u93 Z1485 93),Z5313,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R Z5695 u60 60),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,(R Z6544 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z905,Z4432,Z7602,Z905⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5401,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z5830 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3424,(R Z6708 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,Z7050,(R u1 Z43 1)⟩,⟨Z1105,(R Z4662 u60 60),(R Z7800 u108 108),Z1105⟩,⟨(R u102 Z1967 102),Z5515,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2804,Z6092,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z304 8),Z3886,(R Z7238 u92 92),(R u8 Z304 8)⟩,⟨Z1332,Z5234,Z1332,Z1332⟩,⟨Z2199,Z5607,Z2199,Z2199⟩,⟨Z3016,Z6370,Z3016,Z3016⟩⟩,⟨⟨(R u76 Z548 76),Z4322,(R Z7386 u116 116),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),(R Z5332 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R Z5725 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,(R Z6578 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z934,Z4466,(R Z7694 u92 92),Z934⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z5855,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,Z6796,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7091,(R u1 Z91 1)⟩,⟨(R u24 Z1152 24),(R Z4699 u60 60),(R Z7835 u116 116),(R u24 Z1152 24)⟩,⟨Z1996,Z5535,Z1996,Z1996⟩,⟨(R u120 Z2880 120),(R Z6142 u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u8 Z357 8),Z4210,(R (R Z7272 u108 108) u116 116),(R u8 Z357 8)⟩,⟨Z1366,(R Z5260 u103 103),Z1366,Z1366⟩,⟨(R Z2240 u108 108),Z5638,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3034,Z6414,Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4357 u60 60),Z7523,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1552 u78 78),Z5352,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2446,Z5745,Z2446,Z2446⟩,⟨(R u120 Z3305 120),(R Z6606 u116 116),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z983,Z4515,(R (R (R Z7717 u64 64) u92 92) u108 108),Z983⟩,⟨Z1815,Z5443,Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z5968,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3564,(R Z6841 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7130 u108 108),(R u65 Z129 65)⟩,⟨Z1200,Z5193,Z1200,Z1200⟩,⟨(R u45 Z2084 45),(R (R Z5563 u60 60) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z6194,Z2946,Z2946⟩⟩,⟨⟨(R u14 Z465 14),Z4248,Z7317,(R u14 Z465 14)⟩,⟨(R Z1409 u92 92),(R Z5290 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),Z5662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z6504 u92 92),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4392 u103 103),(R (R Z7546 u108 108) u116 116),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1590 93),(R Z5374 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z5777,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3331,(R (R Z6652 u64 64) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u24 Z1000 24),Z4548,(R Z7749 u108 108),(R u24 Z1000 24)⟩,⟨Z1832,Z5463,Z1832,Z1832⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6006 u116 116),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3618,Z6891,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z6903,(R u1 Z5 1)⟩,⟨Z1005,(R Z4560 u103 103),(R Z7754 u116 116),Z1005⟩,⟨Z1837,Z5471,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6016,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3823,(R Z7139 u116 116),(R u76 Z175 76)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5198,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2122 109),Z5570,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R Z6212 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z483 u12 12),Z4258,(R Z7326 u116 116),(R Z483 u12 12)⟩,⟨Z1415,Z5297,Z1415,Z1415⟩,⟨(R u109 Z2318 109),Z5670,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u116 116),(R Z6520 u92 92),(R (R (R Z3104 u92 92) u108 108) u116 116),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,Z7559,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5380,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2502 49),(R Z5786 u60 60),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3341,(R Z6664 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R Z7010 u116 116),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R Z4632 u103 103),(R (R Z7781 u64 64) u108 108),(R u93 Z1070 93)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z5500 u60 60),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u120 Z2773 120),Z6064,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7182 u116 116),(R u65 Z233 65)⟩,⟨Z1304,Z5220,Z1304,Z1304⟩,⟨Z2182,Z5593,Z2182,Z2182⟩,⟨Z2991,Z6284,Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),Z4294,Z7367,(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5319 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5701,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3207,Z6556,Z3207,Z3207⟩⟩,⟨⟨Z921,Z4447,(R Z7613 u108 108),Z921⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z5838,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R Z6724 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,Z7060,(R u65 Z64 65)⟩,⟨Z1127,Z4671,Z7810,Z1127⟩,⟨(R u102 Z1973 102),Z5521,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u120 Z2815 120),Z6114,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z320,Z4190,(R Z7245 u92 92),Z320⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨Z2212,Z5615,Z2212,Z2212⟩,⟨(R Z3021 u60 60),(R Z6378 u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z556,(R Z4338 u103 103),Z7493,Z556⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5339,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2397 45),(R Z5731 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3293,Z6588,Z3293,Z3293⟩⟩,⟨⟨Z959,(R Z4483 u103 103),(R Z7700 u92 92),Z959⟩,⟨Z1783,Z5430,Z1783,Z1783⟩,⟨(R u113 Z2557 113),(R Z5866 u60 60),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3498,(R Z6807 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,Z7105,(R u1 Z102 1)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨Z2003,Z5541,Z2003,Z2003⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),Z6154,(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4223 u103 103),(R Z7280 u116 116),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1380,Z5267,Z1380,Z1380⟩,⟨Z2253,Z5645,Z2253,Z2253⟩,⟨Z3042,(R Z6426 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4365,(R Z7533 u116 116),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1557 29),(R Z5360 u60 60),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5761 u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3313,Z6620,Z3313,Z3313⟩⟩,⟨⟨Z989,Z4525,(R Z7734 u108 108),Z989⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z5986 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3582,(R Z6850 u116 116),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z6951,(R u65 Z19 65)⟩,⟨Z1009,Z4566,(R (R Z7758 u64 64) u116 116),Z1009⟩,⟨Z1848,(R Z5483 u103 103),Z1848,Z1848⟩,⟨Z2731,Z6024,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z187 76),Z3843,Z7150,(R u76 Z187 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5205 u60 60),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2140,Z5575,Z2140,Z2140⟩,⟨Z2976,Z6228,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z499 76),Z4270,(R (R Z7346 u92 92) u108 108),(R u76 Z499 76)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5302,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2322 109),(R Z5685 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6532 u64 64) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4411 u60 60),(R (R Z7582 u92 92) u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1642 80),(R Z5392 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2508 113),(R Z5821 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,Z6674,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R (R Z7016 u108 108) u116 116),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R Z4644 u103 103),(R Z7785 u116 116),(R u93 Z1083 93)⟩,⟨(R u102 Z1954 102),(R Z5507 u60 60),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2777 102),(R Z6074 u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),Z3879,Z7207,(R u14 (R u8 Z258 8) 14)⟩,⟨Z1321,Z5224,Z1321,Z1321⟩,⟨(R Z2186 u108 108),Z5598,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2995,Z6352,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z541 76),(R Z4304 u60 60),(R (R Z7377 u108 108) u116 116),(R u76 Z541 76)⟩,⟨(R u93 Z1494 93),(R Z5324 u60 60),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z5709 u103 103),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3232 u64 64),(R Z6567 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z925,Z4452,(R Z7620 u116 116),Z925⟩,⟨(R Z1737 u38 38),(R Z5415 u60 60),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2525 49),(R Z5844 u60 60),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,(R Z6737 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7082,(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R Z4682 u60 60),(R (R Z7820 u108 108) u116 116),(R Z1142 u88 88)⟩,⟨Z1978,Z5526,Z1978,Z1978⟩,⟨(R u120 Z2822 120),(R Z6126 u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4198,(R Z7251 u116 116),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1355 u92 92),Z5248,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2232,(R Z5627 u103 103),Z2232,Z2232⟩,⟨Z3026,Z6388,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4343,(R Z7513 u92 92),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5344 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2412 109),Z5736,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3297,Z6596,Z3297,Z3297⟩⟩,⟨⟨Z968,Z4494,(R (R Z7706 u92 92) u116 116),Z968⟩,⟨Z1791,(R Z5435 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2576 49),Z5954,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,(R Z6829 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R Z7120 u92 92),(R u65 Z116 65)⟩,⟨Z1193,(R Z4723 u60 60),Z1193,Z1193⟩,⟨(R u8 Z2048 8),Z5546,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2921 113),(R Z6166 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4234,(R Z7309 u92 92),(R u1 Z408 1)⟩,⟨Z1386,(R Z5274 u60 60),Z1386,Z1386⟩,⟨(R (R Z2267 u12 12) u60 60),Z5652,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3046,Z6434,Z3046,Z3046⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4372,(R Z7539 u108 108),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R Z5365 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2471 80),(R Z5766 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3320,(R Z6634 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z993,Z4534,Z7738,Z993⟩,⟨Z1825,Z5454,Z1825,Z1825⟩,⟨(R Z2626 u116 116),Z5994,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3591,Z6861,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R Z6984 u92 92),(R u65 Z23 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4580 u60 60),Z7772,(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1867 u116 116),Z5489,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2762 120),Z6030,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,(R Z7156 u108 108),(R u1 Z200 1)⟩,⟨(R u29 Z1267 29),Z5209,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2152,Z5580,Z2152,Z2152⟩,⟨Z2983,(R Z6252 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R Z510 u78 78),Z4275,Z7353,(R Z510 u78 78)⟩,⟨(R u29 Z1476 29),(R Z5310 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z5691,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3158,Z6540,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4418,(R Z7591 u116 116),Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5397,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5826 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,Z6684,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,Z7044,(R u1 Z40 1)⟩,⟨(R u24 Z1096 24),Z4655,(R (R Z7797 u108 108) u116 116),(R u24 Z1096 24)⟩,⟨(R u102 Z1963 102),Z5511,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2787,Z6082,Z2787,Z2787⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3883,(R Z7220 u108 108),(R (R Z294 u72 72) u78 78)⟩,⟨Z1328,Z5230,Z1328,Z1328⟩,⟨Z2192,Z5603,Z2192,Z2192⟩,⟨Z2999,Z6364,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z545 76),Z4314,(R (R Z7382 u64 64) u108 108),(R u76 Z545 76)⟩,⟨(R u93 Z1498 93),Z5328,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),(R Z5714 u60 60),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3242,(R Z6574 u108 108),Z3242,Z3242⟩⟩,⟨⟨Z929,Z4462,(R (R Z7690 u92 92) u108 108),Z929⟩,⟨(R u102 Z1755 102),Z5419,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2529 49),(R Z5851 u60 60),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R Z6747 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7087,Z88⟩,⟨Z1146,Z4688,(R Z7825 u108 108),Z1146⟩,⟨Z1987,Z5531,Z1987,Z1987⟩,⟨(R u120 Z2868 120),Z6136,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4203,(R Z7264 u64 64),(R Z352 u103 103)⟩,⟨(R Z1359 u92 92),Z5256,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2237 u108 108),Z5633,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3031,(R Z6406 u92 92),Z3031,Z3031⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4350,(R Z7519 u92 92),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1531 93),(R Z5349 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2433 u103 103),Z5741,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3302,(R Z6602 u108 108),Z3302,Z3302⟩⟩,⟨⟨Z979,Z4506,(R (R Z7714 u92 92) u108 108),Z979⟩,⟨(R Z1812 u103 103),(R Z5440 u60 60),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),Z5962,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3525,(R (R Z6833 u92 92) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7127 u64 64) u92 92),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z4730,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R Z5559 u103 103),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u113 Z2934 113),Z6180,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4243 u60 60),(R Z7313 u108 108),(R u65 Z446 65)⟩,⟨Z1406,(R Z5286 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z5658,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3050,(R Z6448 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R u80 Z759 80),Z4380,Z7543,(R u80 Z759 80)⟩,⟨(R u93 Z1581 93),(R Z5370 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2481 80),Z5773,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3326,(R Z6648 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z997,(R Z4543 u60 60),Z7745,Z997⟩,⟨Z1829,Z5459,Z1829,Z1829⟩,⟨(R Z2651 u56 56),(R Z6002 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3614,(R (R Z6873 u64 64) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,Z7001,(R u65 Z27 65)⟩,⟨Z1042,(R Z4623 u103 103),(R (R Z7776 u108 108) u116 116),Z1042⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨Z2769,Z6048,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3861,Z7174,(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z5215,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z5587,Z2159,Z2159⟩,⟨Z2987,(R Z6272 u116 116),Z2987,Z2987⟩⟩,⟨⟨Z531,Z4287,Z7362,Z531⟩,⟨(R u93 Z1486 93),Z5314,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z5696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3195,(R Z6546 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z906,(R Z4440 u103 103),(R Z7605 u108 108),Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5402,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5831 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,(R Z6712 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,Z7054,(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),(R Z4663 u60 60),(R Z7801 u108 108),(R u24 Z1107 24)⟩,⟨(R u102 Z1968 102),Z5516,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2805,Z6096,Z2805,Z2805⟩⟩,⟨⟨(R u8 Z305 8),Z3914,(R Z7239 u92 92),(R u8 Z305 8)⟩,⟨Z1341,Z5235,Z1341,Z1341⟩,⟨Z2205,(R Z5609 u103 103),Z2205,Z2205⟩,⟨Z3017,Z6371,Z3017,Z3017⟩⟩,⟨⟨Z550,Z4324,Z7390,Z550⟩,⟨(R u29 Z1502 29),Z5334,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),(R Z5726 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3261,(R Z6580 u116 116),Z3261,Z3261⟩⟩,⟨⟨Z936,Z4467,(R (R Z7696 u64 64) u92 92),Z936⟩,⟨Z1770,Z5425,Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z5856,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z6797,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,Z7093,(R u1 Z92 1)⟩,⟨(R u24 Z1154 24),(R Z4700 u60 60),Z7844,(R u24 Z1154 24)⟩,⟨Z1999,Z5536,Z1999,Z1999⟩,⟨(R u120 (R Z2887 u116 116) 120),(R Z6144 u108 108),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4211,(R Z7274 u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1368,Z5261,Z1368,Z1368⟩,⟨Z2241,(R Z5640 u60 60),Z2241,Z2241⟩,⟨Z3035,Z6416,Z3035,Z3035⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4358 u60 60),(R Z7524 u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z5746,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3306,(R Z6608 u116 116),Z3306,Z3306⟩⟩,⟨⟨Z984,Z4516,(R (R Z7720 u92 92) u116 116),Z984⟩,⟨(R Z1817 u103 103),Z5444,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z5974,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,(R Z6842 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R Z7131 u116 116),(R u65 Z130 65)⟩,⟨(R u24 Z1202 24),Z5194,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),(R Z5564 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2952,Z6196,Z2952,Z2952⟩⟩,⟨⟨(R u14 Z466 14),Z4250,Z7318,(R u14 Z466 14)⟩,⟨(R Z1410 u92 92),(R Z5291 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5664 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3100 u92 92) u116 116),(R (R Z6508 u92 92) u108 108),(R (R Z3100 u92 92) u116 116),(R (R Z3100 u92 92) u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4394,(R Z7550 u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1591 93),Z5375,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z5778,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,(R Z6654 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1001 24),Z4549,(R Z7750 u108 108),(R u24 Z1001 24)⟩,⟨Z1833,(R Z5465 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z6008 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,Z6893,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z6906 u92 92),(R u1 Z9 1)⟩,⟨(R u24 Z1006 24),Z4563,(R Z7755 u116 116),(R u24 Z1006 24)⟩,⟨Z1838,Z5472,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z6018,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3824,Z7143,(R u76 Z176 76)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5200 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u109 Z2128 109),Z5571,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),Z6216,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z488 76),Z4260,Z7327,(R u76 Z488 76)⟩,⟨Z1418,Z5298,Z1418,Z1418⟩,⟨(R u109 Z2319 109),Z5671,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R Z6524 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4403,(R Z7578 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5381,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R Z5787 u60 60),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R Z6666 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,Z7011,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R (R Z4639 u60 60) u103 103),(R Z7782 u116 116),(R u93 Z1076 93)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5501,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u120 (R u102 Z2774 102) 120),Z6066,(R u120 (R u102 Z2774 102) 120),(R u120 (R u102 Z2774 102) 120)⟩⟩,⟨⟨Z244,Z3875,Z7185,Z244⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R Z2183 u108 108),(R Z5595 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,Z6286,Z2992,Z2992⟩⟩,⟨⟨(R Z537 u12 12),Z4295,(R Z7370 u108 108),(R Z537 u12 12)⟩,⟨(R u93 Z1491 93),Z5320,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R Z5705 u60 60),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,Z6560,Z3208,Z3208⟩⟩,⟨⟨Z922,Z4448,(R Z7614 u108 108),Z922⟩,⟨(R Z1733 u38 38),(R Z5409 u60 60),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2522,(R Z5840 u60 60),Z2522,Z2522⟩,⟨Z3454,(R Z6725 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R Z7061 u108 108),(R u65 Z65 65)⟩,⟨Z1138,Z4672,(R Z7817 u64 64),Z1138⟩,⟨(R u102 Z1974 102),Z5522,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u120 Z2817 120),Z6115,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z340,Z4192,(R (R Z7247 u64 64) u92 92),Z340⟩,⟨Z1352,(R Z5244 u60 60),Z1352,Z1352⟩,⟨Z2215,Z5616,Z2215,Z2215⟩,⟨(R Z3022 u60 60),(R Z6380 u116 116),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z557,(R Z4339 u103 103),(R Z7494 u108 108),Z557⟩,⟨(R u29 Z1507 29),Z5340,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z5732,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3294,Z6592,Z3294,Z3294⟩⟩,⟨⟨Z960,Z4487,(R Z7702 u92 92),Z960⟩,⟨Z1786,Z5431,Z1786,Z1786⟩,⟨(R u113 Z2558 113),(R Z5867 u60 60),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3500,Z6810,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7106 u64 64),(R u1 Z103 1)⟩,⟨Z1186,Z4707,Z1186,Z1186⟩,⟨Z2030,(R Z5543 u103 103),Z2030,Z2030⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),Z6156,(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4224 u103 103),(R (R Z7282 u64 64) u116 116),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1381,(R Z5269 u103 103),Z1381,Z1381⟩,⟨(R Z2263 u60 60),Z5646,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3043,(R Z6428 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z724,Z4366,Z7534,Z724⟩,⟨(R u29 Z1564 29),Z5361,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5762 u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3317,Z6624,Z3317,Z3317⟩⟩,⟨⟨(R u24 Z990 24),Z4527,(R Z7735 u116 116),(R u24 Z990 24)⟩,⟨Z1822,(R Z5451 u60 60),Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R Z5988 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3585,(R Z6855 u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z6952 u108 108),(R u65 Z20 65)⟩,⟨Z1018,Z4568,Z7761,Z1018⟩,⟨Z1851,(R (R Z5485 u60 60) u103 103),Z1851,Z1851⟩,⟨Z2734,(R Z6026 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z190 u72 72),Z3847,(R Z7151 u64 64),(R Z190 u72 72)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5206,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨Z2146,Z5576,Z2146,Z2146⟩,⟨Z2978,(R Z6232 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z500 76),Z4272,(R (R Z7347 u92 92) u116 116),(R u76 Z500 76)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5304 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2323 109),(R Z5686 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6534,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4414,(R Z7585 u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1648 80),(R (R Z5394 u60 60) u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2509 113),(R Z5822 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,Z6676,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,Z7029,(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R Z4647 u103 103),(R (R Z7786 u64 64) u116 116),(R u93 Z1088 93)⟩,⟨(R u102 Z1956 102),Z5508,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2778,(R Z6076 u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3880,(R Z7208 u108 108),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1322,(R Z5227 u103 103),Z1322,Z1322⟩,⟨Z2187,(R Z5600 u103 103),Z2187,Z2187⟩,⟨Z2996,(R Z6358 u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z542 76),Z4306,(R Z7378 u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1495 93),Z5325,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z5710,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3234 u64 64),(R Z6568 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z926,(R Z4457 u60 60),Z7625,Z926⟩,⟨(R u102 Z1749 102),(R Z5416 u60 60),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2526 49),Z5845,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z6740,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R Z7084 u92 92),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R Z4683 u60 60),(R (R Z7821 u108 108) u116 116),(R Z1143 u88 88)⟩,⟨Z1980,Z5527,Z1980,Z1980⟩,⟨Z2828,Z6130,Z2828,Z2828⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4199,(R Z7258 u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1356 u92 92),(R Z5250 u103 103),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2233,(R (R Z5629 u60 60) u103 103),Z2233,Z2233⟩,⟨Z3028,Z6392,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z593 76),Z4344,(R Z7514 u92 92),(R u76 Z593 76)⟩,⟨(R u93 Z1527 93),Z5345,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z5737,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u120 Z3298 120),(R Z6598 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z969,Z4495,(R (R Z7711 u64 64) u92 92),Z969⟩,⟨Z1799,Z5436,Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z5956,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3506,(R Z6830 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R Z7121 u92 92) u108 108),(R u65 Z117 65)⟩,⟨Z1194,(R Z4724 u60 60),Z1194,Z1194⟩,⟨(R (R Z2051 u38 38) u56 56),(R Z5548 u60 60),(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u113 Z2927 113),(R Z6168 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4235,Z7310,(R u65 Z434 65)⟩,⟨Z1401,Z5275,Z1401,Z1401⟩,⟨(R (R Z2268 u12 12) u60 60),Z5653,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3047,Z6436,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z755 80),Z4374,(R Z7540 u116 116),(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),Z5366,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2475,(R Z5767 u103 103),Z2475,Z2475⟩,⟨Z3323,(R Z6636 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u24 Z994 24),Z4535,(R Z7740 u64 64),(R u24 Z994 24)⟩,⟨Z1826,(R Z5456 u103 103),Z1826,Z1826⟩,⟨Z2644,Z5996,Z2644,Z2644⟩,⟨Z3595,(R Z6862 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z6992,(R u65 Z24 65)⟩,⟨(R (R Z1039 u92 92) u116 116),Z4583,Z7773,(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5491 u60 60),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R u102 Z2763 102) 120),Z6034,(R u120 (R u102 Z2763 102) 120),(R u120 (R u102 Z2763 102) 120)⟩⟩,⟨⟨(R u1 Z201 1),Z3855,(R Z7160 u116 116),(R u1 Z201 1)⟩,⟨Z1278,Z5211,Z1278,Z1278⟩,⟨Z2156,(R Z5584 u60 60),Z2156,Z2156⟩,⟨Z2984,Z6256,Z2984,Z2984⟩⟩,⟨⟨Z512,Z4276,(R Z7355 u108 108),Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5311 u60 60),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2328 109),Z5692,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R Z6542 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z894,Z4426,(R Z7598 u108 108),Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5398,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5827 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3418,(R Z6688 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z7046 u108 108),(R u1 Z41 1)⟩,⟨(R u24 Z1098 24),Z4656,(R Z7798 u108 108),(R u24 Z1098 24)⟩,⟨(R u102 Z1965 102),(R Z5513 u103 103),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2801,Z6084,Z2801,Z2801⟩⟩,⟨⟨Z300,Z3884,(R Z7221 u116 116),Z300⟩,⟨Z1329,(R Z5232 u60 60),Z1329,Z1329⟩,⟨Z2197,(R Z5605 u60 60),Z2197,Z2197⟩,⟨Z3011,Z6366,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z546 76),Z4316,(R Z7383 u116 116),(R u76 Z546 76)⟩,⟨(R u93 Z1499 93),Z5329,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),Z5715,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3258,(R Z6575 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z932,Z4463,(R (R Z7691 u92 92) u116 116),Z932⟩,⟨(R u102 Z1756 102),Z5420,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2530 49),Z5852,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3467,Z6771,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R Z7088 u108 108),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z4691,(R Z7830 u108 108),(R Z1147 u88 88)⟩,⟨Z1989,Z5532,Z1989,Z1989⟩,⟨(R u120 Z2869 120),Z6138,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4206,(R Z7265 u108 108),(R u8 Z354 8)⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨(R Z2238 u108 108),(R Z5635 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3032,(R Z6408 u92 92),Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4351,(R (R Z7521 u64 64) u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z5350,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z5742,Z2435,Z2435⟩,⟨Z3303,(R Z6603 u108 108),Z3303,Z3303⟩⟩,⟨⟨Z980,Z4507,(R (R Z7715 u92 92) u108 108),Z980⟩,⟨(R Z1813 u103 103),Z5441,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z5964,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3547,Z6839,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,Z7128,(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z4731,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2073 120),(R Z5560 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2939 113),Z6184,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,Z4246,(R Z7314 u116 116),Z455⟩,⟨(R Z1407 u92 92),(R Z5287 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),(R Z5660 u60 60),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,(R Z6496 u92 92),Z3051,Z3051⟩⟩,⟨⟨Z767,Z4384,Z7544,Z767⟩,⟨(R u93 Z1582 93),Z5371,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u108 108),Z5774,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3327,(R (R Z6650 u64 64) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z998,Z4546,(R Z7747 u64 64),Z998⟩,⟨Z1830,(R Z5461 u60 60),Z1830,Z1830⟩,⟨(R Z2652 u60 60),(R Z6003 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3615,Z6876,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7002 u108 108),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),(R Z4627 u103 103),(R Z7777 u108 108),(R u29 Z1044 29)⟩,⟨(R u45 Z1885 45),(R Z5496 u60 60),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u102 Z2770 102),Z6050,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,Z7175,(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z5216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z5588,Z2170,Z2170⟩,⟨Z2988,Z6274,Z2988,Z2988⟩⟩,⟨⟨Z532,Z4288,(R Z7363 u108 108),Z532⟩,⟨(R u93 Z1487 93),Z5315,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5697,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3202,(R Z6548 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z907,Z4443,(R Z7606 u116 116),Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5403,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z5835 u60 60) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3428,Z6713,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,Z7055,(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),(R Z4664 u60 60),(R (R Z7802 u64 64) u108 108),(R u24 Z1108 24)⟩,⟨(R u102 Z1969 102),(R Z5518 u60 60),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,Z6102,Z2806,Z2806⟩⟩,⟨⟨(R u8 Z308 8),Z3922,(R Z7240 u92 92),(R u8 Z308 8)⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨Z2209,Z5611,Z2209,Z2209⟩,⟨Z3018,Z6372,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4326,Z7395,Z551⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5335,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2394 45),(R Z5727 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,Z6582,Z3263,Z3263⟩⟩,⟨⟨Z941,Z4470,(R Z7697 u92 92),Z941⟩,⟨Z1772,Z5426,Z1772,Z1772⟩,⟨(R u113 Z2554 113),(R Z5860 u60 60),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3493,Z6798,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3769,(R Z7096 u92 92),(R u1 Z99 1)⟩,⟨(R u24 Z1155 24),Z4702,Z7846,(R u24 Z1155 24)⟩,⟨Z2000,Z5537,Z2000,Z2000⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z6146 u116 116),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4215,(R Z7275 u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨Z2243,Z5641,Z2243,Z2243⟩,⟨Z3037,Z6418,Z3037,Z3037⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4360 u60 60),(R Z7525 u116 116),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5355 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2457 u16 16),(R Z5750 u60 60),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u120 Z3307 120),Z6610,(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z985,(R Z4521 u103 103),(R (R (R Z7722 u64 64) u92 92) u116 116),Z985⟩,⟨Z1818,(R Z5446 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z5976,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3572,(R Z6847 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3820,Z7134,Z141⟩,⟨(R u24 Z1203 24),Z5195,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2115 109),(R Z5565 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2953,Z6200,Z2953,Z2953⟩⟩,⟨⟨(R u14 Z476 14),Z4251,(R Z7321 u92 92),(R u14 Z476 14)⟩,⟨(R Z1411 u92 92),Z5293,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),Z5666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z6510 u92 92) u116 116),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4395,(R (R Z7551 u64 64) u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1592 93),Z5376,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),(R Z5780 u60 60),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,(R Z6656 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u24 Z1002 24),Z4550,(R Z7751 u108 108),(R u24 Z1002 24)⟩,⟨Z1834,Z5466,Z1834,Z1834⟩,⟨(R u49 Z2687 49),Z6010,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3620,(R Z6894 u108 108),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z6918,(R u1 Z11 1)⟩,⟨(R u24 Z1007 24),Z4564,(R Z7756 u116 116),(R u24 Z1007 24)⟩,⟨Z1840,(R Z5481 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2719 113),Z6020,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3825,(R Z7145 u108 108),(R u76 Z181 76)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5202,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2133,Z5572,Z2133,Z2133⟩,⟨Z2973,Z6220,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z489 76),Z4262,(R Z7343 u92 92),(R u76 Z489 76)⟩,⟨Z1424,(R Z5300 u60 60),Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z5682 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6526 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4404,(R Z7579 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u24 Z1611 24),(R Z5390 u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2506 113),Z5788,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R Z6668 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,Z7014,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z4642 u103 103),(R Z7783 u116 116),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5502,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2775 120),Z6068,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z247,Z3876,Z7202,Z247⟩,⟨Z1311,Z5222,Z1311,Z1311⟩,⟨(R Z2184 u108 108),Z5596,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2993,Z6288,Z2993,Z2993⟩⟩,⟨⟨Z538,Z4296,Z7375,Z538⟩,⟨(R u93 Z1492 93),Z5321,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z5706 u60 60),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3209,Z6564,Z3209,Z3209⟩⟩,⟨⟨Z923,Z4450,(R (R Z7617 u64 64) u108 108),Z923⟩,⟨(R Z1735 u38 38),Z5410,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2523 49),Z5841,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z6732,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z7062 u116 116),(R u65 Z66 65)⟩,⟨Z1139,Z4675,(R (R Z7818 u108 108) u116 116),Z1139⟩,⟨(R u102 Z1975 102),(R Z5524 u103 103),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u120 Z2818 120),Z6118,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z343,Z4194,Z7248,Z343⟩,⟨Z1353,Z5246,Z1353,Z1353⟩,⟨Z2229,(R Z5625 u103 103),Z2229,Z2229⟩,⟨(R Z3023 u60 60),Z6382,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z558,(R Z4340 u103 103),(R Z7495 u116 116),Z558⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5341,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2409 109),Z5733,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u120 Z3295 120),Z6594,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z962,Z4488,(R Z7703 u92 92),Z962⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨(R Z2574 u116 116),Z5868,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3501,(R Z6811 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,(R Z7118 u92 92),(R u1 Z104 1)⟩,⟨Z1190,Z4708,Z1190,Z1190⟩,⟨(R u8 Z2037 8),Z5544,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2893,Z6160,Z2893,Z2893⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4227,Z7285,(R (R u8 Z375 8) u16 16)⟩,⟨Z1382,Z5271,Z1382,Z1382⟩,⟨(R Z2264 u12 12),(R Z5650 u60 60),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3044,Z6430,Z3044,Z3044⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4368,Z7536,(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5362,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2469,(R Z5763 u103 103),Z2469,Z2469⟩,⟨Z3318,(R (R Z6630 u108 108) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z991,Z4530,Z7736,Z991⟩,⟨Z1823,Z5452,Z1823,Z1823⟩,⟨(R u113 Z2616 113),Z5990,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3586,(R Z6856 u108 108),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z6958 u64 64),(R u65 Z21 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4572,(R Z7769 u108 108),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1857,(R Z5486 u103 103),Z1857,Z1857⟩,⟨Z2743,(R Z6027 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z194,Z3850,(R (R Z7152 u108 108) u116 116),Z194⟩,⟨Z1254,Z5207,Z1254,Z1254⟩,⟨Z2150,(R Z5578 u60 60),Z2150,Z2150⟩,⟨Z2979,Z6240,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z501 76),Z4273,(R Z7351 u92 92),(R u76 Z501 76)⟩,⟨(R u29 Z1468 29),Z5305,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),Z5688,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6536,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4415,Z7588,(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5395 u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2510 113),(R Z5823 u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,Z6680,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z7039,(R u1 Z38 1)⟩,⟨Z1091,Z4651,Z7789,Z1091⟩,⟨(R u102 Z1957 102),Z5509,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2779 102),(R Z6078 u116 116),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3881,(R Z7209 u116 116),(R u102 Z283 102)⟩,⟨Z1323,Z5228,Z1323,Z1323⟩,⟨(R Z2188 u108 108),Z5601,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,(R Z6360 u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z543 76),Z4308,(R Z7379 u108 108),(R u76 Z543 76)⟩,⟨(R u93 Z1496 93),Z5326,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5711,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3235 u64 64),Z6570,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z927,(R Z4458 u60 60),(R Z7688 u92 92),Z927⟩,⟨(R u102 Z1750 102),Z5417,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2527 49),Z5846,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3463,(R Z6741 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7085,(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),Z4686,(R (R (R Z7822 u64 64) u108 108) u116 116),(R Z1144 u88 88)⟩,⟨Z1983,(R Z5529 u60 60),Z1983,Z1983⟩,⟨Z2831,Z6132,Z2831,Z2831⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4200,(R Z7259 u116 116),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1357 u92 92),Z5253,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2235,(R Z5630 u103 103),Z2235,Z2235⟩,⟨Z3029,Z6396,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4345,(R (R Z7515 u92 92) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1528 93),Z5346,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z5738,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u120 Z3299 120),(R Z6599 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z970,(R Z4502 u60 60),(R (R (R Z7712 u92 92) u108 108) u116 116),Z970⟩,⟨Z1800,Z5437,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z5958,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3519,(R Z6831 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R (R Z7122 u92 92) u116 116),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),(R Z4726 u60 60),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z2067 102),Z5549,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u113 Z2928 113),Z6170,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4236,Z7311,(R u65 Z440 65)⟩,⟨Z1402,Z5276,Z1402,Z1402⟩,⟨(R u45 Z2297 45),(R Z5655 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3048,Z6440,Z3048,Z3048⟩⟩,⟨⟨(R u80 Z757 80),Z4378,Z7541,(R u80 Z757 80)⟩,⟨(R u29 Z1569 29),Z5367,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2476 80),Z5769,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3324,(R Z6640 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u24 Z995 24),Z4536,(R Z7741 u108 108),(R u24 Z995 24)⟩,⟨Z1827,Z5457,Z1827,Z1827⟩,⟨(R (R Z2649 u56 56) u60 60),Z5998,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3596,(R (R Z6863 u108 108) u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,Z6993,(R u65 Z25 65)⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z4584,Z7774,(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5492,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 Z2764 120),Z6038,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3856,Z7165,(R u1 Z207 1)⟩,⟨(R u93 Z1281 93),Z5212,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R Z5585 u60 60),Z2157,Z2157⟩,⟨Z2985,Z6260,Z2985,Z2985⟩⟩,⟨⟨Z524,(R Z4282 u103 103),(R Z7356 u116 116),Z524⟩,⟨(R u93 Z1484 93),Z5312,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z5693,Z2329,Z2329⟩,⟨(R Z3182 u64 64),(R Z6543 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z904,Z4429,(R Z7599 u116 116),Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5400 u60 60),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z5829 u60 60) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3422,Z6692,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3726,(R Z7047 u116 116),(R u1 Z42 1)⟩,⟨(R u24 Z1099 24),(R Z4661 u60 60),(R Z7799 u108 108),(R u24 Z1099 24)⟩,⟨(R u102 Z1966 102),Z5514,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2802,Z6088,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z302 8),Z3885,Z7224,(R u8 Z302 8)⟩,⟨Z1330,Z5233,Z1330,Z1330⟩,⟨Z2198,Z5606,Z2198,Z2198⟩,⟨Z3012,Z6368,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z547 76),Z4318,(R Z7385 u116 116),(R u76 Z547 76)⟩,⟨Z1500,Z5330,Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z5716,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,(R Z6576 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z933,Z4465,(R Z7692 u92 92),Z933⟩,⟨Z1762,(R Z5423 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2531 49),(R Z5854 u60 60),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,(R Z6795 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7089 u116 116),(R u1 Z90 1)⟩,⟨Z1148,Z4692,(R (R Z7831 u64 64) u108 108),Z1148⟩,⟨Z1993,(R Z5534 u103 103),Z1993,Z1993⟩,⟨(R u120 Z2874 120),Z6140,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4207,(R Z7266 u116 116),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1364,Z5258,Z1364,Z1364⟩,⟨(R Z2239 u108 108),Z5637,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3033,Z6412,Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4352,Z7522,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5351,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2440,(R Z5744 u60 60),Z2440,Z2440⟩,⟨(R u120 Z3304 120),(R Z6604 u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z981,Z4510,(R (R Z7716 u92 92) u108 108),Z981⟩,⟨(R Z1814 u103 103),Z5442,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z5966,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3555,Z6840,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,Z7129,(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z4732,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R Z5561 u103 103),Z2083,Z2083⟩,⟨Z2942,(R Z6192 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z459,Z4247,Z7315,Z459⟩,⟨(R Z1408 u92 92),(R (R Z5289 u60 60) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5661,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3079,(R Z6500 u92 92),Z3079,Z3079⟩⟩,⟨⟨Z776,(R Z4391 u103 103),(R Z7545 u64 64),Z776⟩,⟨(R u93 Z1583 93),Z5372,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),(R Z5776 u60 60),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R Z6651 u64 64) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z999,Z4547,(R (R Z7748 u108 108) u116 116),Z999⟩,⟨Z1831,Z5462,Z1831,Z1831⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6004 u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3616,Z6887,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R Z7003 u116 116),(R u65 Z29 65)⟩,⟨(R u29 Z1051 29),(R Z4628 u103 103),(R Z7778 u108 108),(R u29 Z1051 29)⟩,⟨(R u45 Z1886 45),Z5497,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2771 120),(R Z6058 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7179,(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z5217,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z5591,Z2171,Z2171⟩,⟨Z2989,Z6276,Z2989,Z2989⟩⟩,⟨⟨(R Z533 u12 12),Z4289,(R Z7364 u116 116),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),Z5316,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R Z5699 u60 60),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3205,Z6550,Z3205,Z3205⟩⟩,⟨⟨Z908,Z4444,(R Z7611 u64 64),Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5405 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z5836 u60 60) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3430,(R Z6720 u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7057 u92 92),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),Z4666,(R Z7804 u116 116),(R u24 Z1111 24)⟩,⟨(R u102 Z1971 102),Z5519,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2807,Z6106,Z2807,Z2807⟩⟩,⟨⟨(R u8 Z309 8),Z3946,(R (R Z7241 u92 92) u108 108),(R u8 Z309 8)⟩,⟨Z1343,(R Z5239 u103 103),Z1343,Z1343⟩,⟨Z2210,Z5612,Z2210,Z2210⟩,⟨Z3019,(R Z6374 u108 108),Z3019,Z3019⟩⟩,⟨⟨Z554,Z4328,(R Z7490 u92 92),Z554⟩,⟨(R u29 Z1504 29),(R Z5337 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),(R (R Z5729 u60 60) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3291,Z6584,Z3291,Z3291⟩⟩,⟨⟨Z957,Z4471,(R (R Z7698 u92 92) u108 108),Z957⟩,⟨Z1774,(R Z5428 u60 60),Z1774,Z1774⟩,⟨(R u113 Z2555 113),(R Z5861 u60 60),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3495,(R Z6799 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R Z7100 u108 108),(R u1 Z100 1)⟩,⟨(R u24 Z1158 24),Z4703,(R Z7848 u64 64),(R u24 Z1158 24)⟩,⟨Z2001,(R Z5539 u60 60),Z2001,Z2001⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z6148 u116 116),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4216,(R (R Z7277 u64 64) u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1370,(R Z5265 u60 60),Z1370,Z1370⟩,⟨Z2244,Z5642,Z2244,Z2244⟩,⟨Z3038,Z6420,Z3038,Z3038⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4362,Z7531,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z5357,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5751 u60 60),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u120 Z3308 120),Z6614,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z986,(R Z4522 u103 103),(R Z7725 u92 92),Z986⟩,⟨Z1819,Z5447,Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z5978,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,Z6848,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3821,Z7137,(R u8 Z160 8)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5196,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2116 109),Z5567,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2963,(R Z6206 u108 108),Z2963,Z2963⟩⟩,⟨⟨(R u14 Z477 14),Z4254,Z7323,(R u14 Z477 14)⟩,⟨Z1412,(R Z5295 u60 60),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z5667,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3102 u92 92) u108 108) u116 116),(R (R Z6512 u92 92) u116 116),(R (R (R Z3102 u92 92) u108 108) u116 116),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4396,(R Z7552 u116 116),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1593 93),Z5377,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z5781,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3337,(R Z6658 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z1003,Z4551,(R Z7752 u108 108),Z1003⟩,⟨Z1835,Z5468,Z1835,Z1835⟩,⟨(R u49 Z2688 49),Z6012,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3632,(R Z6895 u116 116),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38106 ok38106)
