import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s38854 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473693) (lf 8707800032884510294036) (lf 548869)) (node (lf 127005338443943) (lf 954870335466537012) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 8264925063722461151272) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 140754333843470) (lf 827459) (lf 827459))) (node (node (lf 110510650499207) (lf 3408215) (lf 140753461166112) (lf 110510650499207)) (node (lf 96218744414351) (lf 1008922871206674499) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 900825483422728236) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 1130512371275055172) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957261) (lf 878294295977984016) (lf 17181474884) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 9297942718657935556624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329702032) (lf 9371909855430677545006) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880275) (lf 81372987424776) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038684136980500) (lf 107213658357800) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 1548349) (lf 1144000075715149852) (lf 1548349) (lf 1548349)) (node (lf 680011) (lf 9298077853035035983936) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 7305649320498383061004) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597587) (lf 3391797) (lf 114359276273686) (lf 1597587)) (node (lf 3825541159) (lf 963877534855512118) (lf 3825541159) (lf 3825541159)) (node (lf 963880284776317062) (lf 7527136365566029725736) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 16845553686) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3490145) (lf 8781541981979301953572) (lf 13624270987)) (node (lf 3154452497) (lf 1135030264486920288) (lf 3154452497) (lf 3154452497)) (node (lf 121509793800333) (lf 1008922871206674476) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501035) (lf 1130534361642156102) (lf 8389501035) (lf 8389501035))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 1153049061244076102) (lf 10134659219)) (node (lf 135801968418967) (lf 9297978747454954586128) (lf 135801968418967) (lf 135801968418967)) (node (lf 46734814781461) (lf 9298023803242437673012) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 90169080578056) (lf 16443547861) (lf 16443547861))) (node (node (lf 120958896808076) (lf 1134999476013858856) (lf 120958896808076) (lf 120958896808076)) (node (lf 16980091037) (lf 9297969746852769595420) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 7896161338824648720460) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 1153035863212032012) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 1071947978161569824) (lf 11074117765)) (node (lf 101716168335525) (lf 963877535526600768) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101532530700077023240) (lf 9298113868637915480104) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443580645) (lf 138005084799008) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3228021) (lf 8707745999584586399782) (lf 112709673787531)) (node (lf 3691421747) (lf 8264843985735028801552) (lf 3691421747) (lf 3691421747)) (node (lf 12322920481182422974478) (lf 9297969756748374245422) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 138554371768524) (lf 16846258284) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 99516339626117) (lf 89620667007004) (lf 130857453863016) (lf 99516339626117)) (node (lf 11511056563710617616424) (lf 8265060158517142978576) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9003002017000365523092) (lf 9298167918430513791028) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 8707745983091911983112) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509830161) (lf 123156241842220) (lf 6509830161) (lf 6509830161)) (node (lf 1564847) (lf 9371810766343270563868) (lf 1564847) (lf 1564847)) (node (lf 14832738461) (lf 1130480481410842632) (lf 14832738461) (lf 14832738461)) (node (lf 17249067201) (lf 107761669537806) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355786375) (lf 3440973) (lf 1062963868517138464) (lf 13355786375)) (node (lf 1400875) (lf 1144024264971190339) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747592) (lf 819754091852234796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986798663) (lf 16845684774) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956875) (lf 3506557) (lf 8707800052675719594040) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 864770297587662864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 9371810776238875213870) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976937) (lf 1130537662861443182) (lf 7449976937) (lf 7449976937))) (node (node (lf 12282159239) (lf 918820090991370268) (lf 12282159239) (lf 12282159239)) (node (lf 516147) (lf 7527028272577902870556) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 8265060179407863906358) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249001657) (lf 1153052355618258952) (lf 17249001657) (lf 17249001657))) (node (node (lf 125905424130181) (lf 954870335063883822) (lf 125905424130181) (lf 125905424130181)) (node (lf 614467) (lf 9298167905236374257692) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 1130493675819008012) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 9932374036) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 134150351650836) (lf 1138821)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 7379508369780556333096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 548899) (lf 1130494775867523092) (lf 548899) (lf 548899))) (node (node (lf 110512261111941) (lf 3539287) (lf 8560036937906308562980) (lf 110512261111941)) (node (lf 131403384938639) (lf 1135023667417153620) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1008911876090232876) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 1130531062973005892) (lf 15638241449) (lf 15638241449))) (node (node (lf 5436088337) (lf 783715955024183312) (lf 1153051260133146692) (lf 5436088337)) (node (lf 65424767508519) (lf 7379508356586416799760) (lf 65424767508519) (lf 65424767508519)) (node (lf 7718232147) (lf 7084369478396991160372) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 82472499068936) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 819747502097350696) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 7379481341585722294300) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 9371900858127027437632) (lf 1810635) (lf 1810635)) (node (lf 68727329366109) (lf 91268860657676) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 17181098006) (lf 2483101701)) (node (lf 57728185999399) (lf 1135007169977540662) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 9371810772940340330536) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 138001863180320) (lf 1597603) (lf 1597603))) (node (node (lf 42333143932939) (lf 3195235) (lf 130852890460196) (lf 42333143932939)) (node (lf 385041) (lf 1144052852273938499) (lf 385041) (lf 385041)) (node (lf 8707800064226900869260) (lf 1135024762163740716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 13959299099) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 963849490866397200) (lf 129756331606096) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7822284257551779889168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262509879316) (lf 9298059832039456702516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461493) (lf 1153011673687425032) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12751913102) (lf 107214463729708) (lf 12751913102) (lf 12751913102)) (node (lf 4362592303) (lf 7527091322972686172188) (lf 4362592303) (lf 4362592303)) (node (lf 6241820701) (lf 9371909871923351961676) (lf 6241820701) (lf 6241820701)) (node (lf 115457101795695841518534718) (lf 135249326424076) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 1044936275599491104) (lf 13221798021)) (node (lf 128105521160359) (lf 1135012667535679552) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 9371954888128416448552) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1130512369127571492) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479126669) (lf 3211639) (lf 8707800042780114944038) (lf 112710479126669)) (node (lf 12148170899) (lf 6420223621556246741008) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 7527091332868290822190) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 16846340214) (lf 8523735087) (lf 8523735087))) (node (node (lf 810733704834072708) (lf 783712101566103580) (lf 134156257230956) (lf 810733704834072708)) (node (lf 106115288719529) (lf 9298113855443775946768) (lf 106115288719529) (lf 106115288719529)) (node (lf 47834326425623) (lf 7527136373262611120182) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 114358336749576) (lf 16577781975) (lf 16577781975))) (node (node (lf 319523) (lf 138546787147820) (lf 319523) (lf 319523)) (node (lf 4362543137) (lf 9298059818845317169180) (lf 4362543137) (lf 4362543137)) (node (lf 6510338135) (lf 1130504670667014152) (lf 6510338135) (lf 6510338135)) (node (lf 141304224555201) (lf 127552879132686) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 15838576672) (lf 11208417415)) (node (lf 1053937981793255562) (lf 954875284275494988) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772262603) (lf 954862082686615596) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745239183) (lf 3408255) (lf 17181376568) (lf 11745239183)) (node (lf 134702322573461) (lf 963849490866208784) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 9298059828740921819182) (lf 6510223433) (lf 6510223433)) (node (lf 909417) (lf 5239505895649074839560) (lf 909417) (lf 909417))) (node (node (lf 963870385950048390) (lf 954870333855924252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 9297915703657241051164) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 999917328870719638) (lf 9371909859828724056118) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443580601) (lf 666609712812425228) (lf 16443580601) (lf 16443580601))) (node (node (lf 1026913085091496068) (lf 1135002771931029550) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663171) (lf 810740295393443880) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600452128) (lf 16845471756) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326217) (lf 1098959680723746836) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1153052356423565332) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1144013269854871604) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839069255) (lf 9297969753449839362088) (lf 5839069255) (lf 5839069255)) (node (lf 1990885) (lf 16845537300) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3473755) (lf 101166076067876) (lf 7379454313395251101828)) (node (lf 1071961176664260750) (lf 1008923970718318659) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1008916274136809516) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 1130538759554515012) (lf 7315742795) (lf 7315742795))) (node (node (lf 114908697059465) (lf 819744752043212816) (lf 1153035867104346182) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 9297969740255699828752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309199059) (lf 8264961099116549947444) (lf 16309199059) (lf 16309199059)) (node (lf 16980549875) (lf 828737101985218568) (lf 16980549875) (lf 16980549875))) (node (node (lf 85837127663781805736280084) (lf 900827139132686376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 8264925057125391384604) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 9298167925027583557696) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 8707691942095406694412) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 1044925280483049504) (lf 2483200005)) (node (lf 7046766629) (lf 918839888039215168) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874311) (lf 9298059825442386935848) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258181) (lf 138002668584992) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3211625) (lf 8707908128071660404772) (lf 42334217707533)) (node (lf 4362444817) (lf 6420169578360718196752) (lf 4362444817) (lf 4362444817)) (node (lf 6376005703) (lf 1144052852273938476) (lf 6376005703) (lf 6376005703)) (node (lf 68726792233005) (lf 1130533262801600592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3556941843) (lf 1134996725959720976) (lf 17181573200) (lf 3556941843)) (node (lf 35737953558581) (lf 9371810759746200797200) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112149942421) (lf 9298077846437966217268) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 122058542596238) (lf 105557613084716) (lf 122058542596238) (lf 122058542596238)) (node (lf 8523341871) (lf 9297978754052024352796) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 9298167936022699835476) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099734106334) (lf 1153052355886694412) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 13153894432) (lf 2617368583)) (node (lf 128104447385737) (lf 1144021520621748288) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 864786790262095916) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1130534359360454692) (lf 15369543845) (lf 15369543845))) (node (node (lf 918813498284261508) (lf 3449251) (lf 134151559610406) (lf 918813498284261508)) (node (lf 16308920467) (lf 7822176171160722800656) (lf 16308920467) (lf 16308920467)) (node (lf 5436448785) (lf 9297978763947629002798) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485231) (lf 1130533264412213352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230220957683957892) (lf 878300893853155356) (lf 17181818990) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 9371909838938003128336) (lf 12953526453) (lf 12953526453)) (node (lf 12618104422856248672278) (lf 9371810780636921724982) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310421687) (lf 129751499767816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 139651063988268) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 9371864809538799108124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8523604055) (lf 9127026696) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 1153049057485979662) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4899020807) (lf 3490127) (lf 2097184) (lf 4899020807)) (node (lf 7315234853) (lf 1008918473160097859) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 1144013269854748716) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 891813885987192859) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 3539327) (lf 114362363281476) (lf 1187857)) (node (lf 103915996881045) (lf 6641611572038928285712) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 8265060175009817395246) (lf 123709085556937) (lf 123709085556937)) (node (lf 893009) (lf 8707493781512778776584) (lf 893009) (lf 893009))) (node (node (lf 2214780937) (lf 1008913529384468508) (lf 2214780937) (lf 2214780937)) (node (lf 2056381) (lf 819740897712635932) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 7527172407557188288576) (lf 778333) (lf 778333)) (node (lf 140753999134904) (lf 828739301008474124) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412128261) (lf 918826688060948520) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345474257) (lf 1130538755796418572) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244303) (lf 8560027921910960783380) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 8781478923887937257494) (lf 1204363)) (node (lf 2751782949) (lf 900827140072210486) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 8264961092519480180776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 140747420688404) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3375457) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 4362461229) (lf 1144031961552699459) (lf 4362461229) (lf 4362461229)) (node (lf 130306960662733) (lf 1008918473160097836) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040943819) (lf 13288562758) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 878307490117713936) (lf 134153707094086) (lf 936828446616682632)) (node (lf 93696104730988573316399126) (lf 7527091316375616405520) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309182611) (lf 7527136372163099492404) (lf 16309182611) (lf 16309182611)) (node (lf 134706483601589) (lf 1062924286098145288) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121506572181645) (lf 963877533915988008) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 7379508363183486566428) (lf 12953559197) (lf 12953559197)) (node (lf 1126021967398977738) (lf 8265096218100487585864) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445872513900345131196) (lf 8707754992490189996044) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 828753594659684384) (lf 10000343173)) (node (lf 3825541129) (lf 954868679756505152) (lf 3825541129) (lf 3825541129)) (node (lf 44535120437257) (lf 8265060171711282511912) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 138004547862560) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3408241) (lf 101166210285606) (lf 42334217805837)) (node (lf 532521) (lf 7379400270195359711248) (lf 532521) (lf 532521)) (node (lf 7449698375) (lf 7527082325669036064814) (lf 7449698375) (lf 7449698375)) (node (lf 138554371817700) (lf 1130538760359821392) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 46732801187861) (lf 1143993478645571600) (lf 8781713142954398154832) (lf 46732801187861)) (node (lf 3825655849) (lf 9298059812248247402512) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269653364932) (lf 9298113875234985246772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798732086116386390070) (lf 8560117987306438590472) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 35736342732817) (lf 116559171977260) (lf 35736342732817) (lf 35736342732817)) (node (lf 17114341567) (lf 7822284264148849655836) (lf 17114341567) (lf 17114341567)) (node (lf 14832804045) (lf 137998641618964) (lf 14832804045) (lf 14832804045)) (node (lf 17249067261) (lf 1062927584633028622) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4765048839) (lf 3424585) (lf 13288128544) (lf 4765048839)) (node (lf 1044928033423917192) (lf 1008916274136809539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249747652) (lf 963865983540641836) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 3391869) (lf 1153051258119880742) (lf 1171471)) (node (lf 64325255864357) (lf 9371702673355143708688) (lf 64325255864357) (lf 64325255864357)) (node (lf 794705) (lf 7822284274044454305838) (lf 794705) (lf 794705)) (node (lf 131407344877742) (lf 1071986461069115419) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5838921751) (lf 864776894858919964) (lf 1153052362060709992) (lf 5838921751)) (node (lf 516157) (lf 756690502258327580) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 9298059833138968330294) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001717) (lf 17180983304) (lf 17249001717) (lf 17249001717))) (node (node (lf 88255274378863047984037892) (lf 864786790463569966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 9371900838335818137628) (lf 140750441906360) (lf 140750441906360)) (node (lf 1843423) (lf 1130533257969762312) (lf 1843423) (lf 1843423)) (node (lf 3449251) (lf 828743699054985236) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899086345) (lf 3424597) (lf 140753058463776) (lf 4899086345)) (node (lf 3154436111) (lf 1144026463994478659) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162573) (lf 963870381587218476) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1130531062167699512) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957263) (lf 734172510832263184) (lf 129755526299716) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 7527055287578597376016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 9298113871936450363438) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 78074452492296) (lf 7852679251) (lf 7852679251))) (node (node (lf 3825475605) (lf 1144003926019784732) (lf 3825475605) (lf 3825475605)) (node (lf 1466539) (lf 954848888547016732) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 9371846814931498893376) (lf 761883) (lf 761883)) (node (lf 2056315) (lf 1062926485121400844) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120682653817520134) (lf 918833290969448500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 1134999473395957800) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 1130512367651176462) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424537) (lf 8707691946493453205524) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548875) (lf 3490077) (lf 127553281785876) (lf 548875)) (node (lf 127005875314855) (lf 963869282075697204) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 9371729708147047514152) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 81372115107860) (lf 843843) (lf 843843))) (node (node (lf 110512261111943) (lf 3424599) (lf 140753863868448) (lf 110512261111943)) (node (lf 131403384971431) (lf 1008922877850550356) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 918839882200645676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 1130517868833275972) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731785) (lf 89619861700624) (lf 8707908145663846449220) (lf 2214731785)) (node (lf 9002857885867424645268) (lf 9371729694952907980816) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229187940496) (lf 9298167915131978907694) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 8707529810309797806088) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261038684136980488) (lf 783718705078321192) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 4362575925) (lf 6641611578635998052380) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 9371864829330008408128) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 90169349013516) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 127553416003606) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1008906378532118582) (lf 2751782921) (lf 2751782921)) (node (lf 1035937878814244998) (lf 7822284270745919422504) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 1130531059885998102) (lf 1925283) (lf 1925283))) (node (node (lf 909820592747806859) (lf 3514795) (lf 114360215797796) (lf 909820592747806859)) (node (lf 385065) (lf 1144037459110920259) (lf 385065) (lf 385065)) (node (lf 130305886822541) (lf 1135023662652096556) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 1130537660177088582) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 954852740864573456) (lf 8781713137456840015942) (lf 12013707411)) (node (lf 135801968320663) (lf 9371765723749927010320) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 9371810779537410097204) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 8560027915313891016712) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651824268) (lf 1144006675268616232) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1135012671898681500) (lf 9371756723147742019612) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 6510321693) (lf 9298113888429124780108) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529118) (lf 127552744914956) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 140748628738080) (lf 13221601413)) (node (lf 92919941079177) (lf 1008911876090257472) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532530700077006856) (lf 8265105207707556298792) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241477) (lf 138005219033120) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3277173) (lf 108862791794726) (lf 112710479093899)) (node (lf 3691405331) (lf 9297861653864642740240) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407054862) (lf 9371756733043346669614) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1957999) (lf 15972810779) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 85766403620892) (lf 135255500439656) (lf 117108525670533)) (node (lf 106115288719541) (lf 9298077826646756917264) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653250196) (lf 9371954894725486215220) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783975) (lf 1153029265873731592) (lf 17114783975) (lf 17114783975))) (node (node (lf 6510092321) (lf 123151745310764) (lf 6510092321) (lf 6510092321)) (node (lf 17114325167) (lf 7822320292945868685340) (lf 17114325167) (lf 17114325167)) (node (lf 16980353181) (lf 137997836353544) (lf 16980353181) (lf 16980353181)) (node (lf 141304358772929) (lf 108861181181966) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 1071971067906097184) (lf 10134610055)) (node (lf 3154485291) (lf 1144024269602144328) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249731208) (lf 864790088797028396) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798631) (lf 1130531060959739942) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387275) (lf 3539325) (lf 127555697705016) (lf 96216999387275)) (node (lf 93091568025198314593337364) (lf 900799095143497744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 7527172397661583638574) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 1130538762373087342) (lf 7449976913) (lf 7449976913))) (node (node (lf 14429642887) (lf 918841536836894748) (lf 14429642887) (lf 14429642887)) (node (lf 516123) (lf 7822176177757792567324) (lf 516123) (lf 516123)) (node (lf 135804653068439) (lf 9298077847537477845046) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577798329) (lf 7674485122781442850828) (lf 16577798329) (lf 16577798329))) (node (node (lf 125906229436549) (lf 1008901980485607470) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 9371954881531346681884) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 1130504670935449612) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 1044916484389994516) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 17181081620) (lf 1204357)) (node (lf 127005338427527) (lf 1135006073083625524) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670170696942895236) (lf 7822230227550390878248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1130504671472320532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261177481) (lf 3359067) (lf 8707610890496253411364) (lf 110512261177481)) (node (lf 855780147877691534) (lf 1144030864524427348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 1135012667535654956) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638012073) (lf 1130533261996294212) (lf 15638012073) (lf 15638012073))) (node (node (lf 82209907356971112272592904) (lf 810727101253836816) (lf 1153052359644790852) (lf 82209907356971112272592904)) (node (lf 65424767508503) (lf 7527082309176361648144) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839151123) (lf 7379517383576880857140) (lf 5839151123) (lf 5839151123)) (node (lf 68727329169461) (lf 8781325793804024987656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143888187405) (lf 864783498371137576) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074925) (lf 7527055294175667142684) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 8265105220901695832128) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 8707610877302113878028) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 747687700647411744) (lf 4630585349)) (node (lf 57727112241161) (lf 1144014369366499382) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 7527172394363048755240) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 108856349032475) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217674763) (lf 3309923) (lf 134151425392676) (lf 42334217674763)) (node (lf 4362444841) (lf 1144052856904466556) (lf 4362444841) (lf 4362444841)) (node (lf 8707854109071898132620) (lf 1144031961552699436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 16846028880) (lf 7315497005) (lf 7315497005))) (node (node (lf 945853788350218387) (lf 963877532305375248) (lf 130855843250256) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 7896071233846752313360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308434414017740820) (lf 9371846808334429126708) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664330421) (lf 6789149491433807593480) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14899396750) (lf 100066497314860) (lf 14899396750) (lf 14899396750)) (node (lf 8523358271) (lf 7822239228152575868956) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 9298167931624653324364) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 17181016076) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 1062950674377408544) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 1135014321366990912) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 9372080988917983051816) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 16845668388) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093893) (lf 3252619) (lf 127554489745446) (lf 112710479093893)) (node (lf 16308936883) (lf 6641584550441164013584) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 7822239238048180518958) (lf 5436448841) (lf 5436448841)) (node (lf 909359) (lf 2097179) (lf 909359) (lf 909359))) (node (node (lf 954848892909928580) (lf 878297595318222876) (lf 135255768875116) (lf 954848892909928580)) (node (lf 12953526455) (lf 9371900831738748370960) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 7896071254737473241142) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 8707800026287440527368) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 138551552344108) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568160) (lf 7822338307344378200092) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 794719) (lf 1130511267736879112) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 129751902421006) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 15972810784) (lf 13355901063)) (node (lf 3020251149) (lf 963882476215304259) (lf 3020251149) (lf 3020251149)) (node (lf 13758980235) (lf 963869282075574316) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 3441023) (lf 9003074058645175894072) (lf 11745222795)) (node (lf 101716973625493) (lf 1008885487811002384) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 9371846805035894243374) (lf 53331750363153) (lf 53331750363153)) (node (lf 909393) (lf 630578716770140168) (lf 909393) (lf 909393))) (node (node (lf 2214780949) (lf 963856087936163868) (lf 2214780949) (lf 2214780949)) (node (lf 1564861) (lf 9371702679952213475356) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951382) (lf 9298167919530025418806) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248886969) (lf 8707529812508821061644) (lf 17248886969) (lf 17248886969))) (node (node (lf 8412526037914533249156) (lf 1135014320159031342) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 819747494782402600) (lf 1728707) (lf 1728707)) (node (lf 1585320401457250336) (lf 1130531059214909452) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244301) (lf 140747420729364) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 828744798566613014) (lf 1204359)) (node (lf 8486322021408760414342) (lf 864791194952532022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912811079) (lf 9371756729744811786280) (lf 6912811079) (lf 6912811079)) (node (lf 1876163) (lf 1130534358286712852) (lf 1876163) (lf 1876163))) (node (node (lf 900812293645844612) (lf 3490139) (lf 8560118002699601379364) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 1008923977362178134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 1144024264971190316) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 140754334285892) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697043081) (lf 819734301515366416) (lf 127556637229126) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 9371756716550672252944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916691) (lf 9297978767246163886132) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 936823494652723208) (lf 16443662549) (lf 16443662549))) (node (node (lf 85837127663781805736280076) (lf 918826688060915747) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 9297942725255005323292) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 9371954901322555981888) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 107761535320076) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 1062939679260966944) (lf 4630683653)) (node (lf 31338833158153) (lf 918839882200670272) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 9371846801737359360040) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258149) (lf 262171) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957888517) (lf 3309929) (lf 1153049058962374692) (lf 24740957888517)) (node (lf 532525) (lf 6641530507245635469328) (lf 532525) (lf 532525)) (node (lf 7449747527) (lf 6715425586424339398702) (lf 7449747527) (lf 7449747527)) (node (lf 139104127639757) (lf 1071971067906097179) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3557007381) (lf 1134986279256612880) (lf 8707908152260916215888) (lf 3557007381)) (node (lf 31339772813353) (lf 7527172381168909221904) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 9371864822732938641460) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975260727) (lf 9002758780282980319240) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2214830097) (lf 107215269134380) (lf 2214830097) (lf 2214830097)) (node (lf 12953575607) (lf 9371765730346996776988) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 9298167937122211463254) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099733975230) (lf 1153055654421626892) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 1062957271447273504) (lf 4764852231)) (node (lf 128105521160329) (lf 918844288233209928) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 900815587817930796) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 1130537657895387172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918820095555379338) (lf 3187075) (lf 135251071254566) (lf 918820095555379338)) (node (lf 8929043885775664726162) (lf 7895963147455695224848) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 9371765740242601426990) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 1130534363923857512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248516) (lf 819740898585133084) (lf 17181868148) (lf 954862087519248516)) (node (lf 12416622761) (lf 9298167898639304491024) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419007622332438) (lf 7527172402059630149686) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310323415) (lf 130851011411976) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 7896161312436369653788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1040479) (lf 9127813128) (lf 1040479) (lf 1040479)) (node (lf 3293443) (lf 6789077440436839301140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1140924421) (lf 3162451) (lf 1062977062656868384) (lf 1140924421)) (node (lf 7315234829) (lf 1008918479804039244) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710733) (lf 864791188308672556) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 1130512370469748792) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 117660831105059) (lf 8707800059272789360708) (lf 1140973581)) (node (lf 134702859460773) (lf 6715398548333900709904) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912724066449) (lf 9298077843139431333934) (lf 114912724066449) (lf 114912724066449)) (node (lf 860241) (lf 1152998479547695112) (lf 860241) (lf 860241))) (node (node (lf 3825475607) (lf 1134996726765027356) (lf 3825475607) (lf 3825475607)) (node (lf 1564851) (lf 864776894657429532) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 7822320312737077985344) (lf 761939) (lf 761939)) (node (lf 135256306679992) (lf 882782497342226444) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 88858040197222780681601030) (lf 819754092724666420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 954855485616783400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1130494775464869902) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 8707601874500905631764) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 107762206408726) (lf 1335435)) (node (lf 31338833174565) (lf 918834384642531382) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 9297978760649094119464) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 140747421474836) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3408225) (lf 108862657576996) (lf 9597722763)) (node (lf 3154485265) (lf 1144031966183538774) (lf 3154485265) (lf 3154485265)) (node (lf 121510062301325) (lf 1135019264605519916) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 16845946950) (lf 16040943787) (lf 16040943787))) (node (node (lf 114358941237388) (lf 900799095143686160) (lf 135253218738246) (lf 114358941237388)) (node (lf 101717107957911) (lf 7822239221555506102288) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929188018558074372242) (lf 7822284277342989189172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549861) (lf 140746615422984) (lf 16980549861) (lf 16980549861))) (node (node (lf 103364630315148) (lf 1008898686447255592) (lf 103364630315148) (lf 103364630315148)) (node (lf 16980123837) (lf 7527082315773431414812) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 8265105225299742343240) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 1153030365653811212) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11140382752) (lf 11074084997)) (node (lf 7046897705) (lf 954870336271843392) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 9298077839840896450600) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 130849265942555) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 8560118003799113007142) (lf 80999653353768227677749252)) (node (lf 335889) (lf 7526974222785304559632) (lf 335889) (lf 335889)) (node (lf 7449665551) (lf 7822230230848925761582) (lf 7449665551) (lf 7449665551)) (node (lf 130307833233612) (lf 15570108443) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339626131) (lf 1144021517400522768) (lf 1153051260938453072) (lf 99516339626131)) (node (lf 4362543157) (lf 9371846788543219826704) (lf 4362543157) (lf 4362543157)) (node (lf 990909030104334484) (lf 9371900851529957670964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798700558169410289718) (lf 8707691939896383438856) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 53328528777233) (lf 116553870237740) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819292335) (lf 7896071240443822080028) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 16844587035) (lf 16980353237) (lf 16980353237)) (node (lf 141304359002337) (lf 90169483231246) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 140750776483872) (lf 9597689991)) (node (lf 8560118005452542083208) (lf 1008916280780783688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 936859236700815496) (lf 1008901980485435436) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973579) (lf 3416479) (lf 107764488110136) (lf 1140973579)) (node (lf 64325255864341) (lf 783705503087034384) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 7896071250339426730030) (lf 6510223377) (lf 6510223377)) (node (lf 139654017663150) (lf 1130534364192292972) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 1153052362329145452) (lf 12282159251)) (node (lf 499763) (lf 6641584557038233780252) (lf 499763) (lf 499763)) (node (lf 118211661586583) (lf 9371846809433940754486) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896681) (lf 8707908112678497615880) (lf 16577896681) (lf 16577896681))) (node (node (lf 88255274414891845003001860) (lf 900827139535339566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 8265105201110486532124) (lf 1597507) (lf 1597507)) (node (lf 17114587351) (lf 1130534357481406472) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 882786895388737556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899282953) (lf 3473749) (lf 1071986461069115424) (lf 4899282953)) (node (lf 7449468967) (lf 1144026468625399884) (lf 7449468967) (lf 7449468967)) (node (lf 59928551661581) (lf 1008906378532012076) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1130533261190987832) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 18143082815497) (lf 702640711203520528) (lf 130855037943876) (lf 18143082815497)) (node (lf 9002857885867424759972) (lf 7822203192758487072784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 9371900848231422787630) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896691) (lf 6051198663690790535176) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825377289) (lf 1144000075715338268) (lf 3825377289) (lf 3825377289)) (node (lf 2056371) (lf 963856087935975452) (lf 2056371) (lf 2056371)) (node (lf 778323) (lf 7822338327135587500096) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 1071933684510359564) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120685952352403462) (lf 918833285130903604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 1144006672784916520) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589668560) (lf 16845488142) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375389) (lf 107762072190996) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 129752305074196) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 1008905283517022260) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172896167502018) (lf 6715425583125804515368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 137998641659924) (lf 876611) (lf 876611))) (node (node (lf 92918464454789) (lf 3473751) (lf 6789149506826970382372) (lf 92918464454789)) (node (lf 131403384971407) (lf 1135023665269669972) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 954868679756480556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 13153894427) (lf 15638257833) (lf 15638257833))) (node (node (lf 44532435656713) (lf 79169333854224) (lf 1153049061109858372) (lf 44532435656713)) (node (lf 1499191) (lf 6715425569931664982032) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9371954891426951331886) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 675614713043927048) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261038684136964104) (lf 878297596123529256) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 4362575917) (lf 6715398554930970476572) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 8265096213702441074752) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 8707601870102859120652) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3522869) (lf 129752439291926) (lf 872488965)) (node (lf 7046766631) (lf 1008913531129298998) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 8265006128515753967656) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 137999715434528) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3539297) (lf 127554355527716) (lf 1155085)) (node (lf 4362461201) (lf 1144037463741677664) (lf 4362461201) (lf 4362461201)) (node (lf 8707854109071898132676) (lf 1144030862041055276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 1130538759688732742) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 954842291477438480) (lf 1153052359779008582) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 7379562399781945344016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879364) (lf 7822320306140008218676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443416757) (lf 8707601867903835865096) (lf 16443416757) (lf 16443416757))) (node (node (lf 12819030159) (lf 95668450738220) (lf 12819030159) (lf 12819030159)) (node (lf 1564735) (lf 7084369465202851627036) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 9371900864724097204300) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 129751768203276) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 936849882931986464) (lf 11074183301)) (node (lf 128104447402149) (lf 1008913531800387648) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 9298122875837170237480) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 1130494776941264932) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 3309941) (lf 114360350015526) (lf 86321394720901)) (node (lf 7717969971) (lf 9371648630159615164432) (lf 7717969971) (lf 7717969971)) (node (lf 12322920488879407022094) (lf 7084369475098456277038) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 909419) (lf 16846274670) (lf 909419) (lf 909419))) (node (node (lf 117110136348821) (lf 107212853051420) (lf 17181769832) (lf 117110136348821)) (node (lf 101717107974313) (lf 9371864802941729341456) (lf 101717107974313) (lf 101717107974313)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 108860778528776) (lf 17114783959) (lf 17114783959))) (node (node (lf 53330676293649) (lf 123158389325868) (lf 53330676293649) (lf 53330676293649)) (node (lf 2089151) (lf 7896107269240841109532) (lf 2089151) (lf 2089151)) (node (lf 9298167940976408625308) (lf 1130493675550572552) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050849) (lf 114358739402766) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 140751447654432) (lf 11208351879)) (node (lf 11745452171) (lf 954875282128011340) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 900818886352863276) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3359103) (lf 129754720993336) (lf 9731956871)) (node (lf 99517816152213) (lf 918813493921415184) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 7822320302841473335342) (lf 53331750395921) (lf 53331750395921)) (node (lf 909421) (lf 140753461166107) (lf 909421) (lf 909421))) (node (node (lf 14429905047) (lf 954852741669879836) (lf 14429905047) (lf 14429905047)) (node (lf 1007679) (lf 7895963154052764991516) (lf 1007679) (lf 1007679)) (node (lf 135804116066455) (lf 9371864823832450269238) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985321) (lf 78074720927756) (lf 17248985321) (lf 17248985321))) (node (node (lf 810740302977712260) (lf 1008913530592428078) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1614019) (lf 9372080982320913285148) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600452128) (lf 1130511268005314572) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211529) (lf 1062930883167911956) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 8781713109969049321492) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1135006070465912884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 7896017203845363302440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1130511268542185492) (lf 1892581) (lf 1892581))) (node (node (lf 756683911430455428) (lf 3391835) (lf 9002758795676143108132) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 1144030862041055299) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1144019866924613676) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 1130534361507938372) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 810737552788455440) (lf 114362497499206) (lf 79724190736521)) (node (lf 65424633159703) (lf 7822230214356251344912) (lf 65424633159703) (lf 65424633159703)) (node (lf 102158438002440724053245970) (lf 7527091336166825705524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798452) (lf 738665108095631368) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85835946946058649289785356) (lf 878307491728326696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074909) (lf 7822203199355556839452) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 9298122889031309770816) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 1153012773467504652) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 828752495148040224) (lf 2483134469)) (node (lf 3825541157) (lf 900825483422752832) (lf 3825541157) (lf 3825541157)) (node (lf 57729259987013) (lf 7822320299542938452008) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 138001997414432) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3342691) (lf 135250937036836) (lf 24740957921293)) (node (lf 3020234769) (lf 6198808649475800924176) (lf 3020234769) (lf 3020234769)) (node (lf 8707854107422429315212) (lf 1135030259721961516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429645) (lf 1130531063778312272) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1220629) (lf 1008885487811190800) (lf 134154378182736) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8265006115321614434320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509764628) (lf 7822338320538517733428) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 134705544077493) (lf 91268592222216) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14899724438) (lf 105557411594275) (lf 14899724438) (lf 14899724438)) (node (lf 4228309039) (lf 7896026204447548293148) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 9371954907919625748556) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887647) (lf 8707908114877520871436) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 140749836845088) (lf 2617319431)) (node (lf 101716168319113) (lf 1144019869408149568) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 810743593928343596) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1130531060825522212) (lf 16443547845) (lf 16443547845))) (node (node (lf 702640716170477700) (lf 3277175) (lf 129753513033766) (lf 702640716170477700)) (node (lf 12282388627) (lf 7084306408210998558736) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 7896026214343152943150) (lf 6510223437) (lf 6510223437)) (node (lf 8523735143) (lf 2097275) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087519248530) (lf 810737553593761820) (lf 17181802604) (lf 954862087519248530)) (node (lf 12416639145) (lf 8265105194513416765456) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856248672326) (lf 8265006136212335362102) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 1153035862943596552) (lf 16577650871) (lf 16577650871))) (node (node (lf 1368227) (lf 139648916504620) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 7896125283639350624284) (lf 141300197728441) (lf 141300197728441)) (node (lf 8523620447) (lf 1130512367248523272) (lf 8523620447) (lf 8523620447)) (node (lf 1157564759124213952) (lf 130851414065166) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 16375513120) (lf 13356032135)) (node (lf 59926403964965) (lf 963882483530252364) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 1008905279020367916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257831) (lf 140754334040102) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 3473791) (lf 108864805060676) (lf 11745222791)) (node (lf 134702591025317) (lf 1134986279256424464) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 7822338317239982850094) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 7674476113383164837896) (lf 7315726417) (lf 7315726417))) (node (node (lf 1543675913) (lf 1008895937198424092) (lf 1543675913) (lf 1543675913)) (node (lf 1548467) (lf 783712100156801052) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 9371954895824997842998) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753999134952) (lf 1153002877862707212) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1026919682161262724) (lf 1144009971319988270) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 864783491727196200) (lf 1613893) (lf 1613893)) (node (lf 1585320401323032608) (lf 1130533258238197772) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293453) (lf 6125057704176870785044) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 10066591766) (lf 1335431)) (node (lf 8486322024707295297670) (lf 864791188510081078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912925767) (lf 7084369471799921393704) (lf 6912925767) (lf 6912925767)) (node (lf 1876131) (lf 1130537656821645332) (lf 1876131) (lf 1876131))) (node (node (lf 900812294115631238) (lf 3539291) (lf 8707691955289546227748) (lf 900812294115631238)) (node (lf 8781505959233624260750) (lf 1135024762163740739) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 954875276826345516) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 1130517868967493702) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 864780748316999696) (lf 129755660517446) (lf 79724123619464)) (node (lf 93696104703966975552176150) (lf 7084369458605781860368) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16309215443) (lf 9371765743541136310324) (lf 16309215443) (lf 16309215443)) (node (lf 16443662517) (lf 9127067656) (lf 16443662517) (lf 16443662517))) (node (node (lf 85837127663780156267462668) (lf 918841537642201128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 9371729701549977747484) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 9372081002112122585152) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 8707745985290935238668) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 1071946878649925664) (lf 4630814725)) (node (lf 57728185999397) (lf 918841539252813888) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 7822338313941447966760) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 2056224) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 3285391) (lf 9003074047650059616292) (lf 42333143932933)) (node (lf 368657) (lf 6715317483540607893520) (lf 368657) (lf 368657)) (node (lf 5436399631) (lf 7084360467899201519662) (lf 5436399631) (lf 5436399631)) (node (lf 139104127590605) (lf 1130534362313244752) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704491029) (lf 1135014318145765392) (lf 8781695128555888640080) (lf 5704491029)) (node (lf 3825655861) (lf 7822320286348798918672) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 7896161325630509187124) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975031351) (lf 1153012773199069192) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4362346525) (lf 109964249595948) (lf 4362346525) (lf 4362346525)) (node (lf 12953575599) (lf 7379562406379015110684) (lf 12953575599) (lf 12953575599)) (node (lf 16980386013) (lf 9372081014206750490710) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099197104318) (lf 936826793187606542) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 1071964470836232224) (lf 2617434119)) (node (lf 828755251310133384) (lf 954873085252239432) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 918829986595848236) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1130538757407031332) (lf 1892455) (lf 1892455))) (node (node (lf 918820095354028164) (lf 3219847) (lf 17181229094) (lf 918820095354028164)) (node (lf 1482805) (lf 8264898028930557345808) (lf 1482805) (lf 1482805)) (node (lf 663625) (lf 7379562416274619760686) (lf 663625) (lf 663625)) (node (lf 139654017663206) (lf 1130537662458789992) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 878301993364799516) (lf 8781713156148537688168) (lf 1237015)) (node (lf 12953526441) (lf 9371954874934276915216) (lf 12953526441) (lf 12953526441)) (node (lf 12618104422856248573974) (lf 7822320307239519846454) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310192311) (lf 134149546344456) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078370853) (lf 810743594935025710) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922748) (lf 8265096193911231774748) (lf 140750441922748) (lf 140750441922748)) (node (lf 15101321431) (lf 16845438984) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 82473304375316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899020805) (lf 3375445) (lf 1071984262045827104) (lf 4899020805)) (node (lf 59926403915789) (lf 1135019264605519939) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 918834384642424876) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 1130517868027969592) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143082831881) (lf 138551552344099) (lf 1153035866970128452) (lf 18143082831881)) (node (lf 134702859460757) (lf 7084333429808762830864) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709085556881) (lf 9371864819434403758126) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260479568) (lf 639585916024897544) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3825393673) (lf 1134992876326379548) (lf 3825393673) (lf 3825393673)) (node (lf 1564843) (lf 900805692213264412) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 8265042170506912530496) (lf 761931) (lf 761931)) (node (lf 140753999036600) (lf 936825693675978764) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 88859811120685952419553314) (lf 864790095440904244) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 963862685005742120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095056) (lf 1130504671069667342) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522833) (lf 1153011674492731412) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3211569) (lf 8707745990788493377558) (lf 1597579)) (node (lf 22542605918217) (lf 954863182198366262) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 9371765736944066543656) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 1130511268676403222) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3440993) (lf 8560181053094384680996) (lf 13624254603)) (node (lf 385069) (lf 1135030262339436640) (lf 385069) (lf 385069)) (node (lf 130306155323533) (lf 1144026463994478636) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 1130531063107223622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358941237384) (lf 900827137522073616) (lf 17181491270) (lf 114358941237384)) (node (lf 101717107859607) (lf 7896026197850478526480) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 7896071253637961613364) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 6125057697579801018376) (lf 16980549845) (lf 16980549845))) (node (node (lf 120956816359564) (lf 1008898681950724136) (lf 120956816359564) (lf 120956816359564)) (node (lf 12685058205) (lf 7896017197248293535772) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 9298167929425630068808) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 114358605185036) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 1044926379994693664) (lf 13221568645)) (node (lf 7046766601) (lf 963875884313002048) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 9371864816135868874792) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 130850138996768) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 8707691956389057855526) (lf 81000834017446539126980612)) (node (lf 532497) (lf 7822122127965194256400) (lf 532497) (lf 532497)) (node (lf 12322920488879407054918) (lf 7896017207143898185774) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 138554371817676) (lf 16846225512) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 117108525670547) (lf 756694358065217564) (lf 1153052360450097232) (lf 117108525670547)) (node (lf 3825639465) (lf 7822338300747308433424) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653364884) (lf 9298122882434240004148) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783987) (lf 8781478916191355863048) (lf 17114783987) (lf 17114783987))) (node (node (lf 53330676293661) (lf 116561319460908) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564855) (lf 8265006121918684200988) (lf 1564855) (lf 1564855)) (node (lf 14832803997) (lf 2056219) (lf 14832803997) (lf 14832803997)) (node (lf 141304359002305) (lf 91268994875406) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 13959299104) (lf 10134560903)) (node (lf 1044936279962468488) (lf 1135017065582231619) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560226109437932765320) (lf 1135002771930857516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3441021) (lf 108863999754296) (lf 3154255887)) (node (lf 64324987297813) (lf 810727101253910544) (lf 64324987297813) (lf 64324987297813)) (node (lf 663569) (lf 8265006131814288850990) (lf 663569) (lf 663569)) (node (lf 139654017630382) (lf 1130537662727225452) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14429642899) (lf 900805692213452828) (lf 14429642899) (lf 14429642899)) (node (lf 499739) (lf 7084306414808068325404) (lf 499739) (lf 499739)) (node (lf 135804116164759) (lf 7822338321638029361206) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896633) (lf 1153049057083326472) (lf 16577896633) (lf 16577896633))) (node (node (lf 99517145063557) (lf 918829986596020270) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 9298122869240100470812) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1130538755527983112) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 891794094777696276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 1099008059235991584) (lf 79791760605864921497911300)) (node (lf 7449468943) (lf 963886874261880899) (lf 7449468943) (lf 7449468943)) (node (lf 100344827939109294114947140) (lf 1135007169977434156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1130534360702631992) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 878287698908119056) (lf 134153572876356) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 7895990169053459496976) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912656949392) (lf 8265105211006091182126) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662547) (lf 6124985639985762959368) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825475593) (lf 1144021518205829148) (lf 3825475593) (lf 3825475593)) (node (lf 2056363) (lf 1008892084880769052) (lf 2056363) (lf 2056363)) (node (lf 778315) (lf 7896125303430559924288) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 140746883858444) (lf 1040507) (lf 1040507))) (node (node (lf 100617059377319) (lf 918841538447507508) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 7084333443002902364200) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589652176) (lf 1130534357884059662) (lf 140752589652176) (lf 140752589652176)) (node (lf 3391773) (lf 108861583835156) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 130851816718356) (lf 1106053)) (node (lf 100617059360903) (lf 1008905279020490804) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 7084360464600666636328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 1130493676355878932) (lf 942147) (lf 942147))) (node (node (lf 110510650499205) (lf 3490135) (lf 91270471270436) (lf 110510650499205)) (node (lf 105015105872015) (lf 1135023662652096579) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 963875879145439276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 16845930564) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957257) (lf 107212047745040) (lf 9003074065242245660740) (lf 5435957257)) (node (lf 31339772698647) (lf 7084360451406527102992) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 9372080992216517935150) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 6789077433839769534472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 810740302842593320) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 7084333436405832597532) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 9298113881832055013440) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 1153011673955860492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 130851950936086) (lf 1409359877)) (node (lf 31338833174537) (lf 1135007172595253302) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 9298023796645367906344) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 138001057775648) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3162467) (lf 129753378816036) (lf 24740957888523)) (node (lf 532527) (lf 1144052854756982908) (lf 532527) (lf 532527)) (node (lf 8117504253868195217548) (lf 1008923970718318636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 140754334302278) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 954870333050617872) (lf 127557308317776) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7527136352371890192400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544200348022960848916) (lf 8265042163909842763828) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664461525) (lf 9002749773083725561864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14966513807) (lf 98966985670700) (lf 14966513807) (lf 14966513807)) (node (lf 4362592311) (lf 7379517370382741323804) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 9298122895628379537484) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 130851279847436) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 12348489760) (lf 13221666949)) (node (lf 101716168335497) (lf 1135012670153392192) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 9298167911833444024360) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1130504672546062372) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3162487) (lf 8560226090190170095654) (lf 112709673787525)) (node (lf 12282405043) (lf 756683905188560912) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879004368910) (lf 7379517380278345973806) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1040495) (lf 16846323828) (lf 1040495) (lf 1040495))) (node (node (lf 117110136283269) (lf 783715955829489692) (lf 130857722298476) (lf 117110136283269)) (node (lf 12416639157) (lf 8265096187314162008080) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 7379562420672666271798) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783927) (lf 1153030365385375752) (lf 17114783927) (lf 17114783927))) (node (node (lf 303139) (lf 138549404860460) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 8265042150715703230492) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 8707800029585975410702) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3539277) (lf 15570108448) (lf 13355835527)) (node (lf 15772016811) (lf 954875276826345539) (lf 15772016811) (lf 15772016811)) (node (lf 630859) (lf 918833285130780716) (lf 630859) (lf 630859)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387271) (lf 3383707) (lf 130854232637496) (lf 96216999387271)) (node (lf 134702322573477) (lf 954842291477250064) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 8265042160611307880494) (lf 5436448785) (lf 5436448785)) (node (lf 7449944145) (lf 140754334629998) (lf 7449944145) (lf 7449944145))) (node (node (lf 118209782145159) (lf 954848888547205148) (lf 118209782145159) (lf 118209782145159)) (node (lf 417819) (lf 8264898035527627112476) (lf 417819) (lf 417819)) (node (lf 1108007568553951430) (lf 9371900852629469298742) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248985273) (lf 1152999579327774732) (lf 17248985273) (lf 17248985273))) (node (node (lf 1026919682362613922) (lf 1135002774548742190) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630403) (lf 783718697226567720) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348640) (lf 1130512367516958732) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293449) (lf 1071938082556870676) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1153051256911921172) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1144013272338382900) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 8264952085320225423400) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1130517865612050452) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 3440987) (lf 1153012775078117412) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 1144030866671910996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 918844280247222316) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1130537660042870852) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 810727102260609040) (lf 8707800060372300988486) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 8264952072126085890064) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430150867) (lf 7896026217641687826484) (lf 14430150867) (lf 14430150867)) (node (lf 13724904574675183108148) (lf 747672307484590088) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 85837127537679366701088780) (lf 900812295390167080) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107765) (lf 7895990175650529263644) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 9371909865326282195008) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 101164465455116) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 11006148640) (lf 4630618117)) (node (lf 2751766537) (lf 900827140743299136) (lf 2751766537) (lf 2751766537)) (node (lf 40136939708425) (lf 7896107275837910876200) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 114357464334368) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3178857) (lf 17181212708) (lf 42333143965709)) (node (lf 368681) (lf 702640709660016656) (lf 368681) (lf 368681)) (node (lf 8707854109071898083468) (lf 1144037459110920236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429613) (lf 1062963868517138459) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1946329107) (lf 1008913528579162128) (lf 135253889826896) (lf 1946329107)) (node (lf 1515577) (lf 9298023783451228373008) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 7896125296833490157620) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 8560036922513145774088) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14899724430) (lf 105564055535660) (lf 14899724430) (lf 14899724430)) (node (lf 8523341879) (lf 8264961085922410414108) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 9372081008709192351820) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388959) (lf 1153051256375050252) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 936856480001851424) (lf 4764803079)) (node (lf 128105521160357) (lf 1144019866924638272) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 819750793317302316) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1130533259848810532) (lf 16443547813) (lf 16443547813))) (node (node (lf 7526974222789667537028) (lf 3342711) (lf 130853024677926) (lf 7526974222789667537028)) (node (lf 16308953267) (lf 7379454313390888255504) (lf 16308953267) (lf 16308953267)) (node (lf 663629) (lf 8264961095818015064110) (lf 663629) (lf 663629)) (node (lf 8523735087) (lf 2097403) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087049461892) (lf 810733699330375708) (lf 135255903092846) (lf 954862087049461892)) (node (lf 106115288703145) (lf 9298122862643030704144) (lf 106115288703145) (lf 106115288703145)) (node (lf 12617996332616565440534) (lf 9298023804341949300790) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310421719) (lf 127552476479496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400995) (lf 139646432993324) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 9298077833243826683932) (lf 106115624304824) (lf 106115624304824)) (node (lf 778327) (lf 1130517864806744072) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 17181032462) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3457359) (lf 16509747232) (lf 1122313)) (node (lf 3020201997) (lf 1008918477656555596) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 1135006070465789996) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1130511270958104632) (lf 16577847527) (lf 16577847527))) (node (node (lf 783705509597364358) (lf 3506559) (lf 1153030369411907652) (lf 783705509597364358)) (node (lf 134702591025301) (lf 1143993478645383184) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 7896125293534955274286) (lf 6510223377) (lf 6510223377)) (node (lf 893033) (lf 76974940848136) (lf 893033) (lf 893033))) (node (node (lf 3825393685) (lf 1008892084880957468) (lf 3825393685) (lf 3825393685)) (node (lf 1548459) (lf 810733698323677212) (lf 1548459) (lf 1548459)) (node (lf 1108007568553853078) (lf 9372080996614564446262) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153056760913526968) (lf 82472767504396) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1368103) (lf 1144021519413788718) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 900812289283031080) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 1130534357749841932) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211535) (lf 90169885884436) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3260711) (lf 101165136543766) (lf 1597575)) (node (lf 1384489) (lf 878307492667850806) (lf 1384489) (lf 1384489)) (node (lf 5839052807) (lf 7379517376979811090472) (lf 5839052807) (lf 5839052807)) (node (lf 1925351) (lf 1130538756333289492) (lf 1925351) (lf 1925351))) (node (node (lf 900812294115631236) (lf 3318163) (lf 107763145932836) (lf 900812294115631236)) (node (lf 3154485289) (lf 1135024766928781398) (lf 3154485289) (lf 3154485289)) (node (lf 114912724033677) (lf 963882476215304236) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 13288128539) (lf 15906726059) (lf 15906726059))) (node (node (lf 936828446616682632) (lf 864770297789153296) (lf 130855172161606) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 7379517363785671557136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134419) (lf 7379562419573154644020) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 1044909887320227848) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103914386137229) (lf 963862690173468712) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 7084360458003596869660) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 8265060189303468556360) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 108861046964236) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 140748494503968) (lf 9463472261)) (node (lf 57727112224777) (lf 954868685058244672) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 7896125290236420390952) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 138004279394336) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217674757) (lf 3375473) (lf 1153051257985663012) (lf 42334217674757)) (node (lf 4362412049) (lf 7084252365015470014480) (lf 4362412049) (lf 4362412049)) (node (lf 7449747471) (lf 7379508373079091216430) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413930598604) (lf 1130537660848177232) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5704687637) (lf 1144003925214478352) (lf 1153049061915164752) (lf 5704687637)) (node (lf 4362543159) (lf 8265042144118633463824) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 8265096207105371308084) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798732086116386390102) (lf 101164197019656) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6509830173) (lf 112163272884268) (lf 6509830173) (lf 6509830173)) (node (lf 1581247) (lf 7527136358968959959068) (lf 1581247) (lf 1581247)) (node (lf 15101304989) (lf 9372081019704308629600) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 9529720846) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3408201) (lf 936857579513495584) (lf 4764917767)) (node (lf 1044936279962468516) (lf 963880284506996808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035209) (lf 954858784151683116) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449944167) (lf 140754334023716) (lf 7449944167) (lf 7449944167))) (node (node (lf 918820095555379332) (lf 3375485) (lf 8707908129171172032550) (lf 918820095555379332)) (node (lf 31339638464533) (lf 9297915697060171284496) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 7527136368864564609070) (lf 5436416017) (lf 5436416017)) (node (lf 1144045712696983726) (lf 1130538761970434152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3691175955) (lf 864780749122306076) (lf 1153051262549065832) (lf 3691175955)) (node (lf 864792845495992488) (lf 9372080975723843518480) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103367511432038389123694614) (lf 8265042165009354391606) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9372058511608756486326) (lf 135249057988616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044227608610) (lf 864786796906020910) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140750441922744) (lf 9298113862040845713436) (lf 140750441922744) (lf 140750441922744)) (node (lf 17114603743) (lf 1130531058946473992) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 738671705165398036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2751602697) (lf 3391829) (lf 1099005860212703264) (lf 2751602697)) (node (lf 1433647) (lf 1135019269370642508) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 954863182198259756) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 16845832248) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973577) (lf 139651063988259) (lf 127556503011396) (lf 1140973577)) (node (lf 134702322458773) (lf 7379481334988652527632) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085524113) (lf 7896161322331974303790) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986913395) (lf 7674485120582419595272) (lf 7986913395) (lf 7986913395))) (node (node (lf 2214764553) (lf 1135014318951071772) (lf 2214764553) (lf 2214764553)) (node (lf 2056383) (lf 918820090991181852) (lf 2056383) (lf 2056383)) (node (lf 1007709) (lf 9298059838636526469184) (lf 1007709) (lf 1007709)) (node (lf 140753864818872) (lf 9395503116) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 88859811084653856798556166) (lf 864790088998453300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 1008898681950535720) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668572) (lf 1130511268139532302) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408153) (lf 101165002326036) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335443) (lf 3244337) (lf 108861718052886) (lf 1335443)) (node (lf 57727112241189) (lf 963870381587324982) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789314) (lf 7379562412976084877352) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 10066550806) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3473761) (lf 8707755005684329529380) (lf 11476787339)) (node (lf 4362461225) (lf 1135030259721961539) (lf 4362461225) (lf 4362461225)) (node (lf 130306960629957) (lf 963886874261880876) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1130533262130511942) (lf 1941613) (lf 1941613))) (node (node (lf 114358941221000) (lf 918813493921603600) (lf 8781695123058330501190) (lf 114358941221000)) (node (lf 135802102669479) (lf 8264961079325340647440) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 8265006135112823734324) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549813) (lf 6789140484234552836104) (lf 16980549813) (lf 16980549813))) (node (node (lf 120958896808084) (lf 1008913530189774888) (lf 120958896808084) (lf 120958896808084)) (node (lf 16980091061) (lf 8264952078723155656732) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 9371954905720602493000) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 8707800028486463782924) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 1062940778772611104) (lf 10000375941)) (node (lf 57728185999369) (lf 963875879145463872) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101424440460528091144) (lf 8265096200508301541416) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906709733) (lf 138004682096672) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720907) (lf 3178869) (lf 107763280150566) (lf 86321394720907)) (node (lf 11215908652483279650832) (lf 7895909104260166680592) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 12322848423588385046542) (lf 8264952088618760306734) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1135037413930598604) (lf 15838576667) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117110136283283) (lf 878294296783290396) (lf 129757942218856) (lf 117110136283283)) (node (lf 4362543145) (lf 7896125277042280857616) (lf 4362543145) (lf 4362543145)) (node (lf 1098995421161226388) (lf 9371909858729212428340) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 107761266884616) (lf 16577880279) (lf 16577880279))) (node (node (lf 4362346513) (lf 117653516083244) (lf 4362346513) (lf 4362346513)) (node (lf 17114325175) (lf 9298023790048298139676) (lf 17114325175) (lf 17114325175)) (node (lf 16980353229) (lf 138005084799003) (lf 16980353229) (lf 16980353229)) (node (lf 17249067233) (lf 1153012773601722382) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1044949469739221024) (lf 11208302727)) (node (lf 1044936279962452104) (lf 1135017070347386952) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044945627757707400) (lf 1144009971319816236) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961448974183116652550) (lf 3473789) (lf 114361557975096) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 819734300642869264) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 9298023799943902789678) (lf 5436448841) (lf 5436448841)) (node (lf 1144045712696983726) (lf 140754334613612) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782145171) (lf 900827138327379996) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007677) (lf 7379454319987958022172) (lf 1007677) (lf 1007677)) (node (lf 135804653068487) (lf 7896125297933001785398) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001705) (lf 1153051256106614792) (lf 17249001705) (lf 17249001705))) (node (node (lf 125906229469349) (lf 954858784151855150) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 9371909845535072895004) (lf 581699) (lf 581699)) (node (lf 2089183) (lf 137998104789004) (lf 2089183) (lf 2089183)) (node (lf 3547567) (lf 936830091722489876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454791) (lf 3359063) (lf 140753326932000) (lf 92918464454791)) (node (lf 61026049777679) (lf 963886881576763476) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 1144014369366392876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047028777) (lf 1130537659237564472) (lf 7047028777) (lf 7047028777))) (node (node (lf 2214731789) (lf 756694357259911184) (lf 135253084520516) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 8264925050528321617936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734800) (lf 9298122879135705120814) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662515) (lf 6789068426640514777096) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261025489326342152) (lf 92369915838504) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 1126004373065187498) (lf 1134992876326191132) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778267) (lf 8265060184905422045248) (lf 778267) (lf 778267)) (node (lf 2072827) (lf 6789140486433576091660) (lf 2072827) (lf 2072827))) (node (node (lf 96218610196615) (lf 954862087988478004) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907571875973) (lf 7379481348182792060968) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 1130538755930636302) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 114359142055956) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p38854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c36c484d84ce0dfa3f2c7e5109905460cb8150a5870724331830d03f14b060e4866503f109263368248a57f0f1495ec5df03594aee2c784a4a57318b434052b78cde1d5c30f86dea48709ec0fb456f87ce1124921456d8ada16342b751df80da477a95ac50f0ad545c61f29170a5570c3495547e78cc2152c20c432d912e1f9a195c32b06e60cb2959c037021a49d2018c1c700614aae0e492aaa563072413c81f7255f037c40a92ad91961fc2955c65d00aa07e220fc3e7083d4aa60338422860707740a382ff86060db417f51c18b6223562ea85f4919301b48e048a989e24a5a39bc60b0e6e22a446a88c8a54f4a94690839318c54a961c48383070a31ba951d047254305ec7f0529fa53e4a84818823320914a8611b823f20594a7e78b8f11046a3c32841d083206e0b747f5529d839601040f2529b9fc2411c0b79014a53304840a452978b6217d2360c019018645da35ec6c10c1e1af294ac19d024245da949c65b0d014a463ac853ca51f19440f6528d8a621662945c09b01994a261b592878bb206ba942c5b324b908561de83c104294a0e2db925ca5030eec192527f90be236c435527d8f021b6a0ecc1c7005a09d40ec527b876e0d3c0d692798242053a93bc09b01dd49d604d80d0a4bf0edc92f518ba3161662930c13d24c149ce0e692718cee0852937c7cb0bf549ae1f2926aa4db0edc1e7526b8b6216cc20645fd86aa025a2fdc5fd0b0a17ea41dc8f106d2212441d52698bba159a933c31324cb23ac415c8d11055498e1f2864d081a16f429b819ea4c316f40cf525f86aa0f3a3cec1c10f3949762ec85f4a4b7026c06752598a221c1a92bc34f0291495618481f8a4a70ed41e7525187be016420c48c3916a230a927c2c706fd49360e686730c55492e36e87e2901301f440487e591aa1f9240fc8cb103d492636e88ae9c2b39fc16b8e14a48f1494922c8dd10f3234443c5243807a102a46cc62b0f061c042cc47d791b21f5c920c89b0bcd1e2e2d0878a87e70f741f9485391a6214a91fd23f207a0864818523f84620894815523d8612305a91dc1c703b11e363bd878c9fa705dc0b8817d1fa51e2e3bd878a8dfb1e0c37e523987ba18c421b83f290631fac40546fd8dfa1662018c2d70c6600c40ed48119022234c41852378e561e6a91ac121029548ce0d683c507821b6a918c4670b3e11fa917c5dd0361035e2ef83c50f69034e069800901ad48b62dc83f7094d48ae1dc87810e7a1f043d9522987261ac43c852239142228c42244878bae488a240c4810aea121a913c59d0bc548963bf85bb0e3a1e7a911c7810f8648861dc87b48f3b06cc0df8bbc8df716fc3ce43d989b21b1c89e41538efe1e6c3ce86fb0c8e18aa0a6c14d0016054a1ebc1cb0076193c176824d03d5025e1ec836b07ad025604b80070129487e0238406a43b1a64236521b813a122c068442780d6109a90cc7810e7a1ecc2c68706a42f17a43d3921591ca2262909c89d0ff323443fc442787ce159433a8426a4230f0c3db520f8c861012906c645048a1a32124c1cd063a0924109520b877a06b2904c52f0a661662903c2cf06fd48161638326a407011c0a74833a3ee20ca900c12102d11ede3c087b6a3ff11148f651fd8a1e16628fdc44723e523168fd86808fab1f5446251fba3ee22c28fcc651009210228fbc8d5101147d622591f38cd647b28f8c12306fd47be2cc8371034510861f38420a3db0f9c21151eb8ce219e414651df87ce477a173c2e70c9e1bfc39751e98b5e168c65651e785020dfa8f2c64b0d7545be2e6877d0d8e13143d3886fa2de21ba8f1c6930da947863c082150ce619dc3db51df8cf2108a8eec6770425476e0e68214a3b313c42fa51d78b96168c25f85e910d321a44738898a3ab050c09e8022a3a716e429d51d187ce109a8e7d1bb0bd147361f38679084d472e0e6867904291fae46587eaa3930e6c1ea51c791ce21a2412c5b3094d1f7e3ef8824a38b1dfc3ce51c391aa21328e0c679042546fe44c887f91ce21fa8dec7fd11351f6e3ed886ea37745a444d48879146221a3ecc7d9110546e644388a3105946de2e091b5873206828d9c84f112e203a8d8c68b08c546b62e191aca35f213446a88b0a35b0e840d051aba34246a634986b8a34f208c46888dca34b19bc36a51a38c32187c36a51a18c1a183c36a519f8fba23828cec1470806150a45dc7db1175460e1c89182a337239446b51998efa174c36387a286b70d6c1895197819606828cac1cf03a20dfa401c77d0ba60eac36388030795464e06c81ae9007200c3d3519188d616628b9c77b22e51f863f08827062545d61d39174a2fb45f41e5518f90821ff646d87fca31b03b40d7518b825206b2410c8db104146261f483eb0b31461e2838550a30b04b4384853ca30716bc3548790a303061c2d78190a2ff04b40c04ae385660af4571517da2d221028bdc5050b3145e60da81bf157145de0d0819d073a053a8bac2c1062545ce2d7878ea2e3193420548a7900e1b7646988108db71b6c30b86dc908f1f7c42347cf8f9e229c305516f917a23b28b6c121004545ae287853ca2d3236c46c48e591ce23928b3c3cf22cb0db419351638aea130a1a7c34f22c30e5c1e7480391ca239c41f47dd8fba200a8afc4d922bb172c2f445ed830e168c1c381bd032117ae2f685710bd5) (ReplayFast.packedGroup 6 0x4e7631d81daa73711a434e5399858e0ca2925d24b03ed112e22592a8a3bb04448ee808ea72f00b4137923aa72b01541839304a7270264473488d90f222329c3c035085a4e1c0ed5391858e0eec194538f8c1a47b29c6c05f01254e2e02e8092a7130ed41a75387a3ee22c494953858e4a14fa9c1c05b270300dc047537f8c8a07a29bec65103d54dee02e808ca6f300ec0f248c5806218cc46252df80c24b7a9bbc3bd06fd12be32e822b03ed12a62548589095d4d5636e92d1258200649aa52d18cca016436e92d103ed4dd6144867323b54c76090931ca3c30a248f052399162470c2689238a6e7179c3e8889aa6e3099c31545378a6e10329b7c6170d6d465e8cb8fbaa6db0edc1ea534f8e4a14e28cbd34f232d4da633392c4a32f465c9b4844f21354dae29c814ea6d3428c37990a4a6cf468c3ab53658b6a1e5a9b1c36f03410c6e18d8168a5a70154969536190e61fea9afc67123a14d762d8853aa6b70f149acc5df035d4d5e3188680a6ab0c140b45353827e04aa9a8c62f0d01465e7dd9197269f12d4851534d8c720fd28cbd197266a426a8cbd1971f754d2e13c81f6a69300f49a3c64308114d161cc819ea6870ef40d45341859204aa914d22921260894842533f8b82067299ec58f0be9465e99b919721454cee20484070c9a14f299cc5d9035545c629b9170a66f0184210533580c245d2999c24b0cda1a32998c5df03614cbe23580a290331f4c40c532d8c7e1a328ced19d2145465e25a9196a657014413c865d03ed4ca63248408a64f199c34687bf23414c8e05f8022a6170ef494352e38f96025a958c5b7073a0682950c7bf0bf548de2db819ca463175c3df85b30bf148a611d8221211147863398210a33b426c2159096a32f1bcc84e518d8eca025a8c1c679084945d63358424a2df168c2f348e780a24ac246dc65d2615234e26c916e91a307348f048cd87ca4c8a3f3c3df0fcd22f602c92e2916b05f495048ab8ef648a2451c77f246d22862669230912f16e48ce4191830e064244ac5c1232d1e4e3bd879283af071c0eb41db838e076a0c9c187032506560c38194831b061c0c6418f830e063a449c33122e907ee0e481fa83e707240f9441987be10620fbc1c903ed07d60e481f491230f048c647a98efa1ea23d2c77d0f491e8e3be87a290931dec8c1478f8ef61e3a3c8c77b0f211e9e3be87a6905f21244174805909220123fac8490fe920de451883690e3228c4504865914621c241ec8a310c91fa641e87e88fa7225c3e947ed912e1fb2431c8bd10c5216e45e885a8fe722f43f9485991a22162411c8d110451f4646d87d086d3236c1b4485f91b6217a439c8e710e5209e4738826911f22d4466450d91a61432305c8ab0c15160e44a8582911b223c2c1488b9122160a439c88b0b0520de44985828fa322342c1450d90e614321b4c83706d100163e880048fa71f4c00253258ce2107a960c05925814aa61f392a8842b073410a528f83964a3a92cc78324b1076631b81d8a43b0fa490e46fb8efe1bea018c2350061487e1f2921ea4431e04910520f87ca483a906c66d24191c1e3c1870684d3073c13447b18f021ec23d9c7810f651ed63c087b484230734108420f839a083a236c3e908d907b60e581ec83d7072c0f541e78396079a0f4c1cb03d108360e6820c880f0f94203440d87ca103234ec7850d391e6e3bf879a8f331dfc3cc47978efe1e5a212c3e708490b4e0e882d28a370fac28d41e5839607923cfc77f0f3d45ce1ca917288130f94204440587ca1012191c06906454bd633a92f4849301a412440d78f02035a8e5c06d239547e61f291f8a647125c204532186f20dd4193531f8a1e159a98ec0e10045492612388c883f319740e4924903f10ba6174837ea63711248f6531980c2474241cc58306d220e4449531780c24c5633891eca6271a4c35b44a18c92128241cc8a310714c4633986d4863f017c123831ea5a708a4969530f878206ba986c46b095548462ed9210a42f173490b48838b06220c2a8530b84524954924d2490d01477600480ee8647073419191dc8d831704360431f839a0c7a984c89b10ef236c43b51cd80da4732983c1250b314a3629a928c87eb0f741fa5305839207e2969c1c90cba4b4a938c069039a0c8c93848c9839a2322921c1c924854c0e2c188839106234444748c9863a2322980c09d0b314bfe03391d0a5fb03f403e52fb8a4e21dc46d889b0bc54be63179292863f19dc18f52f78d2a1662456d1af252515662af85589037206c305883d11594bd61f3806b0aca1092979c5b90a794bc6335842387ce018421152ef8cce1a32976c6390a461c3a975c039012520d6473883506d14ba6344862aa5cf187c36c52e5876e06a2971c30725814b8601c808ea5bf0f9c335844f08454ab60e688c8909f1cec427881a8a871d34195453f8a7e161c2a148cb8e9a15b23f8c8cb0fe2037a205c3e5081521569568854a5bb16f40ce52db8c1e1b6296cc5930b1e159a96bc39903354b561b7828aa5a70c1c0fc44a187ca010c250525583924952968c27701dd12862518408891f128424785988ab315642cc52cf8e7a18aa467c4470d19213e41e88ce8427073410947d58faa213a966c73b117e231e46988c6a597006406a52558cc64952964c6930d750c7e18f8212a58f0f7401583f4a58b)) (q (ReplayFast.packedGroup 6 0x48ea8d9c3f3236648eaab6c137026a2aca9d5c649275555ae31883f2aa7b1114a9e5569888a47e28e7d1cf0f2147e624a91f8a5db0104a5647d58faa4bb2ab3c66f0db1233e33588ceaacb2b7405c8b0aaac7044c01b8090aac3087403e555f8b5e0e543c8555d88e221caaadc47b2a6955663a28566aa73192401e84532a71555e3e383d498a72ffc1578c52aaab184c31086baa48b04dc92255538f721e6aaa8c3cb2a9f488c8af554baa960a9caa6c29d15c1552e56d82b315e920c641880bcaa93229c9215517808a545aaa3c6670da94ee611893b8aa8b011c94c5543809e1062aa0c693249954fe1f283e708bd54f63249538aa77185c35d5539892a1022a9bc309180954d604c80f3017920768fb881caa6719b410848a38b760e7c4515531828a0d5aa97c0b903255006266859f0172064ca009510aa5b19243238538aa5716848be8790aa5317743a681650ad50c3e1d3830f0796549e4158842aa4b1e1434c8598aa4716f4050809b0b320dc40d055218b4650ca9c2c1472709547e8d6803f29bd54760ae81630045546e2e6877d030e168c3e855198a1e14eaa8bc2f729d954561328290aa270f941f484a4aa23167ca4c47178e2e1ca4315550f877a17740b281acaa1b17242e68d8eaa17118c22d866b23a154262d181bb29e5541e25f95058fb62212a81c3bd02c206a2a80c5a3037653cca7fd1bd0bcd53f626d85cb29f7168c0dd94f329f346f42f447f58fea2292a7bc0cb034553d62c9858f0ad553ce1c880ad032521f63bd887ca48b169c3858793248a53baa78c3a10f3553be2838528a957170ca5554df8b86537aa2dc36f06d607fca2d50b19e4a42c4115908a8c3f191c35c861f0e5d53b632781ec85271d142ed87b2851f0a4c1ba828e9157167ca2588aaa9d7141c43954e983fa0caa43ec87d0f21539e0fe93210519539632281ec8f6b175c3df83c30f69538e06491aca9c316d42eb87bb0bf1537e1d0819ea9bb23ac3d254db81920672a64c5b5299153663e383d2a9af52a42fd85b309f9515e3e1839b0b6a515c3cd54d587364712a69c7cb0bed53460ea82dea99f01941065493a9262372a66c5d70bed532e1dc87bd07a552b632581e8a8a704b4a29541187225044385880511c652b2a64c7c92389531e2d587908e031c0428d54c580d208320f3c64b03cd530e1cc9440a98316c4a0a54bf864e1cc48cc54bd9092235ca5dc8e529730ebca2c54b783ce52d6327864b0f3d52ce06491b6a9630e6ca57c7c7284152b635885ab0f2552ae1d091c4a953175c3df85f6a94f16ac45554a58ec215b2a51c64f0ee55286470949f90e2527626c85e2a93704b4293549988ce120aa4bc7c528515256a4788d6a92721e4294549182aa1542a47c8e528b152361039280a9170eac3d254598ba65162a44c8ef10e213342f15487871e1c2c3c75485910e1542a41c7c7012d52062338872a8ff103c2b3547d89ea16cc2fa547b91ca5162a3cc2c705f951de2c784aaa8eb1924205487d906e23823efc2e30fbe21f2a33c2c128cd51ce8dc8312a8e314f42c984aaa8df1e44a36d3f908f951ae1899265a4ca1e92a34c46708f9519e38591a6a8cb175c3dd85f6a8c71a9c23e51a7871e469c3c7546191ca1e9aa2fc4f50be951762eb85f48257144c095545b81ce0a2aa2cc6c70f4d515e1dc85d707a61d743d954558a1e15a2a29c70905f90c460f88310a8a316d4a0a544f88ce130aa26c4fd0bf5512e47088710bc5512612693fea88f1c2c8d38790a88b1f041ea53678cde4d9aa21c3b306960f3aa11c77d0e6a0b04a115441876650fe1a583d2a87b0e6ca10540d87825032a1dc675083d50e643784bca86f119ca1854358d9e1e9aa19c1330321469e8d382e2a8631e9c43784c2a85f1f2ca15542d828a067aa15c351012d20f641e88eea8531c7c3cd5427906e23baa12c71d0f35508e41d87a8a8430ed41ea541f876a0a42a0ec5b72689506e39a87a4a8331f2ca055417858220d2a0ac5d50bed504ea00847ea8230e2c2d280b9281f04e40ca540d81d24a1aa05c5b10bed502624194010329501e3e585fca80b03a41485403a3424bba107c66d041d50064318800a7ff00ec0494887910e23ba9fec67508454fee39887a4a7f320f447053f791be218c24153f587da11f29f9c7fd0fed4fc60239328a7b301149ec53ef87660d0c8b053ed808a07929f5c1fd05154fa632281e6a7cf16dc0d053e580d610829cbc63d272d4f8e32293e1807607a299ac22d272d113e2279334919f190c46753df8c82190c883516d80c645b29eec12500454f6e33281f690134e5c07e8808a6eb01949ba53d9824a05229ebc5dd03594f562eb87b2a7a7019c98a53d18c8a1a329a6c52326994f3e26193cd8fb6222a8f0c06523c14f2e32e8680a5cf186497353af8ca24eba9e4c32d00f94e9602293a4a78f17740d746ff8dfe0b4a0a8c03f02a14f16328804903d14f0e034831d04254f06022864f05ee07aa9dfc8810a994ef60218406a77715848e853b98c664e5a9dbc651009210329dac09d24394ece134837ea7631a6c13453af8092102a9d6c4890b314eae22288cca753190c22888cca2e3011c8b848cd808623329d3c24526fd490e32f9242a74b093c32293a385d607aa8fdc06d23f54e7616c939ca74301ac8f9539f8c7a0fca225c66b0895) (q (ReplayFast.packedGroup 6 0x5b0638f87b929e158be2df86fb0d6658c2b0bc5c1073a585aa79c7fd29e50c2e1ce81412c5d05fe185817ead7b0aa4b5e56bf8ff20602af4d5b5073a170444a86c12bd15af615a8c5aabd357a4ad65649877a5922537ca6f14e6008ab5dc5d12d731cd4a0d850702b25212b56c7250b7a5ab2b5bc2f90c9e0bf2b5ac3bd064d5ace0358168a6ef0b1c9bb56b183025abe09694dead5b05148b556ab85f6192cafa56a98072052ab53c64b23515a66b4c8790ad4b1f04adb56a3a91e1feab50c05b01195a7e2e791c710fe130c2c08550ad3b0edc0d7569b8b721292b4cc5710f4d5a5e2ee816503615a563ee88ee8f2720143c94f1d9e563c7411a8f2ead2716542c5853aacc35984788903904564122b48d69105360a845fb569198020ab462d568f82aa0602b0cc2bd2c315a362ef9188accf199cb33568b85de537ab44d18f07954fce9f98184ad0b16a4b42564facd200dcb2754318ba650c2b43c5a9070e5a1609a8190ac631dfcac480d70bbe19bcb1856838c36188436a420d80220832b40c395266159fe11c823d044642eab3ec3952301410e28a873f0e2a57da0f8c1f1208559ee19195ccacf3035c3b095ccacef1b1c84056759eba08c47945673858e0c92aeac05d2ba91e4e4718792ace306b403181aeacdf0234b348039033559b646b88e5283559ae2c681aca4ef49dc0d45669806e0232b33c6690f6d599602d9276acc7598c11982272055598e787821b1e195986b308229044e3c5ab30d03d047e3c3ab2fc2e506fd597641387faacb705d47ac5659858e1d1c193565780ba05a2415c82b06291fde43b87f6acab002c0b4565380be084ab28c3b7069d593e00880ceac9b10a4340527384be095c02f9272ac9700e417f56498e9a0594194564782aa06b2ae5c5bd2b9559162d584790f21590e003820cac830e9c19b83caa8e316e4a3848d18bbe0f14468563f87121e3ab1ec7550f6d58ee1c3838516f958e62e895aaac6f19bc3ab563589fe1aac83056338e46077c17f54918e625242b18d18902a558be0ee82f8ac5b19dcae646d38786177c8c4862b2bfa1b4c14a562b8d861cc4ae654358ba650d2b14c0430a75589eadf88f0ac4b161c2c984acac470744af753fb8ba64feab10d19f299551de2c29476ac3f016c04855b9878a56e2b0ec4d7082212fab0dd1690f2158562d783952c2a0642afec0ed2bf958661548cdcab87529c9fc95c2ac2f0504a7b5615a33e45cab09c0d9093d58461fb9518ac1f1bdc3ea560d835e026caef421180d20842b05c13b0282008aae1c5ab0d62570ab04d51d0359581e0b481aca6b311acaef48d191a201949ac56058d164dfa96dc60d25b5580e2cd9188ac030de41b79370abff0de41b782faabfb03ac01155fb88c2125422f55f9835a462c0b455f785961c1a3eac7d5269957d617d82fd008a07a2af9c9c1138a18aaaf8c6a9193148661658715243148463a29210abdf0b2401155ed8e461dbaad9c5b907ee56cc29c55eb83fe03b4147542d8b820e74a168895033e224436095e98276008aaf3c04308c5578e0cf95e303414dc68ca937106fd57960328212abc700fc06855e18342067c01f9274abbf06b40d7806301dd5776021840cabb700640b455d98b82419424e81a0abaf0ad464455d580b6127a98cc46326321162ae9c05f04195746ac4956701ad573e45f870eab9b177c1e287b6ab9705140d155c9a2d2571e1c494c6ab8b1b4c315559d8b7a5672ae1c0b12b831344a4c517d874e45f2adfc847079556f68b9812d0e1214faaddc8a7260956e606c9358a7371b449cd55b78e8e5622adac39d285956ce2c984a4a98f1a9ca6355b183be097aad7c3f70a7d1d2e42485af233e53ca104c62b0e82082419347418e821d2c31555ad873a067a404c22f1011485e3be9216a667115c999552b871254aaa00c39128014e1e31e93868d83002436055ab876250d2acac5bd2b29561e2e49186ab0301b4ac05245871e4912a88c4cd2a2154860db9520a8670e34a19431b824e0c6a9a5c051269514361f1850caa5f0e44a97541b875e506aac2c39f2b0d532e1ca9584a73f00d49cf53db80b24f6a9efc63f27bd521e2d39486a8cb0e6ca65534d80664d329ddc671277550b62de942ca65716d4a3247e7844a4caa02bc0570fcd56a61db9286891b192c24645378c9a14daa64c39b299153c62e194f0a7c709449f1534988aa4d228c1c06d23054a3e024928eab4f167cad2c4e30bd154be2d6952eab4717642fb55a18b5a0f2c8c7952eab3f0684a8f80d0ab3b067c0d0809b23a9514e1ca85af0ffa45a40c8945322e5566e2d38135072a0642940c1fd2501506e2e8941aab33175c1df87b2a66316b499855978b9a179aacac1452b271c9429e55918e8e0ca28b7c5c922dd563e26c958c9bd337a42cc558d838617aaac5c5e7242a1e929f5c3bb27d556262ef83c50f65160e23385a50b05561e38f8798ab0b16bc0c955838b820682998c0af03254b3e3a192ce893f0f14998448d808207b218bc48d093e166218ac31706c20c52ac0c67923a2177410ac2150359541e2e785072597541c2a74151807e065c9658150895f01342574537808e14daabfc45525e155f602e9200aaf71a4cabcc6710da955de00391ecaaeb1b543a2943aaae70c1c0fc5571892a1ada8d9c63d006a46caab7c0350c7a) (ReplayFast.packedGroup 6 0x5f3e0e68254af9b1ff4a9757cba21a449c21a8f48ac3f192420255dd8c925772ab9c3bf0ea20b3a849c387070a0e245bf508980c200ec0484f238076587a78ec0552ae508fe791823f2112087c11b8f1c847f3c8c11f82291e39422678f822b21093c8e7919089043608cc78e5089a176087479c4f23a12642241138f22af935f24be5821f046e3cb2be5cf210456421abe4d0a51e9e087486557c78bc2070c3ce81b7156d3bae7758f7501fa3c4a775c101020e3baabe2c37906de0c02be1c6190a3559ce03180652ce55f060578b72856f0adcb8d57bf8b42167c6c057bd873a57be8ca95ef06fd5eee030811caf7309f413c9040af6721c42f457a981ee03e47a4571baf525c6cbd98becaf5331445fe82ad15e9433e13e8279219d0ade15b97a8ab070324ac1552b866e54aabdbc22527b55ed685c827b21cd0c461d68310af670a5c14d8accaf6316842cf859d1b455ebe43885eaaf535ea456d82ab15910ade15882a5056e2f9abd6c38507122bb2275c07909d610fabd5c5c90a99576e00895daaf530a6414f8ac6ae370a8414b8ae08e271c4cb8d5619878a5862b48c5bb2d210b4e16981b0af4f4f140f3929d09515e96ad5919b298d0b8e38482e2af0b0b04bc257a3a53a4fb40cd57a18b7a0682bcfc34d03fa4c849f5579d80d2476a169c2d306fd58ce1a99632af3716f429d5631878a1e041d091952c610c861e295b7052605a2169c32105a55e6608180ff1dd95b1600496c4af2f5c74b2b577f80760232b17c45f0a0158663c091952c5d1c0e359961885a7049c38182d2ad9b174c06e977eabe35094b94540f871a16a4a0755d78b7614e2a1bc3af0ba61b1ca1b4797abae5b34af88797056a06cc5be56098bba5822b6fc3af2dbd5d5e09997568f2f1e5cb665795814a46b27b8cf71253a40b2a1fc39b076650fabc9c39b28491e5e10b8796af230b34bbe481b8392206c0fa578f907e5e364729710af170e243c857898e7e14542b348d98cea23629acc58f26b15e1e09b94eeaf0b098c1c58368af070e649b6578180de060abbfc6cf2e955df61a6928085c704b4171577b801200640a757798db619eab94d4df2a3e053a3cbd7290f2d5dde8b494c6ae731d343b85729abae57c61cc83b72e7136aeaf88dab0d5632b2af8c6a72be14606b949180aed716e4256976b09555dd632586b6aee70064bb8c01301dd5dbe3a292b4aedb1d1c3db576b87ee1402189c3350625505e1d69416ae3f0e54b8f5769807e0522382c7050a2e0b4a167c2cf064d589e1d59626aecf113404745198a321c1a187c2c1061d5d9629d853d0e421022bb1c50120c95d861e0861d0c461b54b72430f86620c3abafc61d0c461b52baec0190016033abadc70b0b4e04dc8d357598d861e8ab6fc5d12dbd5c068c09173025a5c02babc13717a95d561c794c6aea75c948cf9486aea3177495a574f86765a24a19574d8396073412b543f8f8e50faa12c5bb28495d2e23384d109855d2636386cb1a095d1e3e39738a4cf05649335745859a0ca2ba1c8070dba4f6a40cc3df10315d0626e84bcae7f0d3419356198e364b3aa5fc3170a711c6e2df871aa87b13fc7ba4797abae52fc3e394bf287a586238dc6b50e361e5ab1ec3bf2c795cf6335862aad231c743cb5619ad225862b9dc7b92b6d5a5e1de9696ae730d541e85691ad2252fca41c3552905206602c881927b55cde345825cade35bc49f55735877e1d1cb97c7c10f655c06384916aade30de494056bfad7e1ffab51c3952e5d52fea5f95d6a7630a149d854bfae025bc4b9a82b5297d459e0fe83b722cd52fe1aa96bd18da2df4b528caf2d4607f4b9587fb11ca0edc1e7836d297d5a8eb528caf2d7a31b462d83b12d455cd6b788355056a025c3e08c7b195e0ebcb5e8c6d16fa5a8eb51972aa4cf0ebc39a926728355bc6b788bf6ae6719140f557318e264962b97c7fd22d2460416d9172ae5b1c8438995c4ae5716bca19572985ba45cab93c7210eed5bc6b788c46ae4b0e342d4813903215c8e1d383caae4300e40a4571fad02467ca63537d80924df2b8ec00b00260232b8dc7210c551e4e2d783950f26532ab8cc58f094d5c5e1f583e50a7150a61cf9428ae2b1c7c2df970cae27010401f82f8a9b30e7c1a894d8ae230eaca2c55c58da25712b2ad7072caa0342b87c00702955c361cf96ab0f3d5c2e17e804505f55c2601c8254ae0f004400380d0ae0b007400780ccae070e7c39585bb0f3d5c0615a8cacad7b5af41a895d6adff100c0a391d2adf70f04b7d56fd8b7212b42c98540ad7b575cb5e916187824582b7dd66f01da01740d453f989024fe4a5356f98b1a06c2b7bc5730aa15bd620d8460ade70994061932eade31d2c5b356ef8c8a190417f56ed84c20a52aebc2bd2bad5bae28783f723a552360b0948cadd305040f1c1e305fd5b9e034828eac4f589c3d356e5839e073414656e38bb61edab70c2f92d6e07a2b6fc7350f515b7616387230e2a0822426c78510995b6e28785b92db30fdc29c56d78c2e1ae2b6ac16102b6008ab69d6cb00d20a2ab68c5b922d55b3e01f804105fd5b3615d82b517ed5b2e148828b2d9319cc10956c78b7e554e1cf871f2aa547f62dc91fc9e1b3c5c787821f1e195b1600380eead175a2ca7853b1813e4ec2b61d669006e004406656318b8652acb18869301ad)))) (q (q (ReplayFast.packedGroup 6 0x157e0ec875f22621d7c0ec855f31324d240a88429007a102c2dc989b04a20a5410b98630eb6454c88e90af05b218ec70088070dba4b0445e83052052158c29e916b0a26595a2b1c5632af938060eb933504e23eac250914c8ac71d7cc318e010ac640a40b990709c0314c49a483170de245322afd8630ebe10a497a90292afe596a14ac75f1d9d07661f2842902a219a43af81d908963d9c2af83770f060df43c28e012aea18acbf48ee70396073424a8e571cda0a5476f827504fe26922afc42903b2157c0ec84290cd255da7b3d3a90ebe3eaa2afc55f02a21d6c334840b0812124c244928d30d5157e2af943a83b34ea4c4d821730c61d8c3ad875f313e6274128953903b23ecc7cd8f871f5e3e3416c863b0cca09c40eb88070dba4f6c9a58f670222025c15382a915c10766214989d007a4d242379539313609443af9863313e085cc50908f21b200b413781d910161faca9a8fbf00b6628ac50d89d269211bca9c989b04a2085cc3187630ebe628483858a38222023ac50c3c901fe025c88e914d215e199413a802d102a2b840888fce902b4d2ca9a87eb102962763af989d30c5627e125989d9eb205f4838589b88520544334868cb1333d6488e84332261624ec49911cb12f3d648808439226162567ac842f2201624e880842b2261624606484a8b11f26244c58331130d623602d808eb10f0174047586ba2d6107a97ec02504464bf2ab0c0292ac1556e026822300f94c0e9818556a4a319949284ff385b209c40eb4151b0d23fcc0a8875f223905463af86870c8a18fc321868902a261a4880986b10161fac8a690af085600d41389131012a044c0888fab2ab63f3ac35c75f0eb61d8c322863f0c8661ac88098873117429c8729149006a4e72c43d0af30fb09c4ab758698c861d7c880875f1eb21d7c3b1868702a261a4874586b8ebe618c322986ab0c71d8c3af90e8ad2310447a252f185b243f281cd02d207208747884ff38d0e4bc20a8d8630d1218fc32286870eb61d7cc3e98871aee307ca5595852d221e6438d8bb51a2e35cc6408d710272075405c86ab1fe605447c25887b0fa1a2431f86870ebe0ae4618871b17de621c6155889878a06b2c43c6ab229961f63af86870c7e1a24c31987cb10b1324ac6587db0fa3204354914cb10723a48b4955eb1031ff4c3fc89b22bd61f615982b917dd61ee2d994a8b0f316cc2fb58778b7212b2bd9d7b3291561d62d88538af430e64bd058738b26162429c58718b1a17cac37d86f1e4a3cec10d8f30b0df61bc1198227211561be84a821d217961b62dc8538b0d708b4857570f80265c3ac34c42f30cf05d488e92f5205161963558bf8b0c71d7c3b18096b0c353e40c7585f87361e62a77c59d0b9253bcc2ed3090bc958261db9608b0b71f243cd58598b6245aa97bd52d0d6e1e1497b58578582499ac2ac39b0f920f52c29c7c729a960ce38f9832b043168cc108ab705662aba381c7b92d221c0cac45851a44617aac10c5a30b3a2af4c1097938f8e5e4ac27c66b083d1c9e35a87270f3d20ee3be8263107656aaa49d4870e16524ac0fc3b12b15459e1a49166acb30d1cb2c5521870e607a9cdc267273550d61d894348a330e34a9042d185a214629ddc06b27754d56031935490fb0e2443e5423875e508a98ec0632639473e2d091ceb09b0ebc662583f870e60fa863c2310432431aa95c3a72a5560c63a68566a7bb1734c1885e6a70b1c94b8b9385269e4f7429f584b87560ea41d38cd2b0936044be598479e7e10dc7a750cfa19e3ef413d8fccb08b16842d18976b0870e440c95841a94e2dcac0fc391303d586e1c4961ab07f5a240c9583da33e529a776d4a715c13ba607b80f301f23bb2080c10702023ba2c1dc6790c55577625195dcafc30c8c2b34ef5afc23bd40838fb4af535ea4c1c81071df160e6bd48fc4b027604479f98131e9d6006c008f4f044a3cb2c1bc60d084960d697a81aab0670e7c3cf57b3af6623bac18d461113160be14d8c8cb05b006400580d0b05704940a558298382070c48c58278b861e7ac12c3ab242d608e2d0859f187560862d085a31585607e1ca8c8aadc3002c164813f2dc1572e1ce95cab03b11ec52953538a264d4ac0dc07903051c661658718b03310ec87855a187225682c0bd60b033d6046c0890f7085e444ac0ad8111e7e604e2168f44b02310d421d90ecb01f167c2ce8d7ab01b167c2ce8cecb01732041f78c84b01360245b982a516d96026158829b170d601e2cf859d16796016138826f1f3d567e2e191ad0136567ac01c6410c8a0beac00c223047a432abffd67f080d5ff6321840aa4cb16842ce8d8686330ebc9328318aff7168c2cf859d17955fe62cf859d14d15fde1cf87170f3d562e2e6958aaf33221c2a7567f873a0504021819a9dd73bac08497989e7359fc79c822504763caa79cd67f1e5e088479c57f58ece0c02bf9c39d2c460bf417d81cb2c155fc608481031e915fbe2e084a4afdb49c42b357eb8396073412d42158cee49c410a57cf83965f3abf4c409001a18aabf3d71301a95f960638022a6a70b249a953e18c964f82bf1d3c50a815f8607b80f91e255f7e39682faa4b316842d1859f179d1c6638c9258afbb16842cf8b42afb757341e292f503595f662d085a30b3a2f5abebd05d2fab1bcc83357d386d61edabe8c08b0239) (q (ReplayFast.packedGroup 6 0x22bc0fa843505da286410b9293095f18bc76342ed8ece3b3a0fac0270dba22bc40991c314320a5410b81f505da12bca1d41f583ea0bb617690d5279610ec3748e4285db1e0c3bf82ed0c9e1cbc28e87671d2618b6318843b258d07d626486df03ea18b236fc6df03eb1d9c0fa46df8cba1b7cb2691f88dbf1b7c22286ef1d3d1b7e2c58595275e295c29e44af8de63a5433888d8804f013450c8217004e10ec21a84ae83eb07d47348ea68c5b18b43178edd1d6e55a475144afa486390a013ca19052a085c6e380270ece3a4c0158dca804f28646e38e231dce013410b8a191b8e22cc19692fd115e214c92187e70cba4c1418284af04ee3a346fb8de501363a449558e1d00c61b7c740925125a21514078920100fa009c70646df8f0a1e0436f4e919d1a1e143c0953d1d213b9e50c8dc71c4622cc19684af00560aa4aad4e23a1aa085c9e54dcb8c621e0c3bf82ed0c9e1cbc28e83f5235e4f2a6e3c04d1432085c9218dc722a62864257827724f9371e10b804d248650ec50c8295049e371c3378ec49b8f1bbc02692432876372c3388dc69b9750ec33d95691db5371ea1d84af04ee1e04bbc4a5785d64a3a50cc295049e3af214ac0f904ba1a140e5864527b6371c3c28783287618ac74d859106ee1e041bd85951d0e10bc14a83271b961a2c5318a190e6a159c52b4dcb9cd60df41bb868b26ae0a34771827b13b5371e77380f90396375c32286852876372c9ed87850f0618ac6e387850f02525c95b8e22a92f0fb446353db8f0a1e0c1f3973c9c5305f4714539582f638429b5c6c719d54d5e3c09682a56f0df41bb86c304f60a3434589da9dcf03e433e825c9dc311ec1f94e698f0a39963c095789c873a6c7438ec50ce250ea711c6d51bb5385e75e84351ba9231e6ea8e9b085e3a1a40dce591cfa231c92140f9998e03e4214881b25ea0f9c9ab824d04a21e143c181cb0ee6193c6fecdfd0c553826a1d8dfd8ce237ce3748ec491b31ba475a481b81f24d5c1838e9b08621bbc86c43079d3610b474341f58dd23b9a0f9c111035d03e612880f903e607d474e41f381f2094410b972f0dba093473c82431cc607cc71188530f0201649ed92c124a2490c13b83051c12151495b8ed283eb0944121824d01f20f9c10b972f0dba39e473181f31c461e142cb85910b16072c1838ed30cbe09ec0fa881b0612236476b481b9da6192c3728ed0860f109c6f941f38f0a1e0402a9395060e490c32a81f310363b4a07cc0f9198f16441bb81ac81f3085c1218e651162470c07c86550cba331caba40f9842e0934b9786dd0f061e0407c8dfd260a0c147048e170cea15943ab4e1790a6085c36e9243260a0c1470b81f704ee1e0c3c08e432afa1d5c3378e1302f238fa721c7850f02151420c8ee09c2f1e0c3c08e7d0cde1d5c2a28565083239ca704c305049a39dc10b972f0dba490c42992551dc637cc7218ea524a21514abe81791c2d331e12183e700761e143c1858b0b2a072ca1d862b1cb6193c0ef8e69269a4dac70440f981f2109c6638dfc9dc354f47504dfd8486398207cc24301f23984663c0591d35231e73980591cb103e6121824d007603e439d88c7198e525a6f9c24d07ce09443c28783039619c4a51862a998f231c66386f31ce9331e18486f31d71231e02e81112ecd1cee2c8827d86ee06ba07cc37b06ee090c12683272e5e1b743c2837d0f021cec14580f904fa1f9c13d86df1bf909f63c287811be609f436f8e6681f3085c0fa8cc71be611340458e5f01f22bca39dc243042e5cbc36e873b03ea398239dc2430f0a1e0413b873b1cd609ec77186df8ce21b7a39dc2431cc2090c126972f04f609dc1bd8377064e017446397e901160f9c3c287830f02072c07795db0a8a106c39d862b0dbe1bdc3278ee0afd3090c126827b06f60ddc19380d9081e1e046ad85d3286a23b43ed86f309895cbe10b8243115e39949ab536b82424daaa9ec66f0dbd50ee3c2878303960f94328862aa6af094475e481b84ee1b7a347c27b0d1e206a732c03b0f0a1e0c0e5943b07ce3994328862b0ce21bbc37486f31db654f475a4e6587ce1e143c181cb1cca18ac32a867126ae596e3748e8caaff1ba476d4e658c96193cabf865d0dde3992abfc6ef26a23b72a1dd43b1d363e1c74355758cb6197472e54978de6397aa1dc6ef0de643628fdc6e91d41454e3798eb4a1b33b04a9c8eaa9bf739843f38dfaa1ab18c43178e8ea057199410c934b114e55ba814c39b30b53e0e1388f829f7f1934c2c4fb3abb6577a779cf7d02063bca7cdc4e30d4e473a7c6c6ab0d522d0a7c3c631085a4a4a115cf0d046e08ac8154f67826a5afcb4241b983724cc276fc6c9242d39b61c986a9239d395e1cf85b5292d380609a81b72cfa46f48b748bd87725cba3adc5d9076e06b20ecc05d25d5069e3af989b034e07642b1c24b21a907660ec842930c61d7c2b1455fb12a44720d3c75f0eb6618cc4d81d90abe10a488091532262069c2b1d89530ce3d620d3c21704a242bc01a939d100e1b742b192f5223a19949a58fcf022213f428081a730f1158e9ce88070dba40a445e830700aa44740f9844b04f23f3a2afc21708521324c4b989304a2092c97a90d52202454c8579029006a0c1c02a939d100e1b7492181f322a209e49e98fce83b3626c3af81d90abe435412591fb3131) (ReplayFast.packedGroup 6 0x1bc476d43f385aa583a1f8c02b115a1e143bf83f31d1219141f883f31d1200ac74187850f021b8caa38e8c87e700ac7418033004e12cc25a8e8d1bee47841128e5a87e31adc7454033805600cc45687850efe0fc4bba8e8a87e300ac0198e8307e21bb474443f18c8a00ac0198e830f0a1e0c0e586e31d1a199c9ab862a806700ac45681e1004e1e143c181cb131a00cc32288db08ea20646154033931a0fc4096802b115a009c2c5877f0b2a00cc327854107e61bb475b8523117d0fce7568ed508ea148c61a4033931a18d41f88033005622b41ef81e1004e1e143c1877f0f02072c50c8ead08ea30ec4ca8993187a0fcc350862b10961b8c32a86dd1da61f3c926866f1cc63b5c39992c094331bbc4c64999aeea3ac24c6c02b115a1de476043f1804e162c2ca8e11278214e41f84819932a2062480c6ef1d590fc61f888db80563aaa45fcc410d4e30d2441c02f1dc11de63c2877f2ee90fc6708802b115a1e143bf888308ea0fc432286b71d810fc623b8475004e07843bc88bf185a0fc446d89011bd637040278f87116648e49e44901804e4bb473d8dd902fa38e246dc0270b220ddc0ec81ac917f00ac20784588ef3009c9e0802b081e07843bf892b05d6192c3bc8edc9107009c01588ad132a0784615840f0f0a1e0c0e584590c8a20623bcc4590fa9196e3748dda83f308f46ec41f58d8e3b6a0f5c22504763962015c1e103d6236c48088bf1d0e39dc11d8e771d9236f4317865b0ef24d4445888af23861b7442981f5005638446ea81f91cc219dc3c287810daa37ca0fcc05925a607e49288e21060a1514abe402b8cb600ac96381752a860fcc28385cf08ce1694441490183d63b2476387591d9d236e0f58ec90ec23b3a3eacc31185a1c2c60444b9897221ca318c1c10bc907ae74388bf03d62404013859106ee06bc4c6859106ee06bc3188731081e078401385910f0216542b38ec51baa08f461791e1009e30cc730873503f10a561938227247907ae4808295081e078401387811d7a3a1c762845f0076236c1eb8ec70dee468449581eb1c220b543ea48db8c6207843c287811cee236c9888e6091b7016446d498d82223c8a495c0452745240637488bf852a3af240dc37106ee0f3a14ac645052a22fc279879d0d061e043c286d51d8a072c3c1862b0d8e206a45fc295117e286432280270f0a1e0c0e586830c56003cb998591081e165439885671256152c710899912020d444c68e769333088c11c8e61049239da495c999057624aa4c6c37106ee0f3c4c64a19852a22fc32280270f0a1e0c0e586830c560dc41bb8ec90ebe1d8c1e88e77131b08e4480c901057a263246cc9350d4e248240dc77f0f0229ec55586a71d810a5614a881b004e191497781e106fa0ddc3c0920d051a230446c82bb15ed23663c086c905762cea460cc330d922ffa40dc8bf004e1914977829503c2072c71f87850f06040c567891d044618ac3368e66852b009c32292ef117e013c20781e106e2162c39d810f03420a5433686691182399c7718def1c7e088c97e8b5f0fc6062c36e8e1324aa4e9440d48c18e7607843c086cb01d24daa45fc59106ee37540f980271baa115c04a48198d0618aa3cec7850efe1ada14ac02727a107863ce81e1004e4df421493af052a20649d28dd51c6a05f473b41e1852a078446348ad804e165c2c584a725da1292446ce9b1baa10cc75548198b161654ac9479d8f3a0a540f08e171d391e760f082951baa1b7e21a8e9a8c5b1e74be38b2d036a2b0214ac377052a016c2c8805d03611236214809285ef072440c42958852009c9ff42039d363af421890d883cb009c0f241e183c203dc1018e89017b009c9e24003917e23043e787eb000602f2101c1e11c1239a4b2d41e183c2080c0e587830f0a0f9c6fe420383c210ec214938f00c237520f0cebd01ef072c32293da804f009c12280f703c23a7410191fa83c3009c1228241052a072c102864b0c9e0bdc33c81e103be331c3c2858b0f02165429c848d0dde1ba436a8eda891b39e493c939485ef03dc01382450f0a1e0c0e583e50ca249341028ea10dd23a72102c7850f060f9cc1d40f98f021b5207bc0f901ee009c1228dd70f0a1e0437493111bb503de013824501ee3af2101c7850f024c4207bc027042e1e143c1865b086a03dc1f28651249a080c3c2877f25721bcc3748eb52ae23b6a101c2f7004e03dca1d8677040a080c21a865b115e214caa18545091a05a40909394891b388402b8ec885ef009c07b87850f0619441f2924d04821ba473e40f7886a013c0138241042e123417b8e6f1cfe22b40ee8f87005622c445991c3065a55ac03e846f01e203f407b8de324ea37d217bc48d086a196c10b87790dbe00ac17b8dbf02f618b217bc217115a0bdc01584350cb61de40bd8db90c5b3e1c45888af2386214c316956b2a861694283852908ce173c44648ad8c9e1e0c3bf872f0a3a3e1c8d7862c8dbf1234747864f004e1e0c3c086ef1d161ba474696832a8112360138241091a38a4737448d842e009c120848d086a196c027802b0c5a55ac28f92f9115e22cc429832d2a8601f491c86df0206389a36fc17d01fa36ec23385cf0b4a1de4439885d0dde120a246c62f086a22b2013c0271cc10bb6246811e804f009c14ac0f91ba907d6216934c804f0a5450c80270dba))) (q (ReplayFast.packedGroup 6 0x212c37b87ce986b484c0c04c318eb2159a616c4b10e6625c426c85cb1cda2512399c4b10f0e18843098733185a16cc2db86b712c61a9c2679060985b1ccc92e4c2b8eca5c5a4cac6c720c51cce4ca87330962257c2db87af14c6188430d8c2b15ee1b54b3b4c2b932a1ccc258895f0b6e1ebc5318c0b8c42186c60549958962188430d84f1132a258c2db87af103229ec605c6d50d8e38fa4cac78709e2188430986b70d4e41fc71c8af68e671ccc60583e71c5a10b44ca8e36981741c457b83e7132a07e257bc3e907d617bc2f8859894d30f9457b44b187ca4144258899514d210b48334a6f84de40aa534c3e720b126561f39059132a41c24dec8a727392656399842f0852186c30981a70eca1dac78a906d20de411c330868d042e0944125902f207600d402c83092b764e724c6c7932cf9236ec1e952e8ddb226c2f5464b8df2143628695ce8b8b16bca36955e8a4322ec37a44b18dda236c32587e309622a0c0c48021001e052c09a8ffe8963236c3f1864b15065d4c4c9873309620e542d78189030e1e1c3bd86210c26008400b800f003a13cc53785c50d6e119ca6386a711ae238471c87dd231259f42e3852110e51f8e37687e320ba17c483847e39c6a2062325c7e30c951f961e081ac8c971f9446d864b13291f961f283eb23a61f945ad464b87ca236c25883950b5e008400b800f003a192c2798a6f298e23843ee967d025a14fc39294331411192e46d851d0dda1e1c3108613131a192c35b89278d4e44a2480c3e707d6556246dc6ed0b5e457453489010e6612c41f2889b0ffa45a446d967d299645ccaaf812d014a1c2434f96fd095213cc493874b137929a63998a6911361ff48b494cb08f6557a534c6ed0b5e4572480c6ed0b5e24042f485c71815240639983e51136236c4808a6898170f9c1f585e90b921734536955914f526560108017001e00744ca8a6e96bf02bca094b5b8b725c5a57bce872311295e431847c94331ffc43c852693330e5c1ea498d9506192c53948ad87560f2a376c4d9099222b44c685b30dd926363c386210c261adc0c48021001e1f8c0a58395131a201447194c714d204d47f0498da9960294acd898d14d122b626487870c42184c0108017001e0f9400e89990d6e29bc45686a721f12666310861b0c2618943258a832b36201447188492be52636456898c932b5c7c4974993925e5af4504498d87ca263423c9052931b0f947b9492b872a1ff48b49645299524063fe91692b7a59f23bcc68b011912c63bc84b114a922b623b84750c9d1e4e8cf955e89630f9c1f2905120b212c444d87fd22d21e4ca65955f0b726072258c8ad14b616bc2f584b10bcd1de64568a5b0b5e06243c383e50a3a414471a88db113617ac2f384c90b8e1de42e2918891b71ff48b4967d0a4645ca456c8ad0b66294c3c386210c261adc3539068917f1b1c83548ad8c42186ca548a630daa1b1c71f88198bb246223f1c3e507d616c43f1853b0fcb1c2409696148fc70f941f598748b0720142c147af8f02175c8c4479387ca0fac3fe91692cfa45cc09687090a811de637685b30b96296a399c3e520a11bb61f483e52a26129c34f80a50c9f5884aaf464b87d20f941f585b90a725a6c25387090d3e02943c945338b265a6a297c0372bcd0fd6349869705210fce306953a87e304dc0998b6287af302c09a8b5a863f5f3c4c54295a00a05ec872423babba14dc0d1422187261aa42d08790840b0e64ace41f9a0ce4174218905883c31bc489f40f98f5e1b5207bc4950c8e1014299852f0f2a4bdc2f784f8817b00d41fa40338b6a40a2015c271045a48ea013c0bd005600cc07b8027099222b437887791d3d00ce013802b00663a740f086ed1d3d00ce0198ebd01f207843c28e651db5078601384c9115a1de207cc6e7004d00ce75e86ed004f00ac0198205004e078474e80f91bad078607b93e31b99009e10280330056088474e80270ed63a9a013c02b004e1a0c01581f90f0a1e0437286d51d41009e739864503c2009c3c28783039608ec3158239132108ee739837706f619a43368ea5052a3972110c0f7040a39a476980330dca07e2102c0330dde07e207cc0270b220ddc07c41f9805607e47408e9f004e08149f08dcc840b009c9768de7005e081474e81e10f0a1e0407e86e91d421de4988846f1cba55ac3f2955a840b009c9768de70c9607843c287830f02072c3ce82051b9a03f41108e5d0cda483431584f32d0624ec3638ea0844303f43c2878104460134aad87e30dba490caa38ea0840b0784013837d06ee1e0422b933325de3974750828d11820884753876b1ce507e60f080270f0a1e0c0e583e701ee07947448ed125da192c6f582050c5600bc73186550ce23b4c13d81f31bae00ec030844d012507ce11180fd009a492caad41e58f0a1e04abc8df281f311340f9908880671e143bf88ad133200ac74a80f7120100ae015803307e207e407c8ead07ae3adc32781e1004e192c11e823b044a373c73a8e5f00760c7c49581e51d720fcc707464f83f200ac75880f912010f5e11e823b1b9e0f5c73a40f9805622b4322879d03f200ac75880f90dca3ad207cc7850cce03e20fcc7850f02193caa3802b115a1de40fc86f11da107e601588ad0ef2193c01980270f0207e401d91a103d107e637681f88c9f12cc01588ad0ef2) (q (ReplayFast.packedGroup 6 0xafcc4983e50eca1d7c87e90ff05b24954184881106810afe1f28413091a02ec015888301f2094c01783c920a103e61f280bb00561234209888304a600bc1288a730496085c1f3842b006a431402c9893034e1d948978499225900be86d842b21bd00ae015848d082600bc12890af01760afc02c802b08261234017824b01f2085c21483e522024534767987d038e201c7e786dd0222490c3699150857f00ac209848d0ac600ba015c02f0ebe1d94246841304a6092c12880f90176085c1f2802b0cca016428f85ff102647dc15f909721b643f431b8ff2857f123410b8413005e092c12984290ebe02ec07c82510eca00ac33282bf00b217fc40991f707ca147c1ed863530fa392c7dd9091215642b408886f706121b4c34790a88bff188430d924303ee09dc2ff92550db25ed22ffc6210c361b648a7451fa1f2429c8a590e5229200d424cc9bd24a90afe05d848d01f2104c01782510496094c3b2875f0056199410b83e52696204c8fb82bf311643e215fc0bb091a03e4209802f04a2092c12987650ebe00ac33282172696204c8fb83e509760afc31b827103ae071c97890da857f02ec24680f9082600bc128824b04a6186c3b2875f0056199410b934b102e223c3109091215642b418490a90dee1ce43d086d4838f09c4815402b87b60f9485f90b9210e433486890d3038e18f401a802b05b21bdc3308807101a1f3c46186a10e1900be1f280f9017600bc21686ef21f100be24c80bb1f9200bc25d9140805f03e489f84991f920f9487b80bb091a085c20984290c42186c36a86d904ee147c078811320ce3e8c15f802f04e611ec865866510290afe10b82470486438c85288f72ade202c40f83c9057d147e27e85010b661eba24cc4990826044428f842915264512281c75901ad126600b84130222007407780bb085a104c088851f07ca10a424c90fb05121b4a24cc0f907ca02ec21686e121f103e6209842901f2044c24e850281f3555424c842907d20fac3f58599103a1e741f4955509320fac3d687eb0b32188430d80f92282177c36a40f9aaaa104c088848d01e21e741f4849907d61fac2cc846f0176085c310861b0042005c1f282510496094c41985ff1f4e3e247c7936901f21b54bcf8fa90bb605a41848a69144117fe04c83e50bfe421c33288e68bff00b413795350fda203c91d956f0bfe205485f48339f823f347b28fbb1f7a4da49cb82772e851e763d680bb091a085c20983e5106604443ce8251049612ec7e08f651f763ef49cb80592a911e763ce80ba90670fa4aaa849907d61fac419859894d33ea42a58f6e914f1f348384833885220762ec85008fd71884309877f0d711eb6aaa8499017610b453486210c360f9437490fb0daa1eb4880479d89763f2228fc3e707ca0c1c75e45038c261e7428140bb891a104c310861307ce008400783e521da207486182470486092c86e909b222600d421b910d1066202c3f588a701e2044408990591f863e5c377809904de54d488e9115017611bc0c4818b0d6e3ff43ca851f0295229e209848d07ce2074861824b22260f9454d90ec8a07140c57b944c90670f9c1f290ed0c7a00d4007801d277200ac4538f96903b0f9c1f290ed14fe426c01a848d042e104c40e910d086e444c12990dd20b20f2488e81a70eca446c88c830905b24e744198340914f044c068849d222920761f383e521da29fc84d863d091a085c20988a72226094c86e8a9701e2044408990591f863e5c1e4827904de4cd440e82be952f104c2148017001e023a369c6290c42186c3098021002e003c312801d0a0213f407786d50b660a1436948a787ce29fc84d841308522a5c08881131f863e5c3f388a7277129fe1f383e521da123410b841304a2444c21b865d221a2d6c0788111022629fa5adc3e707ca43b4246841304a2444c54dc437221a10a454bc3e71d364474549caf70a0129fe7cb93931f8529ce1f383e5233912360078017091a104a47bd0a504e244fa47ac26f1f49220e44190f1085a449a441c431085643da209c883082623d447b4a6da612149a47bc41307ce0f9486e842f21b523d60be8c3c91e70acc4e2488387ca0f9c20998110ed6157a39bc5db0b311b1638e851e88270f9c1f28413302a36ec7a74691893a46b231cca730d4e2a8228fc3e507d6575a209c3e72d2236f46dc83e71e8a3d5431c8a6d0d8a2a4c53f851f11ea172c20987a11b722a4c2ce88f3110613241f283e7302a3d3c6e88dd307b6157c0d392270f821ee47ab88991136290454b86f70e6e21cc8b483890d221e4247aca9b0c42186c47a46c58c360f9c7aa8f451b7a18841f58b5b1eae159c2ed86d51ea61bdc330863907b61b1c47b86c50e6d2d6e1f283e7302a069c7a74a6d8c260f941f398151e9e18841f58b5b0a7216142dd86b71ea229b40d385669b7b0f9479f4dbb8eca157a536ca6d0d4e2a5a480c5db120136e61f283e7118e220c57b855e987b0f9c1f2905120b210bc78a48f58daa1b1c7a9488387ce0f944418f3f1e8a10ac7a4488387ce0f944418433087243b2441c3e707ca43c4217910c90970f9c1f59830893716fc2dc85c10042003c0a58977151204d470183e51fb60f9c7ee85b315422a5c2e48507030e23d4214859b07b6136420a8fdf0bca53bc24c849b113218e47f28f6910fe21cc44186910aa2) (ReplayFast.packedGroup 6 0x2d6e1a694e895ef22642f545638ac6035a4f5c94b096227aa552c5a30b3a25a2550c4ef09d2247254dc32103592a5eb42813527e50afe2f082be9527218c44f4a8986426222541c1d5232d29fe20884bc94e721a42f14a69a4460f2a52dd7cd1135290605c8f7c93fb06dc52049a9878a0a4a4a8c9fd135254bc4a84a458b42167c53b4a418bca28968de8518944317048c44a098b7215024f2c1591ecd27162668a34937b52ac1d095d892e30e8401080972d1657c2479c4cf08ce4fda135c9bd141223cc522826b12e20e641f283eb288628941608335138a27943e38aa12eb62a0c2de853893cb23cc522826b2f0625c24e2c8f3148a09ac4b8978311e62914135897107321d9c93649bd91e629141358971133f0e6429149938e3e1f1ca7849918d7660ca4b1c7812d1924d68d388e306c256fa497c70b1fd1248606484a691fb1cc49cc48f7899e5262473c6bb30a5236627f906091875e343fd429584de0652135c26b11862792135c26b154a1f0414a426b84d60a561da8017012e0f544e2835506960dbc4cf96cb01d20ab4497426b84d6267c15789c484d71df43d78a09071a061c14a88d9144a0b041d787c7154227142d7884911ae238441a87dd04d6065246cc3b50c26003c1a481fd079e0db40f683270ebe095a461c29d1389223e1cb888386a20f3a3d7c3970a470d449364295852a04dc2918a82852b0a544c94523852a220c2918970852b0a543d78970852b0a544478523025a2a0c09b8a09073a267cad6819b0b0a04344e28297261e2792447c295011600ac52d46398b8203240d14523825a148a14ac12d052a220c4b88639026e148c5414639852a220c4b88a092b6a18e2441c133132518e6541813713250a5609683e707ca00ac52d845b08be13cc3d789710a462a0c09b8a09052a537c31086130d6e18e47a8452387ca0facbcd42958f5e25c40158a5b09e604b41f5959515060a54a6f86210c260f9435b86392292148c87c4295825a188430987690e3e1adc31c82948f5f04b41f287af026614fc3928a0890970e840d1480b872e202a419c5c129b5207e38f881d873e0bf240cc2c7077e564240bd08d04463c9a40ac2fd06e60f3a408c77f0b864622407d18f0321203687a847b1f41202e163834305f91fb61c496408fd7226c42f9510864b0b1c1a183b306491f8e2e584cd11551f3e8de85ea8f5f04d454147ad87624f723cececf23111e2e54484b112d10afe52f895f057e296a39cc4d930b91cceba591c70ff51c36258897c8da7598c81c46a1913645a4a43468f877e5962332c4d90bd118de27285e88c6b1734a4545ff836e04d4c30419981f629140cc8a4b0b7e28d427185c312b616ec51d859b0bfe29042e485070bc6226c31a87b914a2119ca8d46358b3603ec5228199149616fc51a84e30b92178c44c85bb1476141c2e1895b030e3b34a4045ff81f629140cc8a4b0b7e28d4271859b0b0a0f9c1f589010ace212c5288731142e17341d787a508e348542f1419988e206622b1c75f2b9911c607d8a450b82256c15fc1b70961066615f80fb148a1e1c3bd859b0c42184c1f28a350d6e1a9c87c8ebf229a1f344808a410b92178c44c889b22d21e2caaf895b0b7a28ec283852310e6401423881991f490afe07d84d9148907d62838a4081f718d407d92a101f60afc30d861330f607d427b868d0ac61efc2fe41f581f6188430986b703ea1e0457b914c8827040c07f8ef083eb0afc27e8457001e03ec0fa801d019e1e0446c8af70c6e3df420985ff14ed104e35384128c6f2364007801d019e3bcc07f88d88bff1f8c4b14413815e25da0fac5b70f5d03ee310861b0daa0afc015841301f6297c555845709ee1b1c49a81f50c6e040c60585fe8c6f376c57b41f5a102040c7b040fb8e66188430986370d6e104c30d86d5057e00ac0fa800f003a16dc2f886650d8e456c3538a5308ae13dc7b088d9019e03ec7d846658be2298c53d845709ee1a9c7af8103127507d62ec87330c42184c31b86b70826186c36a82bf00560fa41f585990cca298c53d845709ee1a9c6ec810303e91996363851f1db518de20986210c361b5401583e907d616cc2788a630d8e1764762859888274a142098aab0d8e17ec310861b0daa29dc2679063250625dc0da87cb1495104e94184128c4b29eca5389d08827497439985fb0c42184c2d986b70f96189420981b5146918964b184138d4e133c89441f58826188430d86d5127623640fa448daafe3b4215fc63500561894246891d057e28bc52f81bf0e65123631282bf0c42184c1f3800f07ca007422c84f10c6a1adc31b8665146a292c353868f0f021ebc57b85b7019e12344ad468f8c42186c36a8a510d8e456c76d8af68ccb13c415e86379232248449a83890e66531c46b88e52e2224ec3d785b7036a23f231ac5b50efe2062312c2bf07ce0f942b184f708b117fe57b90808ac700ac517940d054e276a15fc2bf0c2618943e585d9076e17dc1e985b50b620e5c39787768a3f1a9c35489b6857f0afc937448d815e3eba209c4f109ea247215fc3e7002e003c1f282bf08be13dc1aa808c87b708c410c90ca868317542b442bf80560d544c882af136909461db93c681f3094434640bb8bb200be2db85f6805702ec1f28413091a00ac441824b01f242fc02c8253005e0944539821707ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7ca88479d8b9a56aa3c5c3b11dbd18de2e686368a3f1ef406b427d825a064202cc7bd2441013e02c804f099203ec135827d128a172c25889770b422472258c39b0f8e4db213ec0fb04d606dc02784c901f609ac13e851f2f2612c2348c35928b112c62d186210c261ae425889cb1bde54bcc218a77014a372a28fc05901f609ac28f82bf12f9147e07d826b00b209f44a2804f09921734736979312ed09f607d826b057e03ec1358059154a013c264827d0b96147c3c589690b7e1f1c4fe94291401147e07d826b00b22a9402784c90b96179444d87fd11322394246894512fa39b4a5c8977287e2552246d68506b20e44a2c89d087cf0e44b42427d81f609ac2e580590c42184c35d8aa5009e13242f2889b0ffa1e741f3827d0bca226c8b4851f091a36ea1f3c00f003a035431086130d761de40f689510a322514363893e84fb1f1cac240598c42184c02c85c311ce01642e19853009e1a4402cc3e7001e09f402c8021073217040cf814f10a30d448b0427d87ce52cc02c827d144217041cc86210042005c007801d04d203bc0cf814f0bba4b949bb81688c37186c84a82391e49186e116822f1e750f9e07d804f09f20f9c02c8399009e00840078e2325ae148c0a743e78732510c28f80fb00b2013c3bc861b0c260f9c0108017001e0f9427f898508be044c04592d703d2084c0a7828f06a2252c42849858c42184c35c87790c36005c007868b08ae5814109828f10a261bc3b590b7045e3d7a02cc04f132a16f48da8113130a0f941f580590a7254fc3b4918c932b26142de8399003a578a4c2c985296625c42de8c2b002e003c046804f01f60f9c1f2962e930b005ca59800f12e2023402785bd01f60f9c1f280970a02117c3b4971693030c6c1bf49718732497a4b1d4f31135252e914822d0462086485d493f9ef640d413a907a90770ec441d492787365d1a48ed44b044121464c0829d1309016602780fb09f1013e07d826b057e013c4e880fb04d6013c02c88510ef213644ca485181f609ac0e081b7120e52cc4a2404f80b203ec13586210c260fa41f2804f10a22a6c2e097ef12c61ae40e080fb04d61de449d87c707b1214602c891d009e03ec13594b307ce0f94428808b0d161172428c1b7055e24fa3f4c97d286a252a03ec77907ce416c2599080809f03ec13584d900b209f403e8a21009e2a6a03ec0590c42184c1f483e50b0a129435c804f15361f1c4b8404f80b2249c48e842908de1de430983e7001e0f94827905720c6013c85181e92ca207b2027c0f1273e00d442887e909763ed40868f13009e0abc03e491d80b203ec1358927005626d448e89b71542417248ec02b00b203ec135891d296606dc4af491d805603ec13581c1123926de05280fb04d652cc4af85a3072226dc0c987fd113603ec8af826a936f03ec0db826a924f0fa41f284a7124e12a2404c1b72d0912363c8955f07262512122c7d70f21016607d826b091a37dc246861b0c2626dc346835507ca3874aaa90f3048a428c01a863d07ce443c4db800f003a01641258f4b085e013c4048f9f01aa38de1cc926c80b33874aaa90e107ca43cc12290a30c7a085c3bc913907ce443c86480591c6e490c40991f7266a3e7c95984bb1f8d38de12a82458ef23874aaa913907ce443c1f290f3136e1234309800f03da093c12293e3072e43247a5827b085e494c4ed49b78c42184c35d89b71c3b38dc3778e1c9c6f123430d86130a3e520c3464e1d8ef21b9489a49b78ef2203689c86e9226512361f283e708b2188430986bb091a203428f9128901b12341f283e708b64f8c85186210c261aec3e3800f07ca0074a55913b01aa20344db8fa08f3b25f453d952f13a1123607d84d904d509f607d826b04fa162c3bf86210c261ae4a898e1c84fb164413e877f01f6188430986b90f3a0df41b883770b161de400b83e907ca007424684ad021e5c1407785012a7e59bc1468247079d12363bf86210c261ae43ce87790a3e1232716c3b10d9e0374a184e29804e392a3cec37106ee1e743b583ce8f3b16442c5879c9c47003c00e810f01a126de13a89b69c3b18843bf86130d7e136428f8eb09c270eaca304e0f8b4e141c09b94929c1b08bc10c82311e5d382684282231e3d380e07d826a9bfb03a4b4b4df7899a134c5294a1787560ebc50b4df5a16608948474def8ffa226c8ae4deb875e485a6f2c1b70f9e14626ddca4514ee2aac4bb89cb0b9a06dc6dd4dcd9e8637347a34de381d24c3a6ebc0e92d95374e3de91c892430fa41f289209b9f0cbc9cc4dcd885a3d72493c6210c26249c35d451f8a3e272c3558a769b970fa41f298769b8f43d4888842d226d37061ac94c69b7f0d643c84dbdac061dfc5224dbba9f254ba6dcc39104e6064a386c70d155530b635594008ef3188430d87790da92a6e310861307d20f94b8284a70952249e2df86b892431704490490187320f3a3bcc0fb04d60afe01080170bbe0f1415f87c115350afe4b1819903860afa24dc17b1fa90afe48083c50bbe188430d8021002e0afc61e86d92b9a1d1cb0342bf805624044b183c50bbe17840108017124e06b40aa83210f720afc6168779093613fa493c4d90056177c3c085e10c42184c4088a210d6e13fc3bc8a5f124e294a3bcc61b07ce005c00783e526321de422d4c3d81d24d6a605c5a313f9) (q (ReplayFast.packedGroup 6 0x134013809104b607ac1b8858b0efe0dec2ca81f305f6302416d8ec70faa14e45f7865b05b2392a32dc0271c8e09c43798e7b1cea12549f841f380ae19f402680270122096c0f581f3183e013402b81eb0cfa009c048825b06f60ddc7678759064e305c19b8e7683e7013440d41d986625c8a048c057009a3b3c36f80270cfa095c0f5837106f6076417c809103e60b6c604830725ea196a0f9c02706e21dfc3c1837b03b20be42ca858b012214ec39786470c1a01742c883770f020f3c3e685f52ac647b40f9830717dd02460ec805d06e216441bb858b0efe1e0401e895f01220f3ca2f87cc8dbf39dc71a81731c410cb61968e768d03389c16c8e408cb70dec013837105f638a4116c37b06ee0c9c73b8e61045a3b22257c4af0d521a9c63344af9a621aac637422d843654da02bcebd095e1e0c767804d0cb61d943c280570d0218fc013822d1cee392c4c2832d17d108b6013873b1b9208b46e246818f061e1402b86810c3a1a32340c00f0f061e1402b92ef0efe4f6c315866d0d0207941be83770cda0a343c1878500ae1e044ad86df111a4ea40f9873b17f62f9c3648ec48e77009c11782391c8d1b7e336837d06ee0a343c1878500ae314c3658ec48d030df41bb92ef051a1e0446389511d89015e00797cf00ad196e013837106f6196a257cebd009a3b3c013837106f612bc32dc76505f512be767804d1d7a331c3af805d095e196c71a83c91ced196e714837706e20f3c3c08d230b220dec2ca91f30ace347473b8ec9045a1cd46038d0904965cfa32cc03900ba04840b491c1029d12be3b280271cee392c196c2d91d8d0b6e013832d1c8e394c16d8e06865b385416c82dd1c15079631f86b8820719b4125965280af1a14974404d809a25dc75e404d80ae01340f286de809b3b3c3b384af0ec21a04013897700ae01bc12c88530b220ddc3c0865911660cb40268e35020606bc56780e90db50136013837d06ee1e041468bff1182398472882a9009a558202bc68112fa015c734865b06fa0ddc734828d0e7601848ee47e780c224ea02bc97d00ae375426486ef21b20c1a02bc68112fa3b3c42980270b220ddc3b38761095e196445888af23ee1b7402b8ddd1cd6395475287e72f6e4ee46ff82771be20444b06405790a6015c6ea4853804e08c41128e4480af16542c88567004e196445888af23ee1b7402b8e491cba4ee43f38de71bf2044c9c1405790a61b7402b8e611bf6388408893548d031a046ea91df1d9e1d842c883771c6a06b4034831d06ee16440d685950ace48040bb8e108d0316441bb81ad00be091c1be8377063a251232cd3cb0d02196473549b39baa10f475549958b5e60fa4c8c2310432398a4c2c2711d81257e2c58595267507ce01381f312be393a0f9c27104de37b2012c27b004a07ca4bec9771d7a1bcc75549778ed63b3a4afc2731bc1256e6ed86e51bb1255636586c71a012546365936a928b02546eb95d29277044c9c049218072621a48cc1252316241e1b5819e9023136c8ae48098a1e14e20c7c135031d1fa61dc96e28ef30de41b782f88cd319a4c34868c88f7003c06097e488f3003c062932287e30fc48098f1102da3f621f8cfd31dfe05ac78343d787e20f5a23ac77908f23e7423a8f9288f311e423d90f08ef344a47d2847721f11c363868f17044640f2386c23d044a3c3a362d49f11dd199643b84b9a936537a1f2c87910c10afe2e8877d0a0e16742f1889911ca21fc3d287a30a9a0d8c25c404f815e50f2007ce03057e003c0279828857f0afc027800f1232013c15a89b2857f0f9400782bf057a24ea314c7312b0d0f961f2800f0566241a310c84510e20fa2309d78d15ed0f961d585cd09de0f942f544a591ca50d2246c5a32b2e488c4b443eb91360fa627785ea83eb0e0c19d83ca81f70f04a02402b8e9a2d6a007c02b001d01f623895aa804317746f1400f801e380a00bc5d70f61003e07d804f057e003c51780170ef2256c26c9062802f013c15f8a510b9a1df42f08779099213cc4ad8a35210238ec2cf95a708ce1f3490b889910e61b1450b8a3b2a1e07d2007c2bf01f601f42c285c70cca0fa40078017155629ec26688ab13a1003e00785e7057e1b14547889b0ffa0fac010968712f90fae44d87fd11322394490848d12f90fa600783ab0bce0f96a3d8898804300844c29728803b1f34b3b40178c42184c1f483e509e61ae4252400f8c52008400b800f07ca0fac00e870d270a14ec362814912422912386d7f912422a92332c2bf01f6298c31285a10b46167c52f895f29c6294a312c3ab04d71b1c9ee407d857e03ec6f1807d14c6276c1d5826b14be168436793dc84d71dfc408918912be166c2dd838714aa565c0ccd1bd101101f66f182bf00fa1dfc40891890b7e16ec2e581991132226c47287fd0fd25a1c547943513c101f615f807d1132226c472916904d62484312971113dd1896a1a8625155509ae4a2870c80fb0afc02785cb0bc2066449098450bd21f3403e41999b7a199207dc04f01f609ac4bb8951038606624a8c95112420084007895529be2614362814e930b1884309899092ab013c4a8892112aa172c0e18a35136622ac525492189e624824bbc04f038628ba4b4c3871159256e02786c714a1255602781c31389254602781c3036e256a4a2d43513d524fe3e3978291cf) (ReplayFast.packedGroup 6 0x2954099891524ba5d7c27a86c708a31adc51886a720190c7e1b8819e847f04dc49740919c8a188c30a801b1d061efc2ec8091047e06fc7408a47149a16dc70a877b0d6e3a2473c975f08da16ac35388e10d8e174c2338edb1db245ec41b423f81e2003400a808f1d06024472281bf1d0227d452385b7250608fc10b831f0f7e293419787610ece0d345099857058228f4bad8a371396397c404423f8c3a18540e681cb0d1a5f244c540918bb23a0c3df80f10c3a005411f85f50122013471384fd23da39fc28793ad08a139fe74187bf01e2176411f975f001a073c00f801b029e39fc0cf836b1d19389e74185d90f7e03c400681cf002a007c00d975f1c4d02462ec8e830f7e03c400681cf002a007c00d975f0122389e7138169077a3a366f395de9c4f176400a801b267206b41e080ee81231efc11f85d92a1e024211fc5b10b6e39fa048c7bf0c4607340e5801b0bea13c423680911d1a202428784510ece1d942cc844d047e5facc478e269d1b003400f801b1cfe03448bb445190121d644e540918bea13c430a81cd001a072c72f845308a210344e5822b0a1e1d843ac85992fd602444c34e89837e28c2741c0f11d0617642db9415001a007c313940b0bf2053c8bb851b033e0dc4743d21b0b313a0e73e8e81837e06cc4ab4e7d8bb2502c544801f001a05247228e7d1caa3faa73fc01f001a05247228e7b1cfb28dc54589fe9cf739547f04a89802a007c2ec8a889cd7188c30a86b903962534735894103aa42da73cc9f52eaa28c2115c22b1e1a40f410e90309ceb1ff48b496a3230240b2739c7bf29ad39be15a89ae9cd725cc3548940931f262c4c787cb0abd39a693588d523a1242615397611211399eb888a0e9ccb16c4a544a8b950a259452a8a8a9cc71efc4d44e5f8c3a00548ff4e5d8e6a0c4a72dc34d0d161dca72cc5b10be5395609a81371299394e03c81849ca313c42f94e4f8f8a568a725c8ef28b139263e294509c8f1c748b54e458f8a390e2da95a29c830e340da974e8ad3159c2b4873102aa51aa71fc5db2edd388e19a833713e938761db837e9c2f1dfc1d091949c2b13c49414e0b8d52282a703c9a702662502701c1331ed137fe35c8a6584e609bc81949f993f21c2c5324dfb92fe02b449e431385820c4a6fcc4cf289d37de3d8935a9be307f490241019dd2040477b80fd1ec537be05880af170137b67c68ae50d4e2bb26f4c2910dba0a2a6f3c2912dca1ec26f0c257129625fa6eec3b730a9376ea0c872e938b17644e24dd787824a1a399c7332661372e20884c49b931a1412d4dc5878203a40d44dbd8782294a3f9c46709a21fcc43187db021611fc25f806f07da103c22f4dbb8a4e04b4ad64cc78f7e28ea629c5d50f8a17da0a9c1530f65239e8d687c7014a239ca554af7873216dc9f38af7033d30ae0d796710e2d307e2e489da98130d5448047538a2e05742b5474f8ea61d3c2594bff8b4606f4acb4af78eb6285cad44acf8742170c0a194f68faf17342ce87d7290d2aae9848528954b10442a74aa18bae1f0c1dc87b295371a7c912480f870e203c4b44a938ffa45a4b804a8f8a7a551429c4a7b8bb2224253bc3ef08f9298e223877294bf17a4549847c94ab0eac0da83830b5e5d3a529c5d9250e003c0d64a518d3e614a525c7fd22d259f48c2878e948b0eacac54a3b8b6e533251ac24924921162517c31d2ba528862eb86da942f026c01f800e940306bc30cc36b0341082630b8347058e1864306820893fb16d42ec83a1033e4f9ca8f9287035a026c00741538cde4714349815293df1d1cacc49eb80ce10824f0c6930ce212ca37ec6fd24121cba4edc59d0bcd274628385c90a9d272e2ea931e938b16cc27a85f8936f0e6caab49b580865774206864d0f3d26ce34a809d08d9003e007916c840b003c1024703801e1c0a4c2c00f2c1125f6007981692ef003cbf9495f801e5fda4adc00f2c45251600795ee918f003cbde48c1801e582a389c00f0e2522ce00796d4915f003cb6e488d801e571240dc00f2e59201e00795e88fab003ca1647b1801e57f23a0c00f26e11cee00796008e2f003cace46df801e4b3a36ec00f2a81082600782088d03003c3a0465b801e5472319c00f0e2d18ae00791d4896f003c98e4153801e054a259c00f0c55008e0078022865b47b430b846c860f176c3a287b085b70b6c7e684b5222d0b6e25984b71f8509d602e805b0355000e001870e848b018498d422d868e4812101c045274d07ce2d085cd048907ae8bc8b2503662ed20ebc50701ef169ca4940bd807a101a048c6811c49015e25288d6809b024407b8057009a009c2cb85910b1616547258e770c6608d40f58e9b252622c48fb80311c2245c4763832d273a075c0168de909422612048c0f70122015c0268e8723be009c7258e77046a18cc3c1877f1d364e1c94982d5065a22c48e191f7017a4e7cab7851d0e5e191c3558ec083d7477c04840f78122015c07b80570122477c33e8e9b1c2e1bbc10140f7a3be0c1a048c0570cfa0134767802703d6024412d81f31366398473b822d1baa009c2cb83710b22162c1bd85950876392c7638e870c9a45c407b88cd05f238447608de905ae09d45f4422d804e19f412d8dd5004e0dec1b8870905f607ac21a8e4b1d3600a4196939d045a201c97a86dd25a638820f9c0570cfa))) (q (ReplayFast.packedGroup 6 0x189c22a86d71c1614fc72a892e852b073c0e88295072e0dfa14ac23f039e074414a837e803f003400f8148852b0f341cc800d003e0d5404881491c0e104c7f5423f80360f3c1c08397073208fc4e389a7052a025c4a081cd03a2072c3e587c10ebe27044e6832713560ebc16c85cd0b5e39d4474889b0f4e1b8c2f44295839a072c6f0423f879e0abc00d8381072e0e6404b86a914162684ba68973030e07340e887cb0f821d7c54e8aa72e7e173411f82c110765d844f3423f8d52289a0f2c01b03ca0a5404b8399072e0d5440b8091047e04244bf423f839a072c11f87691c1a0c22084c01f001a05240e5893d130e266c09981090dad205e47c8e070396205a47cc709001a007c0e58091029223e44d382d9210523e60e582711fe9205e138903702ee3ca236bc2711fad0a561ea81e58036073c0e8837f079a0e641cb81cd03960794369800d003e052445a41e5879a5f3c4d086a912fd006e8ca83970732006c0f283cd2f9e1b5c3118615039a072c35c986e847f08fc40b41e5872e024414a81e4900703a41454295812e0d541cb8399082504260db893c8037465408481e507320e5c1c0801b079a0a5412986278122104e16c8413055e266a209c1b71cd624f216cc62712810a568ca8397073204240f2838100360f3414a82d9082625040488627836e2702112d087044a4292209c1cd001a007c0e580910292104c4cd896d03aa04cc7f682251fe1104e0db893d03aa0c260e681cb1be90b661cc8397129a02440db8a04852b46541cb8399021207941c083550037073400681d10396006c04b8413019a23e4486829511fe189c4a5833312221d7c19342959262557c47087dd0b5e240c48686230c2a07340e881cb2e9a1ae43b28793052a0b643af908b2e7e452c18489108f2742541378f908827025c3118615001a007c0e584130c4e5d3435c8765029243ac84a8ff91c0e0b74137894d1f2206dc08695a91409189e3c9862712791e4e3118615039a072c35c9095043242f2313c627012d1b5e49e86279342557c46b88e501221f044cd89a30b9a56acbb08982852b42d416b82948827188c30a86b9001a007c0a48179200907960f284130c4618540e682190d7240fa209c1cb0c46185435c903283cb0e641cb841303ca261c49e800d003e05240998fe083cb0e641cb83550c46073400681cf0396006cba6809710061d940f280cd021a412c819903f20fa0a2c7dc82d904f2274a209c399072e003400f8413134e25fc4a092570c4d104e0e681cb08260d5412a46278c46185409986b91fc9104e1cc8381127a26843c989a10b5e188c30a81cb1bfe064a084d19507320e5c006801f003603c406681090826052431386d71bf624f470189868daf0e64006801b01e2033431186150d721b5a313c01f001a05240e681cb055a381c03b8efb04323bf2209c4130c4d200e31188028827104c1cc800d003603c406683970c46094c401c1e503963de48258097206629943b289a705b241f236bc399072e003400f81cb24ae3de47f28a651c0d189e00680f1002a0232209c3552e9904268ca839707320244006801b01e2033431186150d72042407f80f1039a072c2098f851f163e7c10c84ff0a0211bc21484531f2a0ad48d9461d8e16402211fc22f04323cca048ce45012208fc30a862710061cbc006801f029e1b5c20586d70f960f1c30e8615039a003400a81cb012e0d5434680930eda242497a97c9131d1b5e00d84510bb20edc36b97612bbd22d645a8f3702f23c0245ac8b502ee3fda484c90902e205dc7ea49099e0205ac784480381221afe2ec94188d6f05f40b8901688a313dc937423f803e0034048823f073205243e58e450c46185431385d91bb650642fb85b30d7e251c73d89ff12ca04cc35b423f8122073c0e8823f0b16387211fc0910f96568a048ce4508a2024411f85b129522934baf86c7148e188c30a89af0d721aa483d423f948e27d430a800d003e189c397814f047e28da35bcfe51fd21c2c4fc86b11371024635b809112111ade4ab84510122391430a800d003e189c0a486b70e5e200c491940d054e274a491c923026e24be099896492473fa438586d71515200e48688f9124604cc49746b792ae02442d894a90d6e243447c8a55126d1ade2d894a9003e00340a4895707121144baf86b71426272c4f88a0f026625e419d8802941f253473385af11d21bbcb0d49f1839641d44f88a0e939716c44e54a1388a239f24e5c76b0eca1d7c8b589cb253527c683c89f12061283e3638a0e93e30b5c16e90490ece41da35bc5b129525d7c2288e451fd63f9c4f886b71fc527c622881cb1fae16c40e6876b0eca1d7c7ec916b1fd2388c4e582d9065627c24e5c1cd002a007c0e896b502d11ade31186150dce1b847ef8fe509ea1ada4c5c5b309ea49724abce4512ad251e7228a0b150a04dc7f04451812211444a389098b6e52a448449578566271a484c9090566503415389a4928f11442db8e450c46185452389af0d721aa4a548a4d2ebe1b1c8a3445181223914006801f0292262c4e589470dae114450946d78f7e2a22228c1b5139650344eb81331462188c30e86150f421b244ab86d70b661142518ca47036a25ca509ca4d036a25e24e5c915036a23e24c5c9f5036a25324abc98b11f2251e4ab940d054e251a4c5c6230c2a) (q (ReplayFast.packedGroup 6 0x29d453c89d70ef6174c3638961097a061c2d793cc9c2f0f741ef83e12b52385c06c85ad015e11fc42e8867238e201425f85d3155206ccb404e238b561a9c36385d31c3b11f493f84bc9c2f275c70e86c712f52d7e27884c916be385c24386c30f8613c426483df07c2388c53a89d72b521dec4b080d9030e16bc260886b0ffa29942e78a6b2982299c0d9959a9c47121c36184c907ba0f7c1f08e230b5a02bc23f885d238e130406c95a89c47121c36184c91c3b0f741ef83e113ae56a44ba80d90b561a9c260927f08f9385e5af83dd07be0f845248a330b561a9c23e885d238e4d6c06c84bf0b9e398c51f4b5f8bae0f741ef83e10f76515c5199631078a035c4ac86c3136216b4355847d10ba471c8c984c083730f741f081b90b5a2d7a706ca6b29c625aa705c6c709ba50c2704c3df07c2245c6f88e07ae22380e36394389bff0f8c1ef87350aad37ee1ee83df20b241442248f149bb70f8c1f08dda9bef16cc7284df5985625626f8c4cf09ba247a6f0c3dd07c60f842d5887310ba518a6edc91f0b5621f6353887c9b7b16cc8ec4d258d8e131a61bc5af0b562582615c6a72abd304635385c4906f20dc7254bf59466245ca71895895ef5e4c4924aa78bba5152296c077067a0612295c397249d0f6e29585730a5908961ed8224953b1c5c0d84a8b951644142179120951710ec21a90ee89431c744c195af09412076163881c951330dc3558bf4950b122498392028c47188c2ba8e2c8c6f16ac31b4a69a86659741894a6587c20f8c3e84a538776539a526c395239d03dea4380f711c215ec43889da948f0e248be963e947b019c8ba4a3788f24d8c0514a318bb222bc0d64a27892a587a50bc3b3250253a40fe83790e625d64146491992321662509c7cf2b35283e2cf863694170e84acf405987720e6c2df8058940b25fc9c54227a22e152c813421b84363cdc10e90908437086c1138f208467421c11990b8917303a414745218a42237a45bc8b7117223948b4969893ff1b1c8ad49fd93fa04cc09b8bc293fb2e6409a8d2492fb0434b344713848625f2006c00d0e25269e00689a6933700344cd4059801a01620a9c00d02a523e600688f893f3003450b49e1801a27823a7c00d0e9d27d60068dbc93e3003452949ef801a37da104c00d0411279e0068c2a93af003457b4479801a11e223dc00d08f5003e006800e840b00341024703801a1c0a4c2c00d1309257e00693da9223003448848c1801a257a459c00d118122be00688b2911b0034457481b801a2232403c00d10351f5600688068f6300343ea4717801a1ec236fc00d0e2d1a0600686de8cbf0034340465b801a196a319c00d0c6518ae006862a896f003425b44b3801a12ca011c00d0045015602a92c2804b197c01249d38b0a06b24e6c22f1e6902461118f28801b003404849cb8e8a57324e3d0b1138e435c10e8f5a938f08dc10f8f3093830e74ac1402d813200b24dcd35b0f99188e1d88622936713bc73649af8b42512ca4349ab82ea3c52389c713134f16f4315916a934b4ab4bf049a38b7e1e7a4d0c7c526c9266e07680eb004622ccbc8499784ba00ec12b462f8c5e3c72462d82d2e5100c68fb8030846b08d4462499184a602524c7c1512e4d262635893f8834f1dc40d38776930f143ca9449838742609a30cc1ab0352161430c497f8016001c0b4497d80764e324bcc89b12d925ce28c91bd12d923ce2d586a711e61e423d9c5db0e8a1ee41e187b2915f0d1c457496d836e45ba4b2c3b518111f9e22687e6831f16a40c74957866a615a0f2c5b103c925362dd8e46928f00e49bd47538bba1d4a4a0ce1713f924f60da9686901316c44044819868e2062393c5bf0e4d06e61c381b886fb0dd41be49378f7e27ba248c491136524c62269316925f59c4afc4923abb65952457c3bb115d24562e8942292230e744be430f87060c3a486c5cf2c39240e2ef97da8e7756d4bff437d86fa1cea0a9c39b077201663de815300b123fe3dc9424894314fc250810885270ee43e08292914316842d18b690b3a31044d0982311422b5c06494b32b96309c41995831822070c0a1836b11f2312c1d5978f03e923e695e84b726b522862d082b517f1220e289853a90a729a42f3484b87da2282418d61b1081205e3659080805b00b4418923a8daf382410c822f1e55189e3fe889b2b4d188e2778ede8c2b1b24271982488ab168c8af44138b6a49720e7c709039d0f561a28df0864f168440841cd82aa4afa00dc5a122bd003600681cd00350c26160975a8123003404842d98b4258fa14ac3872d125a1a11fc1550a9d07962ea85f2839f04b4c2c41cd839a073c1e0880283a317343d3418d815a06320e5c871102104262e1884a8123024415e82b3120502467378914803f0e4c7cd401b8036269415989d680370a7415389ae801b0edc006837107aa072c1a58355065e006c048800d0efe1e0431186150ed61ae4084801f130e268c4bf899b1312615c0e0899711fe0a740108982839700341b883ce821307340e588531322393200fc1cd039638e491f8e2504e225fa00dc00d06e2220a00ac4f7252d00360e781d1001a0e6c1bf400d839a072c00d81e5047e0a548ca839707320f34006876906aa024400a8108801b07340e58355012204240068015882648fa006c015001a0d54049801f0396) (ReplayFast.packedGroup 6 0x17446f083df07c200cc43a91c71c9d00ce72685d11bc20f7c1f08033110a1f6c727403389da169c2cd8e4d0ba239f40dc83dd07c60f7c2a687351d3a0e6c019870907b604b49a2944112a53a764ba94c3145139360dc83a51c9a1df46f084ed07be0f840c385a90ba629944358e4e9cfb1f2c0dc4de183721f2c26485fa986f2fd4524443f82aa0364a8341b983720e9451f843f12b2061c27685a9026a0f741f1852710ea0f8461b8a490ef6173c4394c3783720e9451f843f12b2061c27685a9026a0f741f1852710ea215c9958a4e90af0f8c1f0877d0ba221ca21fc4ed0372015c51683dd07c606246f088571102221443b885b0a4e16942d38a4917ea30dc21f4857874a06e451f8e7d149e17441f183df0a9e05540ac85d910ad39f66f084ed074a06e451f83dd07c60f7c1e292bf1282055452485a70a4e21d443f85cf0a9d37862db84ed037204b409b95ad13ed13b66f081b909da293c7328a389bc31afc6f04e2787c60f7c73e4de189da2a34a2b8a870ef6389c4b387c30bae061c1d28a7d24de13242fb85b314ce173c6f04e2789da1f2c0c48a3b1c4d13b627681b91d3a28e44ac81b92b6a27dc94184c90bb20e940dc8a3f0ba20f8c1ef83e112ae28541de81ad250e055406c92ca9d3b13b43e585d913ae502c4b34e4f8d8e12f2726c9d712d513b627681870efa0e9435f8a7d0ba21d6c6ee81551c9a392a276c1b909da28e242bd20b142913b61d281b9147e174402b8a2d030e1df41f183e11c9e29242d787d111d2215cad589d9281a245c276843e9c9f16c47274e938efa17447254e5594ea52cc4994c378372015c26b8a2c94c359f42d79360874b17541d285b70bee1f2c2ea83a50b6e17d426485f71caa06e451989b10d5629843e28a4894c30f741f085ab28da529a2e2c5d310e50e960dc83a50b8a398c52745c58baa39541d2829314f225ec2e288371551171602b85c514c10e962ea8e55074920de2da87c90bed0e9661b8837074930de2cd8c370bed20de0c383631be225821d2c6c70ba61df41ef83e114ca20dc43583a52326131a61bc1b9186e1f244ac85ad146530de61b89750b5a29d272ac5d50b6617d427a81b91d26245ca878a151cc6293c1d78e549d2716cca694e4b87c60f7c7254a5d94ba2aa2481d35b27a6240a747c0e10c5620ca735d62b0979073e8b487fd2cfa073c8b9491baa0a131a0dcc91b1d263a3c0dc85d9131629e44b087bf281639aa74ac7bf13893a3e3d08e8f250a1e847478e93037225842ec92971cd739ac5334a5d94ba13547034e938b6e52a474792829d23560c73f839d14053a3e0dc84c909ea381c53c4e8d8a9e05bc1e54e73809a166248dc2bd00ae246c26a8e731272381e2e983df07c2381a744c41f0842183400384089d07102440444e189c210fa740c675255139fe1ee83e3290e1c2c9234e7d94ca4efa73dd2bf125e576c90e443f87ba0f7c03c843e9cdf471c43a4e03807a018404747bb87ba0f843dd49c99532554c50141b9939206e4701932b12f60eac6f84e03939225041e083c5074a37c44f6829d139d37c61ef83e1099e174c70194589393120415989c898231b0c5afc7bf01ad12061ee83e10d4e16ac1c494c711be218c267847c837306e423783c71cde37c45af8c11127212044994e6f8b5a061ca068e6f2656503473d8e7c9cdf133c6088e6e9cf70eac41bc77d07c60f842e9883698230f741f08c108b8b1a9c2e24e6f854e27a22e2c3dd07c2137c2e244e7a98e5e3446b40578bb236f427384f724ba139c2ec8de31cde1b6c27b80570b3616dc73d8e7d854e27b273dc77d07c60f842e986c72e2223a43e881871d66133c4b04e798d8e589a737ce2309cd37d60da82949bb7526c0cf44e789ce13c42648057078e0f741f08ddb123e2d7c49c848112661eee1c485ab1be912061e283dd07be0f843dd80d71282241436188fb01721aac240885d238e3826adc84c096bf174c70444e796be139c209928312e9139e5af8e6f09cd39d61fe95189cdf104c02b8b5f03724a1453a44e7882624ca0dcc4e7037139ae1ee83e3143316a409a8a191279399e09681372b5a283272fc2c72c913956a2c886f1c492d7e6ed8b5e9beb1a9ca374ddb857a015a5afd28311f6061c95089390bb2015c6de85d31bb5015e02b8ddd16be39544998df507ba0f8472f84c909e2304448f4e5fa4de015a72ac45100ad394626794309c9b16bc2d48a869c972994440854e9beb015c5af8df49c5b529c35888df10c612126fac9d708a223ea02bcb5f122e13dc7168b5f122e13dc2ec9297147250344ec83e307c2061c2d48057149216d4a7088d5149e28fc3be85d1284e58e202bc18916be245c2ec940d13b2392c5278dbd1466015c6fa4e4b96be245c711c4f72541385e38487910d3e56ca5afcb5f1c2e49bca708a491c9625642eb8dbd1c4628ca725cb5f2505391e4408e3990ee149a70bcb5f24de385a713c9d712f5385e70b8b5f1492293c7138e2da5062562713c5d30ef6061c2d78a6510d638962e983df07c21b1cba04e2387ba0f842738c109c2f104c5afc4c909e22d7c70b8ddd07be0f845278a330efa174c36384bd10d61f6c4768e230b5a25644a083a528b1388e42f83dd07c2299423f8187014a46b44ac4e1787ba0f7c1f08e171492293c7118a329c2f0f8c1ef83e11c2e)))) (q (q (ReplayFast.packedGroup 6 0xcc2ef89c303720acc52143db8c564b721b3c7cd0f2d019601995b5140e0d9c51185d107c60f7c1f08065153e0ef41ed88eb11da1f643ed854f02aa06a406c8d2487b700ccbc9971114850d9e2e883af0e6a05646ff8335058251ca032c0332b6a281c2de836712ae288c1de8065125a20cc0a1813d074a06a40d79503115e163c51b43a581ca3a3a032c03300ca0dce1b98a4280cb00cc1b385bd236a4d14a5980c3125a18ac03288850fb63892032c5d100660f8c1ef854f0a9a05540ac873125ca288c032834b06550d9e01985bd07ba0f8453885ab06ce24b41ed84d1074a290c8da80a508fe2174742885686cf16ac01995b5140e0e3c2e883dd07c60f7c1f089c30d620f9452183ab0676529c46b88dd11be238c43f88571046218c423854f06ce12141e5816b04de0b7a1f2c5bd07ba0f8c1ef83e1236a4d141db80a5017e1214315885d01ca21fc11f81a887b700cc53885ab0ba216f41ee83e307be0f8407884d1074a290c8da80a508fe217443f88570a9e38cc7548e9702e227b427d43a580660dce15889c283730e641db89e6820b00cc1f183df03721df42e883a512de04141ed8a9f0b4e26745388373125a1bec22385850ade06fc52183b7035a05542a78e4b110a376c42d84e114b10dce019899d14e20f6c54f85a707ca16142c583731cfe281a1b9c51d276e0f741f1839d2cfe1cec93189a310ea149c096830103360dcc1bc80bf2ce2231a4d1c5d107c60f7c43f88570a9e38cc0b88dda87cb169c01983dd07c60f844e186b1248a281c1ce95ad034204b4052852707ca12124cec03307b62a7c2e086fb125a560c1ce8e0f140d1bee01983db153e169c2e8854507ba0f8c1ef84470ade06fc5219345025a149c43a887f10ae153c6ed815525ca27ac74b444780660f741f18e332d7a215c5038875026e149a1edc5d10a3a00cc1ee83e307be170c1d084470dce1b04ac1819f235a24b409695dd00ee268c4ce870907b621d4472887f2836153c2a68a2302aa1cc41de96bd03525ca45ad97708dcf0e842e189b50212011c29b840d0c92260a223c3a10b861474019819f235a57744da86fb1346560c8b8892d0f8e290c0df8dfa820b00cc1d2896f037214742a283dd07be041422390ed1e7e01846f085a50b4e29c454f83a10dce560c6e8892d2cde406c0df815902e6290c511834921b537862e8877d07ba0f8c42b8e4b10ea149c0b590509ba30e84a6f86c1112a2586457957c888f0f74742410580660e944b781b9088e16942d38a71153e00cc1ef83e129c624b43738171020a03d4a8346e787ba4142223c5d1088e38cc2b7c3dd07c60f7c0b881771c8e153a223c5d10efa0f741f188571c9621d470e43a583720f744b08e850372258428e854507be0e9474b856f1ba2382471943a5837225841b183a50ba20f7c6ed8de1088e1b9c75d4e1d82da149a704c59d07ba0f8c1ef817102ee391c4e846e78b3a0f741f186e727ba1e9c0bb8e3911d137861ef8e969bb73a5c4f6c4491ba125862ce85d10efa0f741f183e110ae392c43a852702d64dca2b7c061306e15ba1d2c59d037217443be83dd07c625844f688571c9621d41d249ed87ba3a1475483df13da111474b49ed92c206e42ce85d10a8a0f741f183df1d2e4bec0b593e51c3d25860dc859d0ba2179444c8e3310ad20761a3881c921b0edc4e99344839b21dca4d41b9837200cc1ee83df07c20734486897b154607042e481c30b3a24e452794b3073229e44e79421099a27b435586cb1c39073601981cd154625bc9ad80d9257e018c0aa803307be0f8402b8a9f2a0e169c73f8a070faa10fe2678a70839b06e41ee83e307be07042e481c30b3a07344bd8939149e52cc53c84cd0bc6226444d887f10ee153c1d2c16b0a4d07362ce81c30b920f741f183df257e05544e888810fb221dc44e85270bc604b40e687c112b907363e08958837300cc1f183df037225bc0e6897a837306e41d2843f00662a8c2e485a707c60f7c73f84ed183e2844398889910fe153c0aa815914560ef41a39398887f10fc486495d89b6133448b88331465243606b86c32b121cc41f183df07c2173c2a688850e731f6cadc84c689db0f8c1ef97ab237e307a21fc7c10b4e39fc1ee83e3087e149c43b889b183e00cc2768a06887f169c73f877b00660f8c1ef83e1087e27dc50383890b92276c9b98899114a0d8c43f88471d1910fe27685c9087e276a276c39d00660f7c1f096bd125a4afcac1935b02aa29c406c84cf2a0d10fe1f183df07c22264452887f10e6211c2a7836306ba05540ac816f0796206450a43a580660f8c1ef8a9f155207362e489db113221fc0e6854e83730f741f185c3074206e42e4859d0e72376a0dcc0331546015e95f91ad29be27e49ad403380ae06e40198e7d074a2a6451d896a837310fc27685a907ba0f8c71c81b8887f04d427641b980ae0e940dc80331532121c3618de110d60f7c1f08e0880af37840dc84ed07be0f84ad4843f0eb500ce2768e4d0066061c2d481b90eb6055474940339c9a174473e803312c2015c4ae81b907c2393cad489c5110a036447d87db121925864eb81b8806706e47218e9d0066275c4b04033806639342e88e9f10ba21fc727c1b907c60f7c7274e9f9bc20f741f094629d3b06e44eb89749c8739f47214e4f8a9e05543ad40339c9a) (q (ReplayFast.packedGroup 6 0x22648e383068f771d143dd8a75126600cc54f95cd0ade4d6c3618a8701b2172c2ce89ba8f7700cc54f859f0aff57349ad86c301b2172c4dd43e580660af41f28a910a4b24b40198021054e278a1f2c3e508ff138c3dd43e58b420f942d0847f257e059450d85cb03860cdc1b2447f88fe543c48289130d52070ca95447fa57e15bc0b180210faa11fc27d82a713bd11fe15389d487cb29ac494856f1d2229f20e6c899238e0732183d5cd0d8607361ef83e10b9612f20e2c0650aca08ec5548a99060e29e40198aa3039a24e427285a107ba0f8c1f0857f014a11fc430885f10f2226c0e28a4f07320f9454685270a4a04b4384870b14220d4440a41c5838a17aa2bfc1cd127215fc09692d7149e0ac44e7457f80662a8c0e6893909ca16841ee83e307c21a9c23e886110c621e446f8527151a0f94bc58a4e839b00cc55185a10fd2293c0198aa307ba0f8c2ee83b704a206e40d6967101b22a340ae8479099a15fc96b81cd10d51fa60198aa32a1e28ac0e1833700661fa4551430780ca2a640198aa30aca08ec55483072d5a284442b89392966293c0e1833b0fd1215e18396ad1422143c0198aa307ca293c0e2952914560cc43f4c5cb10ad0f962ee81b8860f17040198aa30b420f741f18a8d07ca1c2c508830711ba21e46dd46478a2e057409d934087cb2a340198aa30b420f741f1852510f22374183c033154608844e7423b8b860e8411d86470f7223ec53c8a990bba1bb45468033154616741ee83e307ca0c1a376c77f0a1e1c74a5f92248c8f08ec1d0803307ba0f8ca7894250e1258c45518a7915322a342ce852510ee226c1838a4f0d82547c4c2430780662a8c4b394e3127108ee1d085c300660f741f183e108de1bb447d94ab29e2509434f8709047622243f483071522191c53e48fb8f8e1ee452746ed874200cc1ee83e111f61ee4551859f09c612e454692250d3e11f40e1885f0dd912e62cf83dd07c212e4bca847e89730f741f1886110f212e247dc3a1295653c4a12869f0e1258c43f4c46f111200cc1ee83e307c22a8c54686478a4a138c52b887a860f1c4432383dd07be0c1c4f090ec8acb23ec2b2806512d638943ed88ed0fd123ee019896f0aca01944b5882311f62564019896f0b9a0f7c1f085dd076e06bc01080d912921b3ca1a886f098d1fa6a8794b912a515964bd8565006613644b745658aca25644ba80330fd225ba4bac033038625ba3f4c5eb1132471c9ad80d90aff0f7c1f085cb097d1596032896b006625bc1ef8251257e15fc2b287bd12ea16842e587e88acb56242b2911c8fd301944b5803312de0f8c1ef83e113461fa42b28e9910e62264a4e49a381b200cc4f3896e8aff01944b5825101b24afc019896f07be15fc2bc89a32b9a279e36189bb87be0f8426384d914e5268e2b28e96933b1cc43dc958892cf07141f4495d899a22ac482490d82aa24324a7c0330b4216ac53848898066222454085a514e1186637d861892870f741f08e2c911316742cf8a668df7039407080228ccb0f0438b81a889f7169c73f43e58cca226a195c105077a16f40d481af02b6163c23c8a3707b50416072950280cb151408280650b920f940aa815909f6259c4a983bd0df62564bc989750ef61684b52834b12f62224398939906560e3c4a748898b920f8c1ef97ab1c4e1f641b194dc865725641a585a102aa0caca4e85a10ef60f8c1ef83e11132226c43991690f1e1c2444491831ce205cc715488987ba0f7c74b8a631d091bee1f284fb02b2254c1de86fb00c90d961f183e10bce0d9444c835f06ba21ca42bc5a107120d92411c4d91c0d1bee0aa83df257e06a4411897a89f701942e483e5020a056437d8857111205541ef84fb143a4afc1de8a8d0352208e1d580d911a513ee2e481c302b2250c39d859f02aa208c0d484fb14ea0e9415e8932904717240e1815912861cec2cf83bd143628a4a718822928756d40aa8a0d13e613ec9a1488983860f8c1f0877b0b4220ba42bc1551472285495f83bd149e06a43be84fb1492168442b81c1122e039407083a5136218ac519895d1155215e1f183e1105f38cc9b944fb874213ec36f4621875618840fa4823857a0acc482473b87060cec1b2c3e307c2214c1b1836526e51bee0aa839902b24b9427d82052886287227dc06700b60f7c27d817120b113ee1ef8f4487cb041403283e507be0f8c2e4854f0fb22274440916910be0f741f084fb0382070c39d91ad014a1bec5fa859f09c611fa37dc6fb29662bda37dc3df07c617242a787d911d6208c533891f235a537c05f862b00ae0394a8186fa904746b405285c307be0f8c2e4854f1102217c1ee83e10b3e2944242473b8b921cec51c8a49122e56d42d089f70bc626c41c784c9294e1e44519869f2b0603241d2836b28ee06ba39dc5c9293a167c2d08e548df729e4a0d8a1a8dc7136c492456f874a4d6a2a6c2b3137513ee03285c907be0f8c2a787d9113a138626c85ea87cb259c1f289590566250a268c5a10bcd0f961f284d082a716ec0a944d189a225ec2ef83df07c617242a78889105e1f04bc996a5117a25d44a987310ef6389c1b183132856253a268c3df07c617242a787d9113a23ac44091691d260d8c1ae979312ea1e442f186e30f4d0f962d083e4888f177c02c43e5af2625d2032c105006625bc54080651546) (ReplayFast.packedGroup 6 0x131c361873b1486019439085cf152206d40008a2302ca206471f8a072ea62a02000c0330e76290c0328373036a16bc3c386090c0e000430186010c0a0e9c19b84811c820acc14a8a47000660fa390c0650b5e1dec0c383e307be0f8439c888a898f00cc1b9892d2b9a1cc43a28a910b9e131c39086cb02aa278c074849e86e700cc1b9873b80660a4c54887c101ae56243618731098f01942d7877b030e0f8c1ef83e10b9e222c39087db02aa584c263472180ca16bc3bd818707c60f7c1f09302890300cc5218481153d1c3e1db85dd102a09420cbc197028609b44fc86df00ce2a9a371c5dd0cb606c2358c83103e9184eae686c3039b13640e6457f94ca49022b2c0c30196008a292c3dd07c2167c2718a5e89f70fdc2799873094d0d761ae94de897316f40b1865b0c5639d2252c3890b4224d416c41cd839a457a23ec3c511f11076021926286cb1774ada850f0b7a0d748b5819f0a760674390836b06e20ff437e81ad013a196a1aec5dd0a1e04f40a1826d2a46196c011841d154d09b62ee850f0b7a06ac0d78a010cb60ddc98041c5a36e27e49a2406580ca15940e2826d06ba0d921d2c5dd0df606ac2bf8a0086bb11f42d085cd0efa0f8c1f0835d105e17340e083a50bba0edcb3881b9124a13ec48787d512ba247a1d2c3a525ae031425243a5874a00fc252c0bf13090e9609694b3236a16142de84a514ce0edc1288021074a59c407088b2894b46d42de8585025a0f84a8783b704a20084b3880d901c222cc1d28a1d13be0ebc36784cd28610e9627d878913aa129443a435d88fa0e9427d835d038607044fb89170bba0e743239583146612e40d0819b0b1205043fb44b98b4202944a189b086bb16841f185cd07c21df49b9835d03e60d8c242c6e527b90e961d28a39038612121d2c77d0b4211f43c385cd0f4200cc1f183e1074a070c0e095b5122e27dca878021071e28544ec89b1075e0b0413188390f9a3b2a1d2c5bd0efa168423e85cd07ba0f8c1ef83e126e6179c1ae889b113e45a442d878f0e1212142ee8f9b14665b6c51684eb122e03241d28a00890b16841f183e10efa17349b9835d0bce226c8b4878f114a211c1b1958b0c0e180c300873b0fda4b34387447d8b9a1df423e8a6b099a22ac4df447d8b420f8c1f0847d12520704417447da966560c51f839d03861cec501436580ca0d9454a826d038a159423e8929038217342428a7d2d5e10fa23ec0650aca07141368365152a11f47064485af26208c51f447d874217341ee83e10b3e138c25c85e30d6229f21b2c56506ca215c1b2826d038a0f7c128950f01b228a41d788d286cb071413685cd0aca11f452481c3090a29d42cf873b06ca283419783371cbe28a2242c1c3075617343d08485150e1494096814510862832292c5c12c222972242c5c10386399c21f447d838a09b42e6856507421214096852508fa070c309843f2b061b8c0e187e92f1e136c43d46138386184a43dc3ab03ea243a23ec3ab025a17343be83dd07c60f8443d88890b3e178c44c889b10e6217c23e869f130614dc7424889838610fc2f58a67114a1fa442381f513f521ee1d5812d0b9a13340e1843f14ce1fa44fd8843867607d441f884311ca1fe431a81810e620554ba84525838a09b42b285251466167c1d085cd07ba0f8427184b90bc628e4358c89b10be2a6c23e452588de30dc15a89b0890b537c2b242d785ae411a21fc3dd07c6167453689da84db07142b2806500662a44136803307ba0f8421f8a9f0a4a290c1cc89c30bba09441db81b901b206b4540815d0b4e22244968485033e4b5c2e080a51c5a29c2242c5a700660f741f0812d13f21e248db887b14e2218c35880b10909222601981b915020edcb3883df07c2378c23c89e325ae174c367812d098e39bc3c44525806606fc29247f78df618640d7865b06ea028a21fc03310ae290c1d581bf125a538c6f88a7084db00cc548826d087e00cc19787f7140e264c52183371cbe288a3fbc03306760cd4521943f144510fe0198a9100662a7c136843f140e0cd427d8a23130e2a0221fc26d00660e74b5e892d087e1e3652182b3138510fe19780332966494c53889e3076237c2170c3831cf109b601985dd04da04b41708a4310ae0edc54f81b9035a2a040aa87890fee0602170c2e1235a0eac136812d0bba00cc54f8389079620fc420884311ca21dc3fc8789150206040aa93fb25690b86170843e8f130f741f185a70a4d10fe0198a9f07560e241e5884122d220fc3be83dd07c60f848238e3320a241c43b3906d087e41a43c485c4887f1a7c251894f2f150b8601983dd07be411c82c905120e21d9c4c193ab094610fc82e426d80660b84521826d1502537ca878a9f14460e242d38e7f2e46281c42095ad22d217043c88a710d62270a170c3dd04a24b5c04d898500864142136c5dd006609b40dc8a4284db143c2de877d00660eac4a6916b2d5a2a7c3849529140e0e2451183cb148e0b04420857906d220848b482e10f1a09b44e148618cb65d4242bc5dd04a20edc8d694df102b27e40d647e98b86143c39581450a7915fe05f865a860f0e9c429423bac1a46da0e2c56500ca00cc11d81c5060e0f942bf8a910526290a2bfc57f147e1eee3e097828aff1d142d0857e87cb2a541498a48860f00cc1f28a9f152a1d143dd84ef12ce))) (q (ReplayFast.packedGroup 6 0x188c15a8ca88fef1a6449747e98b4e5e2a3e9c1691246048491b478d8ba6589a3a8c3ab074e35a2002c783240d000600080048c17000430546cd80021f4a311c6cd0c27184c3118751050a0f7c0d985d90f9650aca05814d1fd61e2609981351a691d461ef82b516f51d3e6fc8e0b10d60d64bbb462387be184c3118bba8e8706ccb8f473b8d4e16acae0885d10c6239446f8dc128b1184e14283df13ae0ad4643428587be0a1430982bd1b15184e30986cd857a0f7a309c613050a1b3239cc3ad06251b361ef8739190d198636687a30cc212f239cc1c10c9d188e3048c868c270a141ef82bd1b1918260d9874a86230b041884285850a36cc1ef86090c262f6c4b282bb1885184e0d9874b194d182614283df055233f2302d6cd10de50d2142c605050a1eec1ef87c109b60edc2e58999038216844d985e916f6289463543dd89fe4172142c60907be18141ee81c10c46136c304896507320f7c0e083b72f062404a21876706a21dacbd182850c25188e3278caa850b0704142461389fe1af482f90a320c208c45444285873246dc2e088950186067c14281b90c5649842c680ed0cca595cc3684971de90a161db814f0246048497281ad0b220dfc14288be87bb188c0e085a1076e2dec65584ef2e3e17343098a13192e293444d8c9f0d3e1ff48b48519299659f48b98c6b014a04b4384839706a20f74b7e82fd18f2100c1bc82c91bd61b0c6f34721a36e225493080c3115e1992304c6050c121eec1ef81c10f82035c2ef88bd0e861ce43a5971f2ace4b1434c87208e730aa45c7472187be070464b832711361ff4a65959b014a5dac64f46098c12181233ac38f1f3518261ef81c10b421824327c5cb1365182627786088c4707044d985cd0e962f7a309c1c1064d1826655878b18b1181630283df09de1f042e586071a7a5e0c6058bdc8c0f1f04a15460587be07046da860319fe18144b282bb188918162778db50b9a07045ee85a30bd2226c3fe851910a234f2301c4db0c4517162d18bdc8aff385c3c7454d858e514a292c6db21cd11fe2db93e7033e00fc26343df95d211fc1ef44c7877a28c404d928688ff2ba426387cb012e0d5423f44c7969a153426383b90a4a2afc1cc94448aaf0ee46e94525852a06dc5a644c7969a0a5426381c31655131e2928afd169a2ba4263896508fd131e2638abe8a4b2d34292854d9656070c14a452596a22d343ce88e922d214945a7822115d114965a684c7127e2afa263c1b7052b2ba414a83de87a31f1405d4295852a131c6ee83d0898f2d3c26389d7157e15345a887c3090e2ba435485250c9d15362e98294898f0a541e8c5cb16990a5614a8b4d098e37741e844c795d20a545a684c7157e275c1ef44c787a20a545a68b4f15d21aa432784c716a21f0c2438525a0fe5a9c1379036898f212446b88e52b564664a5c8afd0e62131c58e4295852a2ba2276c0d91bf10f8e09383e2852b0a541efc2b316550a5614a893f07bd131e8b3847f855e2b4a1f2c89911ca1a447cd4295852a0f7c3dc83df052a60845a886250f8e2caa1f1c06902d10f7e1ef8ae8852b0a541e8cb2b05662ba214acae906622d3c14a83d1088e2d421e8c331169e0e6cc1083b709b21b1c1578deb07a22b4c1a48b1c852b2ba414a8abe87c353fc28c43df969e0cc6354839309b2473a14acb3f01a629020e6ca5b2b4d00ce33a803280cb1d3c4304001800217141f28a4f0566273a000c06500021d14ae686c3039900061ef83e50aae00041f183e10e620cc414a8a3909da28fa198c557000228742768a1e852b0f7c2ab800107c21cc403283870c065c8c198829509da153214ac2950afe17142ab8001152a280c3dc89c92b0a16fc34f852514d50f8e3a383e1ab9a1b0c03281cd8aae00042d181cc87bf0f8c1ef83e107ca292415e82a7126630f44f443e18c060f942ab87b911fe5cec38188a30702286c51981d913f50f7e2ab806500020f7c1f084cd26b603648eb43e38aae019400085a3030e0f8c1f0877b072a1814263860708fe172443987fb1132235ca6596450bd111fe1f2800108fe28fa263c0010b9601941ca877b0aae00042d1818707c60f8443984c70ff6226446b812d299617a48b98791014a1324384869f28e1181e3bd83e50aae019400085a3030e0f8c1f08a6b1466172443988990bd20a9c27789dd187a247a302c55700ca00042d187450c25180e42288710aae019422a8000887f172c7cd43e5887e0f942bfc0650002168c0c3877b0b96155c2bf443f8002172c21f87bd0aae019400085a3030e0f8c1f08ecd26e510fe2e2855700ca0004bc98a8d026a172c21f43e58002172c2e28aa9078e155c03280010b460f8c1ef85e7113221fc30181550a9e0f92301c5c5257e2aa2300c7252db5171600080650b46155c1f183e12a3661fa2abc065036e00021eec72510150a562e58000806747442138067093d0006019878d00660a5454083dd006601942d7800111ae21244e144c780ca061c1f183e114c10f76bc98a9e852b019409a85a907ba0f8c00088750a4d0006019800115461df4032818707c60f842e2400180660a545488001153e4afc0aa85df078a06bc06c87b90b9e0f8c1ef83e12b12035c39886c31236155a1f9c3f32589120637d81ae86e70efc3a887b6852b00cc0008a9f00071ee44d440018066) (q (ReplayFast.packedGroup 6 0x17742a28a9d14ca1474287850d08ce2efc6ca8c8b2a5e1fec47291c7167d2a7623385cb0bba1d144e586c32b4a226444d91c70ffa12f4207931f0b962cac5df833116e51be62e58cd719be2a745c3450d8ef6119c2e595a51132226c47287fd22d250d45e081872abe45ccb3e943310e61ab437c812f0a192cfe1d886cf0f5212f4398947e94cb172c2f2889b0ffa1e2c5324b2baa4254bcb428c84951b1774b1e96970d862a3257ec3a515fa2edc2d18cd701a21e2c0018d8295fb03440018afd19c2167c3638deb2a1e331257ec0d10006167c14e878b19192bde09a8d1a95d300e408a43a58bba1dfc1d240d1838603424d4c5dd0a1e2bf4a9180e5021e0f6a462cd5115d23652068caf7118a17844d480d115521f3258ec5dd0a1e16f41b2804d0b322bf407080e5065a30c44d34afd8b7a177413680c514012aa61ba950f0bba5efc4e583c526b64afc361967101b203840ae847907b62bf46a48d811a320c246bd49a9918a5efc4d48b1d19ae2aa46c14b1d918a5efc4d48b1d0b9a2aa466f88ab18a12c766ca85cb115632321bac5dd0c8e0dd406280bf0df6186632d81aa86eb17743238abf0c32196c37d837495ef2314bdf8af713964d6c36180d9036e2edc57ec5cb14e729cc6fc4af7918a5efc0db8bc1170e2aa62e5807c918b1dfc2ee8af7074b170c8d6951f118a034405f83a50cb6246428b849113061d642b548c5a35a0e842e18aa9285250944624af7800606dc5e08bb7170e172c2cf807c951b03645464ae99b120c246914abf873a05040cd4aa98bba1dfca5585c3235a547c2488919074926e63538cb092d708846d740d1aa96070426d80d0832f0aa415a8c5081a30af40688197056a25aa373c1970c061b9a068c2bd01a203643dc89cb2f7e1b0c4088899238e2a344dac2b519051b9e66f8c510dce335a4b5c60318a124962668b268dcf172c4174375835e0dd44b58a00832f60bc67040d181a2178427f84d915510346aa585e126b61f344dc819712ce170c1d0877f0bba13fc37397072cd20344345809d0b32143c4da84590ab606aa373c4db0bc213fc49241978bc21f34aa585e109fe040455f81970dcd2afe8d882b69373178427f84d9155226e41d08abf15d2552a0cbc19712992ba62f084ff09b260e2569c16326292b260f680450082042255fc5c32a3e0684b83808e92cf00dc4b349b98bc226e2554d7c701a63dd4aa59809015a02bc15e8c8295474a944294a9f84ae097401d808e95171d842b5475582ca1d54ba8420da99e0832386ca8b0e192a761ca8f9a8feb05347f54683a18e428a106d697041a1fd233dc41b0d0619ea54dc5e114552a661518b028f5b1b243d64a95acc24f443694749a3965fb233dc7490cf52a4611e822f21651fce05787f310012a362e5944e95175dfc91f47378f021cda2ffc5a30bfd2a260ba9020950f161495d47f5ad2e590c371410b8bd61fd408542338a1e14ec119808e8a874ca48b8879e8a7700f401c853a8467017403094548437150c10d823295034e842b34a7da5463c5253cc60d26dd20364068a758dca1bbc89a454384363cb2103c20702ce150a382c5950e0a0dfa538c5a10b3e33ca536d1cb0ebe19b4bce856c94d70e3c1c68bbe925304dc49485e494cf143c9a74a659b122f04acd8d9494c75c7c6ca4a6193b646f4acd4a5d8e3e297440f4a5f88b200f42304a5dae1648d252dc4d92f5d29662f084d92ec5295e1538ac8945713645154a5187123e6a527d06720a24e1c82c49758e5a25d2524c50f0ace01ac95a4a478c4a33d2460c5bf1181290e2e58467099a12fa520c3a71c8128fe20784c4947316842d18bbe9467168c2ce8bb8946336246919725178128b62e697b29457140482e4a29807a4ca2512d56d157a04cc5864a23a3be431250fc6a72f1528762e58df894370cdc58b4a15811e3c4a508c699141b02842364a0787061b1c19d96269407211443895a693f752e458a49f78bd65ddc44d49f3868e397a4f6c4c90bd127a65948b2f290e2c1a4f3c5e1114d1a7634e84b293c716842ce8b4893c30eac0fa49dfae664df422f49dd91322766472919893ab1d643b082fc939f009cb2f49cd875627261d8984c93870e246a249bfa40600e422f46878d061a1c25949bb87822a724d8c5150ad5268e19b833b1a2903de09b80f693330cb42cc497b951637324bac40130d925be20d84b292d716240514967807204220ecc38303b12576030976692b336046bd94871a31212e425853892a717741e081af035a057438b494f899a2d12184c33506112526a44879c9287273484749398c461f1c43d4935a42a1e72499c20104b124b60098007029d048e00c8123276524a6909852c924b3e740798fc481eb3f3407a8f52923f188c49f887a92371b1ca18491787822502489c3e305151c6e3dc80d72b121c6c39e487b90f60f7a39ec73d1035243eb7988ae920b03ac31548fb868e4e4247cc5a30b3e2f3246ec077067a060a469c59f0f1522fe2e580dd0d9637e2445c6770ead21ee15a887a91130ad4655463783765a048de863690f70af4643482b905623aa430c5b30bde13c473948438d3e589241cc36b2c191c061fd84a88d9b1c042cc460b8d9a182a418d4b918f120be2d085e92376529a411c823016202bc5bd4823992e02b45e648158d4e1aa464b462387be) (ReplayFast.packedGroup 6 0x236635e85e11bda2362701caaf28662b7250bc349142d37fe2ee8de3004937ee3bf85dd0a1e16ec38e8599151e14e4c1986490d2a1aea6f8c3372b41373e2e595a71b9e22941d383372b7d37be045811e9bcf0fbc87c4de1808a09626edc1fd04b529ce3638a729ba702c435595c09ba33bb45974dcf9ade20bc63f4dcd956a02c45b84dc187aa5c326ddc143027a038c07380229b4b0d340fe808b2e6d34d6417867518c534ce1f794689a4b2dc4a538bb096a3099c36a4af9a86654bc6374a7381b2287251fd4332a5e31c2068c34322c10096068829300490ec65a888d6804b00940688a73147e0ec40db81c117162be442b83750bba543c6798cb9037233241848cec947f29cc01280d1036e07045e88b4510ae0dd42ee950f1b5e34cc0dc8d65061236921d8ca73004a0ec40e0829d15c90ec606884b101a209441db85dd035a057437d80d92ce20ec42e68d2508f21b3c96b87a70072011c47687db076e1784bc18901023e1dac26484f9147e117a692c5cd24b233f6362943494e700940688cfd14e606dc0e08b951606215c1ba85dd2a1e341c66181b919a60c2467d4a7381a2094406c84e30b9a167c3638a7299fb034412880d90b3e172c2668c378d9629ca618c29d155d302e14e8b80969b06dc0e08ab0963b2bb456f8add06122b9a43ccbe50fc62e02400c5cd08e21e8a1f2c1350bfe063c2be857b10021ffc431887909060f9429446fda99654bc65843e58d3e2c7210ac3b10efa5e12012c025042a034437e83e4967f177459f450d8a1a496259fc85703725ec258ec70930bd29b6a198c6691a7276c8de83e6842b085406885e109b213fc1498b4c842b009406886fd07ca03442f082930db61364365908120c61f1c10a84f88dfb009406888d30dfa6034bc98a708dfb13643638deb0df9234e2e680d107621b3c3d388ed0fb61eb42ba825101b2136426146fdaa1e3322286d7932ff50f961498cf4804b13341f282b50dfa009458e80d1052614321f2c6fd004a2c740688adb18ba0a4c62f85cd07ca283a37ec025163a034446986fd05361d2614986bd137241a237ec8d305262aa2286c50d1601189e5ab94a715dd009606882930db62cfc1db85dd035a0944070865b010e543c214907120d600943748a6d20cd09ee2e58626804b417478a903b20d6043c0128f76842b0edc2ee81ad04a2038432d80872a1e59c471a907104f608548e58a6d041a1d2496c845f06aa0d3c2c386fd0ee52fd644c8b51a38e28725a7cd07294e317a59fc5e1167d2d3636d86cb20c51cb6339821083c71cb40a381e284f740ec13d906a967f13e482e4b2b976654bc63f46338c6657da58ec4b101a12bf66f78ac501722bba54ec5e10db613fc89e86c70d962a72554c29d15dd2a765ca8c2d18bd2a4e2e595a694fb0e141c48c9a94c306dc530492589b624922a1c0470a85284e0db8a1289f716e427d4197857a065a53ac6f114e9273e45a8a7c8c5f0bc44e743318b960cc2309c7870c2514ae1d9852a845308a431749ab82e626aa523c3af148d27860e189e094d70e0c5354a8d8892380a4bec05b12f928be1238a2e87ab0eec1ea4209877608222b4c3af0ad11bf632686fc94cb0e545494a4782b23972246c1bd091928b61d483a71991270e1c288528eab0ea41d58b028dcf0e241c38bce8d5b0cdc37346a3836e2ed2325c057036e13345db40d189b2034205ad4cb2abe02d405486a30d5a182a30acd4f294e31ca286cadb15f228b458143a581722b82152d52f2866318a068c3a50a1a0344152864b0c2a33d46798a71075617342f488a5108e07d43f68cb913e6332230ac5cb14ca17a42d086148c970a941d2850d01a2270c6798a710b9617a445288470fda33243aa8ced01ee27cc65c46158532326a152c3a50a1a03443258a47054a1852516c5cd105d18562cf85cb2b4a22944238615071220bc3f68c5f189e0eac51681f507960ef40b287311b9e313230acd07153a0eac0fa89f319810a961d486150549291e068850d074a270c2cf85cb2b4a226445291c7108e2a3454e882f148d2a7662e8cd114a30e14b2049c3854e143230ad50f06ea167c2e586152b4a268c452884703ea270c1e5464b953a29442cf85cb2b4a2294423864b17262e544e48389075628b40fa83cb077a05943988dcf1705192e2cf85cb2b4a2294423889b22d21ff444c84670a8a061c2f6893d286604bc3258d07198225a419b89f319a129461d4859f0b96119c30a95a51132226c4528847155229445f24aa983ea45a43fe859f0a8a061c1c385ed127a0f2c09783371552192e3bd978b2c7e21cc356864a955335144f98d6e953b0a9c2cf85cb2b4a226444d88a5238e1ff44238a8d139254bc62e8a478fda313a4e4cb930fda2e121d2c3a513910a962cf861505320a9457749c98006143406889c9054e2e2c2d18a4694cb226414c88e5286a32724e4c0030a1a03442cf85cb2b4a226c3fe889911ca0a9c3c585ed127a04b44a688c5ae2233ea3c5d71117291be649e8cca8dcf0e1cb91450d95fa5efc06888c50a1a1e2c66b450d918a172c57e80d10a1a1b9c597882f15c1143628688c515fa5efc06886f9163a26a483248c58a1a2bf455481972a951be6a8783750b96569446288991392523a286cafd2f7e03442e586f90a1a36047368c828f171e2c6c1450d8b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1426c8bad0b9a249443c8cda804b17342cf84e3175a001406a8a7d09c60edc1cc859f0bc200940748de31b8a5084929858d0b0a25fc9a291b52afa4804052811d00d201ac27c88b905161a6c8d092c90daa199c20e896506a21d9c93c85390a3a0fb42388989055e3112238c831107a327a20ec983083a117a012c4e30b9a167c2388024993f327cbd0979308ce029465486a7090529f60e680d492d345fc9a2487981d2081a0e6c3992885035653e85c91aca03545e081b7039a323206ac0d5036e381a06ac0d510f22e5436d86cb1c76387a06ac9690b3e17242f3889d0ff2226c3fe80051c5a03a46e2815512fe576c51f80d522c2045419797809c5b167c2e485e711361ff48b48c2b2866061c1db86db1c3e341ca6c8cc29c3f119c271859f0b92179c44c91c70d9638f46fc84bd26e60364bdc854725ca49c4837496992d2381e6058879a96221e2605cc0b172925a62cf85c90bce226c3fe89689bff1b6c365906a9acb29f45ffc5c90b3e138c5d6c5e31132226c47291c70efa119c363919928b212f42a383630fa129f60028a7d17be06dc5b2cc2d195529f600285cd14fa2eec0db81cd190d29f62e6859f000a29f40db84e316ca2eb423894b896cb00140db84e30b9a167c5ff8b7b0bc6226447291990e620abc8b38b6497ff06dc2e68925171d29f62e68a7d2b4e226444d88e50ffa20c4a978b45a9722eb2012d4b9004929f62e695a71132226c472916914fa51641ac94c7287e2f7253ed5a711361ff42cf81cd28664fbc63549698b3e0734a1993ef18e12526abe8114840f0ef40d781a90b0a081a492c59f12911ece07496d31b8918d63f18b7a840f0414195815b08f245dc08a80390339013ea8f927929bd0096a1a8ccc800b013c0128bff038637fc00285db0f6648443a28a7d0d861364a878e0b066e0e9cb91884510e245742ba97b1040e143ca3f420794fa0f2c41f8845238e21c48ae8571097900166ff8bff124a013c00289690c6a2d146b28385040e381a6b2c2bd15c9081e2e68207057a601a5a2c3a10b861dfc287871d129a489429c952d0d761a542ee928c8c6b013c5ff800512d237fc53e86352f62081c2e68e068c6b013c5ff80050c69081e0e182068c6b18d44b4c3ab074e359231ac04f17fe001449296ad11f637fc53e81c30796211443886351b5e0c9c5a2463597fe070c02789252d5a23ec6ff8a7d079621048b4883f11ca00942e686350f4e1cc436189690e120b6470ecb430562326a103c853066e382a002cdff124a009470e83a10b86081c1dd8a0b235a578cc1682652e52001428792252a5a37a270ecdff17fe182402780250bc21af43e6802b09b213fc89d82b91bda0ac45f84dfb9bf6387c19d8e1d0b3a0acc64a4e1f8566319a70ec1c32aa123ee19d8e1c840f1d341dd839d068e0824163904311f6081c42684b302be2234b5b96e900460bec132862e9c172c641588c749c0f2d141588c9c9bf70e141c18c6697ff18240278dff157726d459349698bba0f042de916b0ea629240a189a70e2e5452220c67f00f61102492c9251bfe013c4b48abb05622dda4b4c04f1bfe24944fb950f12d22ffc0018e2c97ff381c5a249699bfe0094027892513ee0f042ee81ad2a1e168c7058bff1c3e37ec4b449258c1217846ff80d3009e27dc5db8b27190602b4492943c9c5b168c8af88a50566211c64d87ed18e938aec4085189c4f168c3124e25a86634624b4c89b114a1ff4423893d12d20cdc6ae48d3976e360c6418d7b0b9a234a70fc89b114a1ff44238969066e358c63a8db903e5387619b8d0c9c170e141c38b76967f36041988c8291b345a411046098c12013c0e088d91bfe2b9442b8b3f16862f4626c82210b96512a46cc609009e009401089f68c130a4c0128021009e23645a28c9d0c12215c1988dae8c132f4430494b11b5d23660128021009e1784705839910ae136427f896511b25bec7898077056a2fc2705c4d91c15385e03b8339030538363e394289c1700842e68e0b0a1a17a444d87fd1132239470689b329f62f3ca1f94b9175138364fd89f3297231d2705c50d15ca2aec1c885e91cda226c5a187fd2f265a1459e4e0987aa2fc2703d4fd19392fd655d9433161529b668685191751258e4b185ea941f50cc1f38d2c93f729b45bb49f7836e070455d43e58b3e2b141f28b4a876309c416f404f809e00946ff82930006484436189f7038607049ad8dd101b20ec24fbc04f004a4844361935b01b2172c5fa95a6887f5eb421f8aec8e9327dc63e404f809e37fc3a487eb85660af45774749809e14ae2cf81c30c49013e26685dd004a0f0402781af01b2543c4a981c1036e37fc2f084ff0a56547c35e8ded225114ae55a94371589013e26c8dff0b3e1d240278a0f0a5602c435587eb22b900ae0b2802a8a57215c2cf8b310b9a17a444c88e5238e14ac4fd4a0f90ae2b846468a0f113223948e3852b14e752e4639452b94e65a5a027cdff0bc2034c295804f016250f2027c52b1bfe034c3a485e11c0e013c5b9452b8e9237fc2cf80250a56381c6168ab69c0f52c4012452b8efe2b8457785cd0bd2226444d88e50ffa380c29594b915bd14aeb4b8165064b14ac14083248e9337fc2f086bd2c6a37fc46c86bd0bc21d243e68c8b0d4e45323a4c5dd0b3e5a743a480d9102222648e386c71439) (ReplayFast.packedGroup 6 0x471c2ef83c51ba24d6cb388467099a036407084c311661b0c0cd95cd01ae03144ad89d4816b167c2e485e711361ff444c887f016a0e7c097952f2e762e940ac87b9284a56243148bb8825f02d41cf859f0b92179c44d88770ffa22645b9818f11fe321205ac59f0b92179c44d91690ffa02d4a9794a7177d02d62cf85c90bce226c8b487fd113221fc8e389ad16e6322c0c3877b2abe59f4a65892b08e604bc9b98509054a02d47358554816b105c20a80b4854b05542a4849f01b2290a05bcc87016e30b45dd427b957a54bc57341318a5602ae012800501560ec405b80570261088e0968143027a06040aa89ba8263167c2e485e7113645a46e88c3d099a34d4645829d19bd02de64380571b1a007e2e5801e815700942cf800501560f7c06983850b92179c44c889b0ffa21dc8b48e03294e54bc56187bd0bbe054c0a68a25157a386c7b68e190a0e557429340ab804a167c00288890f1209ec2e485e711361ff41528b9716e6167c2e485e7113221fc355889d0ff2226c42f8827053a54445c380ab016e03a424f81552e761ee45d29589066a1cc40c081830aaa0c54098822305ed2226012882f8f8241c228fc5df078a59c495f935b0f020e6c28f9465276226023c4c59f0f1217242f3889b0ffa45a41529841177d1e265dd8c8711b636323a8caf9286612bcaaf46278f122e7409b8bd28a57181c012438590f62adc4b98b0684f7167c13d838487631eec012435f915e4afa0c7c1870a0e5a140c7813506bd0e165dd94331a390ac64d183b12e460ac463f42d98b861dfc1ce884a804b009415e88890a5600940e1859f000a0b6431387510b92179c44c889d114a21fc3fc8847070a20bc5778a51164520be1e081c301d206a40d795b502aa576c2c289112b5a0174034812d03020cbc19f8337183a359c4e884112e6e356a1c2d84b0f9e0cdc1c247cf98fe0a6466943858b92070c2f3889d0ff2214c1c2838918fe32c40ac96b08ea30f7c6b48cab066e0e143a888be8c4f070c1e3859f13460ec4313887b1646172418346278c4e0ec44d181c30b3e1d442e485e7113a1fe46e28155099a5ac46e7475183861d441e5884510e2378c2e395a68c4f0ec44d181c30b3e612c41785c910a50ec61c2838318e10b66444852b004a070c2cf800507620e7416c890d0b92179c44d916906162bbc313877f26ee09943e782ab15b124361ef830b81d2378c0828dc50b0a163c0ad8a3712210b660e1859f105e17242f3889b22d20b64577829916050b6608282d90b8646b405f891085b304141638b4f05320a7c6588bfb05b20d14185870912ee0384103482f917e32aa1d8c005004a14ac44481c30b3e20bc2e485e711362294410885f22d2211c1d888e785662bba1d8c8790386239c2cf8c5f19862d3c1c2833b03ea46b4a6f8467099a0d84052812d0762120a473c3a9053207d4638482f83860f7c65585cb117e03a46e2832b02b61334b94882f1b6922fe14c8d00911314ac01281c30b3e001444488bf17be2ecc5c085c9066e0e9c4e148bf83860e1c45f896d113622943fe88472c822caa45fc7511ad237c46554889804a14ac44488ab85662e02444c52b004a070c00288890b3e17242f3889b0ffa28fc2f6812d07ca00940e1859f0b92179c44d87fd0a5654bc8b48a1f196122260e18b6517bd212e38f881d306520f650f8c5c906331e43568b7a8a5714ac01246319136138e8b48a1e81ab0ad46464025804a0354002950d09c6167c59884e50c62226c42f8dd3191920769bb83470d2e4794aff47cf858e0d1418588af25011bf663188ab1a4119d691a89d28a4749e4ba2814e87cb1c7c40e40d5804a138c00283e5123e17242cf80d5038225c44a78ad90bc6226c8b4893f16ae5d5458988511531035600283e5123e17242cf85e71132471c29180d510a2073433a8971117e300a33ac59f0b92179c44e87f91132471c2ff88bf19a503562cf85c90bce22743fc81cd01aa25c449f867481ab01dc2ff80d5067a345233acc130cea312a291c59f000a0f9448f85c90bce226c43b83990dfa148c58946fd8b92167c33a8b570f8e5e4ca788b4b0e125e1a2ffc1591c2d0f9600283e50382139457e87cf072e17fc5ef8b810b9220bc5f287c728422a722ffc4e5038222242e4896d29f617fc44d8ca50ffa5e4c37e47cf800a0f940e087cf17be2e8c5c085c90cea2f9414e839b0f8e50845ca47cf87ca13940e0859f0f9e28fa1f2c59f000a2b141ef8187036e25b42e4889911361ff443b9169129e30ac5ab87c72f262d2c1f28507026a5a141afc52706be5572271c0251aca00145ff891e88e31cd4a42441d8f3a2bca06ac185030604b44864025800a0354012841d2a1a167c27185e31136217c64686ab11565444bca8d94883b167c0028399039a10742e484e30bc6226c42f84711bc63714a1092530b1a16144bf9345236a02941a88767109649e2238c5c90b3e138c2f1889b10be239c1db8c09106110761db83990bc232ac355847101d2378c6e28585268a46d4900957d014a01a4035811d2a2222e414584f910c61a6c8d088df0daa1aeca538667083a36d2418c59f09c6178c44d9169169e0a741518bfa88e332ac14e8d00804b03542cf80050b9a009423884e3175a352ca5c88e9190e217c8b486ab294e5444bca8d8c88e300942e680d50b3e)) (q (ReplayFast.packedGroup 6 0x226c8b4801f0f1118a695f810526b6056c23c8abf0df5152624280d100ae0b8424280d1003e00143a887e32f620a9444d916912b220c42ef8de30a920a9c31447e382561b1444d91690fc620c64188e1d107b1684bc54831857a37b23f1c12b0d8a226c8b48789882e36023a8c6231b4e34bc09580f71b411d26b898abe8d8b0a942f584ef2fb918d652d88448c2b23fc6d0448581a2007c24281c3036e5a945db448581a25cec242459f8b3e2e6c09b8bca8b3f04cc09a8d2c890b007c002859f0c2a2f3c92c84850549185692c8005003e0344170859f054a185431a8d81057230ec34bc74707aa152231ac89b22d2105c44d91691092182e15382b90e8e382462a44178442320a20ac415082e182a30ad259000a007c170859f054a226c3fe943322d2346469884af2f150b86b5280d1803e03441708d8305663272170c0d1003e00146d485c909b232742588daf12d61684a254145986a17aa068c01f000a173406886350d2e0b840e181b71afa35245db895708e2537c68c8507028a35ea170c01f000a185437e8d491c4e2ea417086250b3a1b12170c5cd11f60b8468646fd8b9a0ebc39a84710ae6562a362d5b51ab91a5e00f863501a21a5c0e181b703822edc59391ad2a3e02fc64188af1b8a0a7466b469781a21dfc34b85c30742212c0688635003e1a5c36287490ea21bf436f4751875604ac6fd4749803e1d24c07812b15751d2600f82a5113223943ce8cd715761ce6095804f1b891bf62e68a068dbf0af458546c5803e18d434b80d1000a35f443d83ab02560b646fd46978d2e18d4068877f003e0ef4362839f058e4ddc1a3854d11a65fec52e88fd14891b162e6801f0d8a168c5db8a0717351b161528899113623943fe971109c91a5e31a801f000a35f447c86248c6b12c4068463181b206a22a6d7030e561a5c8f282fa857f1f1ca1540d18b9a007c00280d1038606dc0e082bf1afa5efc5db8d81164e15346a4941b12ae056439a88eb1a321f64ada91871af515362e6812b1af6136470785e31a32226418588e50f3a335a15fc0d1003e00142a686310c6a1b146b184d912ae1cd415f8d312b6a368a362c5a10b9a18b4a0d8c750c97136448e46359b4e357c1d78c9728b2466c1104631836e173492c8bcd17521b14a0d454d803e03440e6854c8c5b1684362462999da383c65c454d836e173492c8bcf09b2178c242c89b22d208845bb40d1803e173400280d10ae616846d384852f7e1534bd8925902560af4bee4485800a007c06885a11b4e5ec492c83992b6a34c44ab94431ac5034600f80050b3e0a9444c889b11ca45a4a0d80d10c5212146b14629803e0a944528847113223943ce86291b0233cc52282b913c21cc461d83d51a6118a600f82a50c52226a068c005003e167c152889911ca506c44d916901a2358c1108c7481a30734002801f0b3e0a9444d80d10c5218b2242c4851a9118b66c082b3193518a68b48221090a320a068c005003e167c152889911ca506c44d916901a22ea46b1884918e9034600f80050b3e0a9444d87fd113223943148bcf28661e7469880d119e518a600f82a5113645a41108629072e13345bb4629a2d2007c11087fd13f5167e2cf8da68c2b35f41598c968b3f0cc464b448587561214bc5454d9ac611c6a0d815908e1152664d829919e514ae58c80ad18e91426132802289cb38945db44e3941e27ea266c3470a9911ce0ac9186887f5a7c44c43b182665afa1c2c4111a8d0cae0ac8735230d04ae082832b01c21b7c1ed862b06da031423c88af02550d6e8dc918681571c2cbc340258e4a1dda00fc005004a02ac00f81c300ae0d6c02b85df070a378c15981c3057a10fa1c2c0570b3e070c152889b22d20a9c159883c86b7177c1e3859f10f6378c1ad85cb0c62569a1adcca9053233fa152c5c90bcd063e0cb954a803f009400f818f0156001415987b903862dec2e495a71132229441388472e7656245b88731066e0e9c0ac835b2c81063e00f80ab004a00143dc83870386167cb9d818f12da226c45287fd108e54bca19893d2c8231844518c76831f070c61681c31062172c501401f8156070c012859f000a424c0c7801f0b92179c44d88a522d2211cb208d250e8e5734361859f0386179c44d91692126229442396411a4a22648e38a1d1f360a9c15c80d917265e7c5b4401f83862dec00f8bdc831f02ac0128005031e070c2cf896d11361ff484988a5108e5904a979169099a0a9c3a88749107a1a3c0fe84e305722fe20c7c1c30b3e2a4c44d87fd22d254bc50f8ca882630f14489849e825f0a9c5c940b7914a211c05b8bb103b22e8205bc8a5108e226c3fe83872866590468940ab815603c40e084e50bc20f7205ac1590e7102ae012859f000a178405581b726b6036405a80b70c96015c3168bbb187a172461b8b86816f02ac05a80b715c21f8c59740b7800a009405580b5016e04bc2e4935b01b2177c1e29671257e167c07084d90bc6226444d91c722d2287436195cd01ae59e43ac874712fe185423e8977116a1bf4088833521bd04be64387e31b1902de0db8b730fc62efa05ac0b5004a172495f815526b603642ef859f099a178c44c87c1117a035c39886c32d3d02d601280050a3e06dc3dd863517b902ae0128005015604c405b80b500ae0e742cf80b70b92179c44d91691132) (q (ReplayFast.packedGroup 6 0xe7c9bb87331bc6099c2c298330f920e7c3bf86bb0e522072313c2d90e9204146448d1f0c4e35fc2df94e3177a04cc3998de31b8a16342c7815b08f61fb461281e703aa1e5438e8a8e8f2b05347f7473385b21cca313cc891a3e0e2c3558467099e1e5466e8739177a189c09985ad28111d2616c874890975a54a5c4831abb625fc1a995eb02d2256c09f881e905f143c54748238042499c6c5480f82b611ea167c2cf09651a5e2df8e0c8c63177437642d98c620acc5be869705b231ec61e8caf0ea306d4bc786ac85b31a5c16c82b319321c6c3a887ed81d207f49f5979f11721f8e13391a48f931ad433ac3470ce9079e94781e709591e7e26a8dca86e74b9c1b944ab895212ac201846b004519d638f82c70cbe3702318c2d907420accac18c988a9b1ad446042d985660b645be85ad036a18c465783ab1c8231b42a68c7b066e1ab44078df5107e04b465088e5129a506c653454d8e3e0e7c237877f058e4ddc1f28347103a0ef4b85854d0cea1e7a318cb7d036a58ec3dc973b0006562463d8ca70e620e9c19b815914d231b44518f6719410b661598057195e0b6463d94df0d2e00846e28ca72afa048436382b912ae132c0b48bf718da32440ff83532e6d0b661598057195e0eac23783bd02560b64a6f951f08ce133c36392790c6250c23dec4df14ed170e1d085c3296a2b22265d6df10de132a293c37909870b2c6f4413988ce1df42d681870272141c27f87d10ff621d4435940f098611dc29347b7855e30923cac29d19111e263ca96aa8ea30ae41598bf68e9330f4399cc89053a3372396c467099e4fd21dfc3bf2ed91b9e26794688d2f0acc34b46df808e003a362c3bf240a4e6439687b68d2f0a9c62d4627991202e45de46158b9e4f3a2fcc5b50f9217e2305c7a10db627fa2f2c7d90aa915de28785b10bb222446eb80eb12a618acb1483da8a9359b4a53451f8bb24afc1e289371cc63eca286c4670d8e394227fc5cf29d5139e1c488f2876324dc1d844cb8b9e119c2658a7e89cb23dc43188df2abd138e1498622859f0eec0fe834d0cbe0b3a25bc39514951216b85982a88fb0e74ad6813b08f20682239d1ed25525eea1acc3590e650ec63df80d71cc616dc1d844178712139a1d8c5df078a1e0473d4295887e17920a9cbcf0d522dda094c335016f0ec4a19409f81a202dc0a996c105c2007c09482e1016e054c1cf809f01a2007c20b85c908e605643dc955311fe56242cd8731054a2264452887f108e0a548c386ad1af511ce20b82e1016e054c1cf809f01a2007c6a48ba9070e25b444d87fd2d0a23fc6ae441785c202dc0a9839f013e034400f80051abe2f346be83a7066e37d430a4153816e027c068800502a60d7e1ce8781078a177c95f967126b6576c4bf895b118e22cc9d880d713aa57320a9c2e1003e04a41af925905c2007c15288a5108e054c20b8bcf0d5a360220bc2a5114a211c44d9169003e1fb420b4153803e027c170835f24b20a9444d91690ffa358c6a48ba92f16027c00f815286bf4964170809f003e00146d38d5f179a35f41c481b7066e0c1eaa7972285c302dc30380d082a736e463a40b781a2034c02b8005016e034c48f85c9013e007c0a9835f05c234346988d190b420e2418342e186be247c2398159066a0b840ec884510e21b12170c35f123e17242f08d812f7e0b84593838f054a16f444c889b113a21fc8b487f90f1e23740c1981b03021c24610806f1ae204b4345853d0a0a153c20784ff08c111ce7058d4886bf070c0e08b2682a7034c3dd80d081a702dc04f80d1003e00141af80d310f6267423e40d386be03442ef801f016e27dc04f80050f7a14340a988bd029a1cc406985c9054a226444d887f0ffa138c14acba908e62f2a069c2950c4e208c0698f6c86bf007c05b89f7013e034400285e1050a4964152889b114a1ff44238bf506be139437388fb09b25c8c36f8de517510d7e92c82a511361ff42e487c106be2e6ca8089fa86bf4964152889d0ff225cc5d48159066a385c5b0835521d102de04f80d1003e001405b80570f72147cac4873106be11f609485c908fa34345cd8d190b460e1c183c8fb060d11f64b98ba9176e05640ec952711250d7e6af88f9179a34bc5208d7c8253070c0db8bb6816f027c0688781003e00141e285df016e4afc6f1935b2ce225fc0b4847d02520d7c0e187bb05c216f44978a1101ae4a44ae6435f813e034400f80050f760d7c2e48b3f11f64a945168aa3079615dc2bc85a114e221046988d632f0a326a1afcd7d192e0a6467740b781a2007c05b81c3036e30f45c58bb70f8217f45bb829716c102de92c80d1013e007c1af82a5113622943fe8847105e139405b87ed14d90d7e002801f013e03446d38d5f179a34bc28c81330ffa21043f68d7d0f824d6c95f8feb042325fc25b409f81a21e0400f84850422070c0e0935b0a920e7416393770c52027c593835f06861d222a4c0d1090a084402b81c10386177c00f80050bc215241428b0b164e2d0c70781b91679152606884850422015c0e1801f000a04acb5282e19afa360468c8e0f1af5084606884850a925b0400282e101a212142a4862910f60e743c093772b6a007cbd882a5113645a43a8874710321a3cae682830ce6084434b978b0d52182a3a8c4850a9256d4bd8800505c20344314887b054a) (ReplayFast.packedGroup 6 0x1eec3a44449882213aa1fccba105435404637425ba4f224b493b423583260afc3a48235076e249c4324235857e064c3a4823506aa219211ac2bf0542221c30186db01a2231447c890d124a206412d808904ae252c11a8459239a472c2ee874d2d2e0594a94877325164ad430f9624846b10a415f844907f20fdc0a68901046a195c49c8e0109b630c232bc5dd2f121cbc3b9874d24e508d6851912b21be449c7ff86570469252e26484530bd6226444d88e50ffa45a44a58a13108659f4480812d23a5252ea1a8ba29257293c817425b84b6273c0a683f708be56048e68165239520662d088870bc2136428088190bd6226c8b4892b04ae017c0479381007a12a434f87912abe0e4c5b7492b84b6417c78991df086a415a492c2a1057e221c30188c511f216840688925139e00eca7687730e62607c1548b12924b4a3c0a6951727b261b2486c2bf0326025c3a4490198d20a6c58648fdad8a623247cc2bf110e1784479c68b14550a8615f81930e9223cc1aa82a091e7064c15f8e370e911eb64b0966525c90a8615087ac918b0afc432c2a110c9221e0db81c115652196565829b17d1180e58886031a890a8614b82a115b9206658486031a551eb6565860318251d261548b06806700cc9af95cc87e7226c60f435f98e61d2c6a742bf857e064c40c860707e621941af809f0f5a1d2444387252a4206dc2d185c926b603644b688991136471c3fe9169032204b4ad788f3044223146bb48f399022316365879e910f1d240db888690cb181c1f98375000a23143a48a33036e61fc3a49521036e1ff48b496850b9621946c348c58bbe1e044e5874511e506660cc89da910f172451982a511361ff48b48865177e361c1f38c8a90cb1d2453082211909077e0ef97de9087532caaf80a5108520660c78607057d205e79c894b2baa5dfa06ec4db01ba5a7a3d6c29d190d19ce438886522c6178a15fc1930ce60afc3d780d113821d2614e8b728e07173467e42bf8ce6064c0c782bf0e061d243018b2f0f3a23a48b4822115c11d263818b31038236543a3c64f19191c0e3a385cd0e0656d4a1a860311de278ca4f47038e8e1734a1a88ef10e21364381474786a20edc48082a91589182637c860886870edc1a196732a05180e0e086028e1f2b0c1108aae8e0717ac2f181c130411be62e093450e1e0682362c8d9170119ce0c986c50b4606dc04f87ad053a19ca362c7af036e205a34dc1b707220f9c7b387fd02aa226c0d685c713b519ce2df94290f8e3232314d43511de21c42f6c5a3036e457a0c9c2a703262222032c40308020192255c29d18e111562ef87810a1e47f4234874513961b643388566840717345304193813e221c4e082a70326070c1018b8f0b9211541f98b9309a2123644d916904422db222ac9c10f164854ac74203838627044f9820300062e4c4e485a12a9d080e4e085dd03860f1c5ca8203171a0f2e2ce8624840717842dc886f0c02299c2878b89009a0c5c94684e92e0612243e6913083270a9c44386f90326080c0de83f308aa226c3fe85ed026a08b667c833118ad080e2ef8725040620643478747068e0efc46981610ce61b1423d86d906061a6c47c88ae84071c0c0de8455114a211c2e581bd0d5a334426c8e6d189d064e0c986291132226c47287fd127a23120c9c725045a0d1c16381930efe0e7cb81872707ca4ddc17d86b30cbe4c84101877283271c941e3822d068e06f42d185e10f9a064c0d384c909e62544c128cea845b06f42d1915f30960e1c0de85a3114a211c1e583370c4a334a0c9c347070e06f42d187250c52226c3fe9169032617b4052812d2b5e0bfc469848d11a616e41de822d107a1a7ca3b874902c206c2116c1bd0b46341c5228731045a1c4c08c448d8b4606f41c3862911361ff40c980a522d216e406c80e5091a12ac34f883c891b18a444d87fd0bda226443f81bd1a0e33a467f85cd091a1044269816f0a9e16048eb46f9854e543c0de88fd0bda04b431488a5108e21bc35686f891fb06f43ccc5a3310118a60de845487e70e7c38f87b90f32035cb0c83f286bf18a41af48fba446563a47cc6fb265d1c0627980e50df611ec38048f3a3fa180452488dba62a4b62418c1c31061234e0ad9352902f17843e686db102d231e39288c18a2604fc97948bf8b42168c5d048b39702506c5b8489399820cc4626488985663132443c2bd054e0acc56d4875857a0a9c580486f8e4a5b4242fc155303520c62e483a70712168419b8852807f4a6401f8ae8904707f41dd834d0e8e55ccbcf94e914a65cfc40d80e301ce049c3448023010a09722dec5bd22d636ecb7989a683cf4a740f3481da58a18348d4480fb08e3d223e4c04708110206043808100450cae19588872dbd1ede91a81ac8f5325fc94c4795800e052230cc5ad1c810cae2e8832a86b71744523873502b20d6a155c5dd0c310a66155829918011d2623d84aa8e670ef408281a9101e046a394d29d26f2045235dc0b90329189e313817d02e63c2a313cf3d02e240621fac4f32fa10b6625882d919121d246c986271a9a0ebc35d8d1f0e6603a41e08de3004237142c285c71b160554c1987350d8e1ea447587d9230e36143db835310620fd48d091a30dba1b546f4866706f20974abe881e8d770b643138d4d0e92364c19a82c110461cca313c77f0c4e)))) (q (q (ReplayFast.packedGroup 6 0x5c2c17d9235004e0c940d441dd85aa007c0fc85df2d8e30f49ad87b1112207741a9876b0c061c341a241dd85aa007c0fc82290bbe1ec461e96c70bc208ac47981f92d8e0b5400f85df0f6208a411582d5003e08a49ad80eb0bbe22443d892bf07821d240ee874113de003c4ad82ff05fa090c1b7828d0f560b4440d41dd85aa007c2ef87b1257e1d2461e935b04be09740ee828912a6573401986810f124e6a115c2d5003e30f495f85df11224d6c1e08603068a205c2b196670da208ac3bc808c84571b4c54a937f0d0e410c4bf42298e461c543ac861083f30b5400f83c10bc207e41a993890f9a0e7c2df98330d6a08a40748dc51382149c52e422983f2178416a801f27121f342df98330d6a1acc38f839f06a608a43af86850daa12ccaf582cb0c661f54242881e8453178416a801f27121f342df98330e3e0e7c3bf8353078208ac3a0895307c606a407580ed128a023c1408429202a411c8369067045240ea1f1d6572afa0b2440f422b8d6a0e7c3bf8353078213a412e81a90a4e01a43ea8a5c83f30b5400f85e103f237146f189c1004225fc2c2923508360d443b3876b0f9a0e7cc1994ad06020b241f196572d6608acafd94751255106e8b087cd0e3e60cca5682fe83f30b5400f83c10bc207e41a887670ed61f342df9833083606a40d680ed0b1e1f5433d96c32d420254bbf803d094e1134432467b8f1255ec83386e920d5106e2df98330d6a1acc1cf82d5003e2064076867b2d420254bcb977f007a410c259841b10cb24ac8338231205d19ee16a801f103203b41e0878915362324abd828d06f219ec4bf9201295a0c0233dd0430cf612ca3c4c5e10f11206616a801f078217840d785dd2f2e12ac3c4d5fb145507e616a801f078217848b087cd073e16fcc1987890d661ad41bc82cb096607e43368667051907e62f082d5003e45843e6871f078216fcc19839f0f121ad429380ed05921c5c3bc83790d660b2c25991eb03f11de6bbf964a83f3178416a801f22c21f3438f96cf0ef2140426c81f91dd6411450d8b248ef3178416a801f22c21f342df95fb30651d5e1a382c70f9a0e7c2df98330fda1e223a4c3532c6656c401c92348e830774b2544c3895657ea0f4c1e90f1257fc26145c59642088456f44ebad9614241bc970a85cf0b9c3a0434589b218a427585c529fa284c5fc416182c20d12284c5092d951cde810854b22191cbe02f808c8d5f59ac2a046578722168c0c84345868a5bc20b0c1fd27d605841a2815b04ca195c01144aba39a12ac14746a5aafa1de2098c379058e04c234bc6970d371b94374913e8d2f451c37791408caf0774b8487788c8f047424e81148c532da41988b588c3f0de448940658a1e16e439b846900c9184640d95cc8c070a24b1695e48bdb11ac37145c598820cc45f944eb95ae2b445098aac89d303b407583c104be097414081dd1289133607483c1239a22e4255c28b23464684338837c83f74abc0fd403380d600ca24dc265265d10fe28796fe882b0f0432396170e2e5bcc37143f98c2218343ab43e5afc60bfa1b4c49b1e110d0e2778b2085871a2c12f42bf853a2dea13ed4b3123d08d62dc8a6530fd080e2d085c48327168411084e92895034e4d98c4e814f2c0c62f89b31a0d01661598b6c803f029c0c9805901a6007c0c980a700b2034c65a94b3170606dc44980a7032601640698cb529662e0c1db839b0f8e5e4c1e98cbb189a0cbc34d40d381a61ebc10140d38f5e034a0f8c5cb2941034e4e08b87036e034c66f8c51036e0cc2069c9c1170e168c2df955318a233841c886c709b2457c6f5889b198a1ff413e83e480b3029c0698059003f007c65c4059814e034c57884ef0382016466185cd03e233047368c4c83e3029c06980591986173457884ef031e24fc5c194fb1899016605380d315e207040c785df00b233043dd8b830e963132069c18f014e0afc068823515b61a5c58085a1160608841c988d711c223943ee887103e22d345588191054a034c096886f07bd07c61cb860903e2247ca0d8af2846b267c34b8397038208d41f4889b0ffa542462e84cd1132226c47287fd2a12317ca5c8c4e846b08d45c942bf8c0e063a14dcb0106622b6a11ac64f16d9080e00f8cd683e30d0c3ea40d395f6080c58140a7813e0b0c11a85df00b2029ca5992bf02aa4d6c06c82bf0f825cd445e82930bfa488446887310d860a6c0f884d9036e10fc0694235857e064c11a42c589e615fa161c0a705860afc16294b301a10b16255829d0c522dba161c2bf0326348c3ce88e922d20b0c690822118c50b0e15f819301a2348c3ce88ef10e2029ca7185ed172d07c65ce8c0d1a1e06dc0f8429b853a2dba142c2b518c508d614e8c6281bb02bc0568c6681a70a944b685a1174102ce1fc8ba0814f08d42ef82bf032613ac44380dd15ba60845838ab31216034c131839105265cd445e818700b20f7c5828731162217244b683ad02b21dec44c889b06d221fc3fe9169058a0b0c2aa98432abe029c05986a50d5e105206ec2bf032608d427588870bbe178406982850a8a172414d97350f8222f406b87310d8603721fcc9b316dd0a6e6319501172d0a16142844700063472142c2850526318c5cb874b1a41037644385e101a6016414285c907f21684152889905365404630815901b90a6e14d8b6e89d7) (q (ReplayFast.packedGroup 6 0x60845198c3d00424fbc5ec8bd308e22eaa018c07f098600c404f80c7af8e56d416a801f0f6204fc20a85c70bbe03b4a81887b038607045988b152d722ca2018c09f00fe0b5400f85e1098603a40518dc5028e22bc04380c702c204141638de30b22008461e83c1138203c410481c3068e1d5c8e8971500621c9408c4087818e13cc043811680630b5400f82770d46069c7e78fab21d2447438a872305ce0264029837d0d1a42bc06f81e3228a1fbc018900a828f01fc16a801f098630f42e589c1038613640a385e31132226c472916905d206dc121414780fe0b5400f85e1098600846e2897f1bc61614c1980e905fa52b438f9429073e163461e89c105fe051c16496d924690b264bf841b06021dac16496572d6611820a3c2d5003e17840108dc501d2378c2c2983305fa50a40a389c1187a070c2c693e50d460bd44639657022e128c9a742f592fe102c17a42ff80fe0b5400f85e1098600846e28de30b0a60cc07482fd2852270461e81c30b1a13cc24a93e50d464d3c17ac97f246a0bd217ec35307c6191a17ac41b0ed62814c0942eb84423632174ca7319190b2e415941a84f7226444d88e522d2506c2e24267875e1b1c0e84265838206dc562408181460202121c221177d08c61d7850c81cf45a4114884901cd08a61108bb0841726e464e4201875e09aa0ffc9b317ad07e615e8ab483d3018cb7341e385ea0ba20efc27b167907762ce8baa82ff02bc29540e796420d0ca7d8c7c81c705fc0c240c1875e167413540a384ca038c23580c1014502062798081023a047c073847a836313cc916419186622dc20a3c60d0c1e15320a2c2b9055e2b8209fc5c10d822442098c6a711ed01fe03f809e823316e41148403028e15042c68de280ff099c16a801f187a01fc1a9834705aa007c0ee8267060603a41e084ab027e0464274866d04921a340d8858d12e9046616a801f03ba099c03f834707820c0c07484ab027e0d4c08c8a051b89046616a801f03ba099c03f834707820c0c07484ab027e178442881190f9a1c940a28353032213240ef849b09a604c20efc5b905d652b49e285330a81064616a801f03ba099c03f834707820c0c07484ab027e178442881190f9a0d4c0c881df22223d3489b8435047a04c20efc49712f608c4098419185aa007c13380e9022905162dc8403028e25fcb7c8540827f0fdc279845908b6040c274411980fe0d4c1a382d5003e0774133830301d21c941e0877f073e228cb8188ff0e4e1acc46387610ed612ac29388970a121c641bf94ad09665f14105812d1b8a0cbc0aa96572bf60464251849d309204c426c8682826318446174119823213240a2407f85aa007c0ee82670606270442880e90e4a0f042f081e303d208a403f849f0262576c09f819101ae562490c898f103506461e0872501d2078c0c888c700450646a2d95eb03be206c3d59730827f0b5400f96d306de57fc19296e109d60bf4b5593c52cae01a40968f39114218a42e5952103221ff444d85e9099261ccb4d407f87821c9407481e3045207a418188510f9a07e403f83790592187c14581b103fe163c011847b014501fe1e0872501d2078c114830300fe04fcad782ff05fa0dbc1458291241a0b2a03fc0e900fe516c100407f8782213417e82fb0c5e0994011807f0cf508a607482c711a65234100c485004507e60fc80fb06f20dbc11441e987821c9407481e30efe0e7c451970311fe1c9c463852703d20dfc132802300fe57ac10091e283c716e4201814703c6090c31985410a2237a2181c43f02c5099e04f81dd2b6a099a165d3670edd08a6afa822907f257b2133c30303ba1c9416a801f0782178426182cb068e0d4c46088970cca1c5c2f695db035e158c066858d0b1e099c4ba86b92ed50b2e18181dd0e4a0b5400f83c10bc219d416582c711a65234332871713de008c3e682650c020a2c1918770859717840ee86750b720c0c39282d5003e0b2c1b783e50c021f3446089ee87cb158c38b8513027e0f92165c2d5003e07742f086750bda0c0c16586010f9a231c4f7460194b21a2c01242cb8e4a0f04b7086650e2e27bc30f82cb0f9a57d411495ec8bdb1c941e085dd0c02230402687170bda47f233ac725112d18ce20181472d9e5bf2261c2d510a2007a181c09f03ba16ecb81839f0e4a0b5400f87270d6619d43188633118e130c1e0839f0efe0dfc13288ff0e4a0d4c181881f0cca008cabe867babd6080436a44c391461784b8a84c30ed65f52319c39f0e4e16ecb8183c10592149c076871702d2100c0a386ae89870e7c31888ff2e06228c39283c12e2a231c3b5905d112e140438b866526f6130a318c5bb0c610806100868504b907760ee809e85e710cc88942e78e2a0bcc1734611982e1bf46194603847208f482442318042378c6e2823120f209242744231847a08c478d9037140a4f849e284f3150d07760ee90708ac70f04b6981a889d303a41e088b90516199c5a8449b952259d20b1c0e9078248bc0b1815d0dc6121623d849a85970fe4afa8379059658dc1484345851e0a2c333837c864b0de41b7822884870de41b7970a8457222c3ba4229b00657d20fcd3670ee1077616a801f0bc207741638347291a1f540fc82290f9a177c9ad868f05120efa114c347058e0e7cb8a8a5d2ef907e61a382c707820e5c426888d1016) (ReplayFast.packedGroup 6 0x272c40e870111b612b2170c2b31951088e04f8833025a4afc09081550bbe0f14b388de300ae15140b48181077e1fe440e889d310a62420e2c59d183e141c555413d801a070c00682bd038a177c006801b0f02027c19d82e1027a21ec28791fd08d6019209ec00d038a0cec170809f0b42177c1c182d500361784152889b113a45a43fc878f0f221c2434f818f044604f4ad784d9251e140416ec2dd21450b86159817e838b003415e8057064a00320bfc0f715cd003616a817f013e03242e081c50bb61d1400680571bc64afc9ad89cb1066057440e92030e0212b448192d8801b1d142ed87810a1e47f42b3846908d62924006862b0ce25f4c31c41c582fe027c2e080c905aa006c2ef83c500ae15bc6f192bf26b659c44198033024249e40b49203007201141df8373103a146c38095250db2134cb339813190105fe0bf801b00ae07140e081cb8b422f4457041c583822cba0bfc7810bbe05fc3a289cb000a07148fe8e3f08d64b6425c8ad2838b015c00d839f24ca11c40e5801b00ae0a5a0bfc1c5003621ec2e485e1013e0afc17084ef06220e3c4d98327239e227c34f885b027a0fb41fb8449190104f61f1817f01960c4c09e89ee86272824ad785930a025fba188c05700360a5c170c01b00ae0e7a15fc01b031d071600d887b00ae006c0e28471093e0a5e15a8c8a838b2cbc24f8b2880e71ff41f940658bb61e048fe806530e6474c09687090949006e0398c3d003504a644d88d916dd02ce018833118d501ce0398447013d01ce2ef803100e6006c2f087c105261eec91580d70c46221c45f84d91036172414b80b30bd207143a58a1311360b845268c690ffa1a7c1f18128852f00c403980b4838b00c45d094fd18dd02d626c8add0b9639b4588407380e6155c17081b703820714387982103e101ce2ab80b50bbe006c13b82e1038a1f0414995b7117a035c31187310d8625cc26d85eb113645a4039822916e101ce2f5889910fe172419a81592dee01ca0e2d35b0b82071495f41298802532c052817e816b155c14987bb0c4625cc55783311585006e2ab801f05c202d4a59812900360a4c15f8b8e80370a5c28c87fd113606dc00d429782520b8405a94b3028e0a4c5ee41478b4606dc715412985c202d4a5983b90f0215144b981291c1e177c3e095b701ae17f4ae88699125e16e40a38b63052e2de2094c9730b920b8405a94b31726177c9ad80d909b21b2c339882d0f8256dc45e85fd17621cc41888b68816b138c00f812903820c4c2d083b905c2177c11d8973054a2264413864f16da0ee42ef823b0f8256dc45e8731016a2dc2189c4e307720b842ef823b0252070400f89731726078c3e095b7117a17ac5d8873111320b0419a83ad02b21f82094c01f0bbe1f0414987bb2b6e22f431181290e6225cc55a83ad02b20c4c4148333a2d21c3a17bd4b3013d0a56be08c8280e705642e4807282ff61ccbb5412995e604a455840db82fe13a2039c811052a226444e80db104e21fc3fc83150aa215542ff81830a1601cc17b431186660c420ced29d27da0672347c3b727ad0b5e81782d71fc11a1e1da85fd2842025c1b7834b0f6504a60db85a302511a0e3bf8bc1013e56dc2ef80d7078a57442df87f68d0319d457b467b88424f9403381a88ceb04cc09b8bb88bcb1794436412982b204a214ac5c9052907565b98b9703aa2d72336d337084218ce033811489ff119c27f885d1a65069e319801f12e619b40d38b928cdb007c4b99793023119865ca89571709191e21f8b808c67007c4b9805888b7116c2b8461f9bc6163c2c28dc501460414a21815b115e0dbc23d840301f646ac256461181d21cca304c33b09091806a71809e877f177c1df45ed803e33ecba98d0687b31b6c1ec8ce08b8b273467083ad1aa1150e2dd853d0a8614e2063c0c700fd0b2e39a82ca82ff03c40bf45a78b4a1ef22b9c9091fc115c62e7879e86170c2c39c43658b4e519a1aec35d06c9158e1cc86088a9b06d435640ab8b4e02aa2a0c3990df114ce00f8cbe8927124c542452b8b3a24a2293c9bf029d144e2e986608a2316e43764509b00a428a281d793179113ae2e48192837706ec4b144e99b9a2ea2269c4d304e63e0a269c8f5214d02ce0598ab28987064c5e144ab98fa521c63b44858b9a1212251c6a91b5d127e3508c1e89370cc45ab44858756214a0d1c36d0345072ea4381cb11c111c66c383311909116e43483f888b32ec4a438baa887f2e8c0ea8b6a88370acc15c8be887f3172ca4e42dd9ffe0b7489643e387c6201cae643e597322c24a848c6487c7201c281439f95c20cc4597437995522c0a1a3c27120010d0e15a8b6e837b06f40ec432585662bb2191c2ad18950c0e26d8ac486030af455742ff9782506c5d242fd85662de217ac29d195104fe09f8ce085cf2eec1598b7a8593543c43d424389b21b1c400420989de24720f1c4db1585075e1218b72834f0a745bf41619b2a075c6c741478b962e4c5c684d9135d04fe14e8c8c82332dcc14e8b86822f50d43c54059854e0162018c09f05aa007c428807f022e56d401885a30b4204640e18bbe82330b5400f807f018e008461e81172b6a00c42d185730ae21784451875703862e945e084711775045e03f80310b3a168408b89c1018e264c0e08b48822f0b5400f859d0b4615cc2b881c10386))) (q (ReplayFast.packedGroup 6 0x14e41a68167119e15b211dc2eb190d088e2f0800301821e1c3e680a7003a15144ab83c102560e1433d905a834703041c780a703e61aa457040d5818203dc3548c8481830354060800309c2226447282b505d1058615a8c7281ab035406080a70006034400e816109de17ac44c88e523321cc409782bb184d04be1dd85c103fa04bcb9f80cb0286068a0b0c00301a200741d08acf0e4e136c2f5889d0ff24894359865f025e08ec296812d0941035606080f100fe000c068801d01aa247c14b8109ad2e03b40b285c10bc21d34a9488cb0ea653d428a85650212480cb1284a70d6a1acc4b7850081ab030414b80d529e21c240c182b51909035600e800301a2138444e87f900fe170c0b0812d0a5a088c4c186b50d66197c06a823b856a2fb2111c01d077601fc38487590ece1d940c185231846259c6ed41618006034426d807f0b86042406580c3115e05844c1849d05b9058600e87090eb2060c5ad8c85055a308a060c00301a200740b080c1057e000c11180d0818308ec0b080a70006034400e80c1057f538c15f40c1962a0304594423b82c2007411d830b057f00846c6423b95c20f7c015823a85370cf4a684161814e000c068895702c2353ca718b1482c3000c068801d02c204ac5978ae107422b3c39392250d66197c12dc12f04770abc566416180fe000c068801d04122ca40c1870902c10826001801d0bc20c2c4534161965e170c4c18ae10d6a1acc157865f159a03560fe812f069a0b3c4b38dc8814f029c06a82f70412058412d85a10b9226cc00e8003054a22743fc8c7f0bfe25945fd416181aa0bdc0b080a68413035417b80a70476082412dc5630c25082607b800301a200742e4813d0b42000c1048ca484770bdc0b0c787057d0356053800301aa136400e800302c200846c74161800617247368c8c81ab1d1c59840a7814e035426d8003003a05844b283231961058600180d10f8e26f206ac0a700060352053c4d90006034411d816100062cc45918335014e000c06885c102b217ac44e87f912d105860b0800301a208ee17b80c9235a36520b0c003166250fc5ab413d87321c82097c34d1336243ca744117800636240b08d22814f158c1ef401d803a173400f80a701a7168c1f040a781a6029c1628b9306622db200ec0d3014e007400180d1058a007c16a813d1a022e540978d070d1e04cc2dc850f2c2a1c2454740d389620072053c117003a0bdc2b1891f003e029c4ab800301a20edc11d85c7058a096c14d80d3039a007214dc2b518b9096e08b801d05ee0b1414d40a7803a0bdc00180d1076e08ec2e382c5014e045e00e82f70006034400f82d52f26096a00ec01f06220c4c4f088410ffa146400e8003107e239408b4313803a0b1400f8119170d0c4600e82c5003e000c09e8ce11a022e542d185191c82172c3fe984b113605944ed874d2ea233ea17ec3830c11007600186db01a2178417e818f29c6007217ec00301a20b1400f8ce12b1e0af44528b03108e538c0ec87cf02560b1400f80031a0e03dc67d42e1913622943fe88470a3227845dc80f7177d088e5978223123d0b160018dfe857f000c24d8aee801b0e6c00180d10b7e07d400d87fd10ee14645ec800d0a51096e1db85c1073246dc9a2889504b5088e1d0863083eb04dc0998bd8838b0af45e04183826e0712039c00316962b140399724827b007c0018973172904be00185ed1729006e00185a30b3a2f62006c7090f8e1e6a001c00d0062000c00d8c3d003d006e0e1800300360704583400d80fe0032032c33116dd00360068c3d00ca000c05a82bd0006006c03280b79a420cc46314065801a1c6c04f400d803e000e04f800d003602dc03281c3036e4d6c61e84d901b22e1c2e586cb000629ac51c8bbf135e2ee422a8bbb08b619cc35188e10589000e05b80650036003461e81b703861e843dc80030d05019603281198f321462032c13d013e02dc09780a302320034159818303ea2dec19d809f0a1e01920fac12f023204f415980b7013e1c6c006883105722dc44118628830704bc04f871b023200340c1413d816e04bc04f871b0232003447d81d905722ec44118b68825f046400680588233027c006801b02321c6c18841198036003408c40b7801a006cbe382bf06764afc0aa812f0b4602da097c00d00364d6c95f83c5057e5f1c04f82d50f0204bc38d813d10f6272ca87815d07464ec4382837f0dfe060c2dc8a8e8307060c07b82fc83070acc5bf413d801a006c097809f0e364afc0aa82bf06765f1c2e4813d07c6088c268889b113a45a43fc818103061c3c0968079056656bc5ba413d86760b54270889d0ff2060415e8a24825f003400d85df078a59c49ad92bf057e5f1c04f93592c1a5dcc19087b9013e1784097976b09b21a7cac6889b114a45a4423883d03ea0ea45c9412f825e03dc09e42bf801a006cbe3809f057e1c6c51c82e1001a006c04f82bf0e365f1c188cbbf06622dca170c5190ffa226c408839e845b0aa45c34223857a2b0a09ec2bd1579015e1548cd6801b00340e1813d013e032400682d500ae1e1c2d080f70bbe15bc6f192bf045a20cc93c83a9008e07d435888450d3e172c43889ed0951015e09e809f0ade003419d813d013e0b5402b92bf106649e4023822305c220cc95f81210bbe0f14b38935b1bc6015c2e080c90e8a) (q (ReplayFast.packedGroup 6 0x4a3c02381490032033407383af2b161cc4ba840e789a62dc2060c00d005601cc00280b70b4217342f3889b1132239405380032836039c45940b78182029c5618bb10dfa188c5bf838b016e029c19a82c1075e000c06885cd1132226c44e88e510421fe43d281670e62140c42f975081831734053801d000629ac06085a10bce226444d88a511ca45a4423878f0e1203dc17f8623013e143c4a9840330d903de19d88ac8183029c0608bbe800b003401580f70b4604bc4b98623046a0012039c00d005601cc4b9810a825f000c5ab84db1bc901ce015800d00e6042e4c3862280e701cc085838f001a00ac07b85a10b9a179c44d9169025e000c06885b90f1e1c2444c887f11ca051c15d80a70c9e2d620a3c5cd003a029c8b38a170e6205542a88505151d04be053870e821700ac03980f7014e2b0c00e810b22ce078c39889dd0bd5042e5bf82ad16d103de0538003158a2f943278b80818327844228871016f078c2f540738056000c4f3402b801a5e4c01585cd01a600ac0068073016e255c43d80050e3a5b6c54d40b7814e07e45d24073801a5e4c01585cd01a600ac039800d016e0b2431085750b9a029c27785eb1132227447291c70ff21b1c8cc871d097a1cc4208854b176a237472d8b5c816f00ac03980a705fa0ad45b94073814e608417e8ab68057051c00697930006029c0e28ac4801b01cc2e680d3014e0034bec80730b9a179c44d91690056116406080a72fb217342f380b7075e562c160889d0ff2226c41087d715862dfc09b8335071614b40718e5305be2da40378bc903a60d5416140b7814e0b82015c0a7001a5f6403985cd0bce226c3fe851900e61734053800d0182003405b8623014e5f6403985cd0bce22743fc801d0fae2b0c09b852d00562da205bc0a7001a5f6403982fd0b9a02dc060cabd03fe2de205bc0a72fb217342f3889d0ff2226443f88e5003a1f5c2838ac3177e04dc29680c1142e52448b34073801a0464053800317b203dc5f2400d814e003408580a7029a02dc039410b85fa1884c104073814e19d47f0400d814e000c00d800d070601cc4d1810b0a321ff442081bd025d042e0538003060e2eca039c00d078e0b240538073057a003600687fd11361382006c00d030200741da80a7000614645ec8bb31702042c09b833505820e2c2f5889b10420b7c493843e8303029c0018bc1166253f4646400d814e006cc40800c8217000c181400d814e000c5188519158a0fac053801d0776000c5628bd9001a13bc2bd852b124e2daa060c0a716c6127c5b440b7873652bc00e40a7821602dc00180d10182032417b801d0146029c03f85e1030204ac3e6958307b6060ca2d8337067e3012085c0c105ee01fc0538181254e061405b801d04120eac52293dd090a1cc4361832f066e106c529810a84130604053807f000631c41988d44830b16742d08d38816f030417b80a700fe02dc0c0c601018105fe1d0851082170acc63040c18216029c03f8add05660302085c2bd0183042c0bf81810006034400e818509b617ac44e87f901810606053807f0006034400e8b070ac604f448f86fd160905fe053807f0006348c6388331127e3512085c17f057a042a0bfc10b014e01fc0018b1307962c32085c07f014e00741e0817f0302173400180d10b820fa444c88e5030a0e642b1934509b646dc44a891f014a49e437e81a901b2042c03b82b518c2285c5f4418582fe01fc05382848303000c15a8c7082ff029c03f8b07127e02d206ad7931a89029e00e800301a2029c1e3833b01aa05fc2f081810f9a060e06480a30256560c419904d07b6516ca98418180060344a71817f814e042405380030fd50356053810901aa007401080a7000605fc1598ca482ff05fc00180d5014e0e0c19d83c70b3a03dc6da85c90412214c1d38d6e82ff180406ac0d5014e0426bc789e081ab029c00180d5057a2d2c07b8b5681ab0354053801d0706000c068807f02121364c289641025d035605383830676000c48f85c901aa167407b813713b6060c429889b113a2294384836110421fe442383a705be06040c28155045e05fc11182bd16ad088e00180d1003a260c09786b30d6a197c5ad417f857a2b62097c07f00060ac459140d580060af45a540c1873217049a28e37112a4984096832f2d1e1992053c0c1000603440978223003a000c06880c102fe029c2e685a10bce22743fc80d50b82255c9a289b3025a14b44b28bea82ff05fc06a80c10006034427782232f2604bc2f5889d0ff20304053800301a2170400e8957268a2594096852d1835088e0bf80c10006034409e801c82ff035406082f7014e158c48f8957073213bc2f5889b056a45a4a21893f095504be2b1827c81ab030417b80a70b9a000c068801d025e03543c385a10bce158c09e827b123d059eb7582e32db504be06082f7014e03541c781f30d5205fa06ac0c107320bdc0538563123e255c49f94431641030605385cd018203542d085e702ce2264472812f000626cc174412f8b9a16844d9800301a200741218731025e0aec5f641a39a8e13ac6394167814e173406080d501ee26cc64240d5814e03041c785a10f0e173400180d1003a179c0f98899113623948b4878f0e1203540d180c909f6136411181671cda0ba20b3c5e100061f342e0823b0a1e5ce42de874d0eda) (ReplayFast.packedGroup 6 0x16843c38e0f00fa255c03f8b7103e208a203fc0030b96027c3c386110c3e13cc2618b7880fb16840018bd1170101ce002800304ca16843c384d9000a07042e685e30666226a032c0650b4201cc24683f880e7168438140658006302a015c01f003616843c383f9113645a40eb401f8036007c01582f7000a25940e0803100ca2b741578aca80cb001400180d105ee1e1c2b186230382172c4b28e0f00ca255c03985a10c9501ce573813d15bd01960018aef055e2b62015c003003e006c3c3802b004203a40328d8f190e0bac46b88e52972081c6a540658062006c2d0806517a2318a032c01b0006034401580c9003e00846f1858f106604b40328dc5024203a4707895700e604ac0d881a280e700c400d8c85029e13ac0438d7280cb00c43c38003022e323427581b11af100ae00281c10396006a00fc01b00560e6417b8787000a000c2b1801f0c46172406881c1236e170444a80c3268a1b6c3d6806512ae18b420e88af0d8e0d2c313406580060de2015c02b0006063c04f85cb00361e1c2f087cd00ca0f6462884f303263352032c0030db617843c387cd0d9e4542015c003027d006e00281c100350076033806b25c9006e00d801d00562b0c5df809f00622e8403280a31b8a03a40108b7f17ba255c5d8810502b622bc23d8115010a0abc5b440658d8e13642e68b930f3a23bc0328bdd00fe0942032c5cd034e5f6403e402b8036007401594b1003650fc03280030db617340398b8509b22e3c36394b904a223bc03fc0d90ce501ce36487c722a1019600f85cd0006255c33084d9034e077403e402b803600742e68ab700622e5c0158ba512ae2eec0108b87126a1e744748b73042a15e4a4e402b800a00c404f85bf0036000ca87810517761364363802b014637140748de3115e163c04386a3084210443f68b5d03aa079c33f90a128064272015c01b0b9a2e1c0d38a3300f900762e68003003a00ac17b839901a246dc44a85c1018600c49a28985076e2c4448f84d912ae1b1c59088af25ca036433988ef286a1e8c5808731027a0d2c291402b803a173400185e10f9a2cbc04f958313820e046908c8b09b21b1c0158d4f12ae0b046c6802119be1b6c772883a8057027c419812d19162704690958306de0e042e6812b24ca178c03e88991136337c472882101d24fac0e88c2706c20a6a00ec93f2a3e180400e83df12a6063a00ec601000603440638b0715c246b4061951f0b9a255c58a88af077a06a406c84d90d8e19cc477879d23322bd4398825a803700140e08003003a006c00e80030c022f0401880030c020edc1cd809f0b7e2e8cbc987c7124e05340fa94b70c8e3fd200ec00316ae2b1449f8b308037365417b8be4800b01fc00e801b004201cc00280b3005601942e68073072a001400d801d014e06643c3809f00061bf40f986a918d2187c63040a780560194039839503e61aa4053406580e600ac00d8005003a000c010806512f234fa039c01b016a007401080730056027c0028003016e34f437e896d1a26226444d88e50ffa187c06940b7803a52c405ac0730056168c00280b50c4a348205ac0730056168c00d8005003a02d46fe84d90d8e18946f58d08816b00ac03985cd003a006c04f80a7072206642d180050006179c44c889b113e23943fe885b0cae04b41598d1b1a3a099c26c8d090e3a56bc3f68d17180e104422040a78056168c002862518c501ce01585a3000a000c6a28c710722457c44d87fd2d0a34ec15997931a450196002800322d20884638402b814e00140158065174100ae00280a7003a00aca588b968057001405382b316dd006e03980b7005602d431b85cd0b42006c00280a709de1d2c2f48a4d18ce226c44f869f0ffa45a442d967d299645cc09680a50e125bf41f683f707ca01e43778442816b00ac3c38005016901ce0158005014e000c5898073174500ae00280c101aa173401582a1162100ae00d97930055035600280030056035400d402b8182001401585cd01ce540415e8c6281cf168c0028625160d00ae2d18003162613bc01540c1803600140538ba12f26029c0028b97057a2aca00dc0b70b46006c2e685e711361ff444c88e5000a039ca8080c118d1039e56e83e71619034e69c80c18d225a1205bc005014e0d0c55940738e9631c200dc003000a2c4c27780a700362e8c015c1bb18e1003615e8d78800b00ac2e680d300560034002801d00e602dc1d786fd0042029c101826a816f029c0c88bb080e70074a5885cd0efa027c053801d00e615e405b83af05821bf419a80c1078203a40b1922f02aa039c1c189e12c4e0c3c41f86c303de5bb441a40e79466143c201871d30d9030605382e6816f029c0848ba480e7173405385e7114a211c4f08201174900ae08c802b000a029c00e800317ca16846f185c700e6179a015c00d0232029c00e800317660f0401589b7178100ae31a81d8801b00342e680d3003a0eec00280a7000600ac1a580e90fda06a4394803f05ad00ae002801d001a000c3f68109014e2dcc1578b5c801b046400280a7003a000c0068be50056168400180a7054a01ce362889a805737f45ef400d8006029c006943f1781003605380031155001600285cd01a600142e6800d005601cc05380b70b420e3c0f985e70d3e226c8b4878f0e120304311809f0a1e16e48b5986d151e))))) (q (q (q (ReplayFast.packedGroup 6 0x37e443587fd22d224f4ae38b89128233a21b4c4f509ee132495f815526b603643c085450a3a50342ec8ce306d203e4a838881110a11943fe87db127a15c45c586c30b6e246436695cc8657173c2838545018250342ec837f09ee13d467a8ce30d8e5c441b4832b11d633243ec83bd2c8e153a1bfd40d06fe262c67a437f81825034b8888e90ffa24f44c5928317150306a0685d901820ef4a8781ad250e336c0aa80d9126e338436d877d0d8e0dfc4c58cd686ff141c2e785a5099e119c6fc950710d610441bf87d086b716cc27a88d481835034662835b070603041c1812f281a0e144e28cd70d4e147406b95d10c1e1a4c2fd84f719aa10146f343858f7e0e0c1ad940d198a030667085c501825aec66d40c1a81a262c66b8ce1025e0dd40608b868707395c1add40d198a32d41ad8ce106124cac097435ba81a32d409b8cc5066a0d6c1b2812e86b7331465a835b1c92336a1bfccd509ee3aca1bcd40d0bb21efc711940b19c90da6a06841119dd0d662088cf6864f24f46fa87fb066e2394b888cd286035c44474916906010c1eb8888e922d2571c4788847054e543ca06854d19910c06ae3940d054e0acc62a42f98bae0f141d896710fa907fe74a83b0815707fc2ec82f916e620dc5bf80ab28321f2c5bc85f71c1e0c242c38b7b2a522dc217cc1ff05f20c02055c30716e607fc5b78e5716fe02ac47491692b8e2ddc5b981ff13160c02055c0ab2e222e02183cb6f285e07fa055c1ff060e1f0c1e280ab065e0f4c1cb8b6f126e0cd45b840ab83fe0c1ca2b8b7f1cc6181c35f893716f62dbc5bc8b71071e1c2c16080ab026e1f7a183cb7306022dcc0ff82f9a81a0162134d5c910d508a600781d684471f1c032420b8c1a5b5a102c6a90d4e31520ecc369202d073610586ab094506e61ac850c834337b4a6483070d56099a0cdc37b004e0be2093c3350582511a007c00f076e17740d6815d2ce209441cc819b0df611e409381cd0341066e0cd89d7001e150412883072a1e0cc406c87bb046206c20cdc0f1076e003c2ee81b92ce209441cc81d92cde049c4c2809b24f6066a0ecc399001e150407882512bc207362c397831c6e003c2a083b70bba06b40dc88572a1e275c1cc83430d7a0d541a8876b2f4626944e382230412080418481d8824f00e401b92d6801f38dc1a88e37039a003c48f89d70f760d54093820505760772102c205054208461578222840b255c15a8264824f0cc414d8957036101ce14e8326801f0734039800f25c901cea5989d705b2003cb4e935b0b0a4d14090957d02d201a471b978306aa1dac1a8872906861af44e38201045201cc10a400fa966049c05f80c513ae03a4072810f040a4acc37d8e372f06003c134860f081a1eec3b5950b013e0d84167819905d60cac1704127876e0e640cd81a10b0a5a7410881ac801f0edc1cc83792d3a06b4093800f06fe162c9a24379876e0e642c2859123e24d12101c203056608521b9ca75101a1bac379915486cf091c397400380065d5a1b0c0032e910a66001829885b3000c16c4343800636aa199c0032d790cc60018b1e864f000c57f43238006316a189c0031a050c460018be08617000c596430780062d02181c003199d0bfe0018bae85fb000c68842f780063582175c0031aad0ba60018d4c85cf000c6b542e3800635b2170c0031b310b7e0018b4685bb000c6d842d78006329a167c0031b350b260018bda858b000c6c542bf800636ca158c0031b210ab60018d7e854b000c6ba42a1800631b214dc003161d0a160018d3684fb000c68f427b80063502135c0031a85099e0018aea84cb000c63d425b800632b2121c003193108ee0018c88846b000c65042298006310a111c003181d08860018c00842b000c5fb420980063062101c003184908060018c4683ff000c5be41f980062ef20fac00317c507ce0018bc683e3000c5cf41e780062f520f1c003158107760018c4883b3000c61f41d780062d9a0eac0031871074e0018ad483a3000c5a941cb800633c20e2c0031721070e0018cdc8383000c6ce41bd8006364a0ddc0031b5906de0018db68363000c5aa41a7800634120d1c003195d06660018d9e8327000c6cb419180062cda0c6c0031a4d06160018ce68307000c6484181872206320b3c7c52815058e0018163174a2ebc2ea941882c707e40018baf281a0a9c5c2414f8e56150a0a3c395071e2aca09fc997133504f61d58994825f000c6c88c8b053a503466f41298bb24a1ca9189f0823316d43e285f2822f1e0c3c284b281b703c406d41098f7e0424085c3c327a9042639e87b481f3173c2838aa481ef1e4c13882731efd039e32280f881ab16dcad640d38f8617ea068c00318f61cd465340c78006329c62d9639195d02de65d8cb7016e32e2060d495185502de0c385ad09fd02d6033935e8167000c1b340a7800631b465694871941027e407809f224e10e487b409f887a606203fc003161e2d4c58f8365168d01f659c8b4916860fbc20890ec80e7000c60c8c490a9230e2032c0030f2d00c6b36878e80570acc627401fa67206b41b595e0803716dc2ec92371072067a002c6a90d4e320a001c0050386000c0db80048007006c2d0801f0056000c018812907f1000e039809f00ca1e1c00180210b9601f45ef8b7b09b208844d788d717a6239430f8b4480fb) (q (ReplayFast.packedGroup 6 0x3ee16c80fb0d0a1a2402580f9001e0d8433e818b076e1dac1e781cd07020db43af8765009a058c0d484b2839b0c4c19181c509aa1aa4290884883530a740d1825b0ba650d4bd2841111d2090c16b916908d217748fe80a682c75cc438382d1029a16340d786fb010a273a07dc0f90bfa058a07cc2d90f9a03e41b086db22a103e60c582d90f9a03e407d824f05b208148d091a901d21f346e2803f039a08fc354900f056604cc13e40f981d20f0416c804b0042081c0d480f9106603244a440fb85b21f340c5804b01f622e407c836f23be560c45c82d90f9a07a4892824f03fe37f40fe820308220ae4162424f83f208ae15980aa83ff08143e681cd047e0acc35481ff0de608aa11fc2a114aa08ea115d13d2abe456c46f84951176442c21686f48317062c1b0885103d1081615882b304b507a636381cd83460acc0de418b8f5e062c0e1c1c306460a9c11d41c3853a0acc0e1418b85b21f3402581cd01d20a3c8ef912507820a446f18dc5004216140f4847d0316047408a8f6109f2125c217910a8317477c389818b03fa091c352418b81264bac01b818a83ff0ac40fc81bd05d20e5435484d5075e22dc37a41cd9b8a378c9dd858f0b0a468416c87cd009646a40e6805d03fe500c049803d006e12b427c84d51b8d07fe01091a3234203a41e082d90f9a07fc102828b27d6091c115420586fa19bc1a9877483ff092c1a241cd9b8a378c9dd80e905b21f34025811d022a13e424b855e8317420489290111f62062c20882c88327448c377911e830b11ec27c416382720c8c0a7c2af044104e6151829d042903e61a186bd09f2135489d40e5a17e43ec13f8fc081833d4c796827f1df102de2c3925c8097012c0c180b7030a0b640e083930d5203041758dfd059e0acc152800f187a07cc9f785af10920634470924502661f7417081950172187c0c940c1818202dc0c282d90382003c61e81f3297a0662060c2b3054902de14e8182809700ac019804b053a3202025c2a7005500ce228803306b650bc01986bf2b5203844c2800f029a02dc907926f021e044402593e9049e273a05bc0331cc6377435e940d0db61a5a019d5a901ca1d6c015940d0bb202dc3e18487154257444e2866f0c1e388c2fe81630d1a1014b5285fd006625fc049981305460a745f740b788a2503436d95a901b21d6c0aa8ddd001e0edc015867b0f9650ac35f89c5016e0304364814f02720a7464780f91929053e14e80aa82731b242e886bd01b20a748ad86a7095e04e465140c18d7a07343659123053a104464940b78d7a1b6c4aa82f5102a456a015c0150d7e0054007940d005603044e28205016e2e346768c570b5e0e5426784670172120c4338805032a04cca158cba816f00546ee80c1138a1af4a06802b040a182c00a80c1138a00ac007940d016e50ac0a781ff1cc62e3c62c9411197907fe5ca8c5f2822330a0a7ccf51cc633ba05bc02b281a03044e28015040a49143bd800f08a250ac5c18cb9099e02da060c7cb002900ae00a8ddd001e503467c8b930b5204d43e5940d002a37740078b93138a33cc62e84cf08ce0e4405c86ab281100560a7802b281a005467d80c119ee174466c85d90d8e5c4447488eb11da45a43ec87db047e339427b898b023233b4ae38cf8802b176400a84f5252d00560ff80150b62053c060940d0bb209a46808ceb19ea173c26a841108ce059c68395c70b561a9c46b88df238e218c25f88f701b2029499c8a0127ca2e54180c1b520b109a600a940d2e2223b43ed88eb0fb223a48b485d30d8e1764134823f19c6059cae38ce884d333bc0b395c719fd08fe26a84110ae212f406c8581047e4ce20ffc015029e0304a0685d919c2336c66a8167252e04bc27a8cd70db61b1c35384cb228e10446628a79222e0414212414f9cca053a00ac5d90029058e3df940a829f4afc0aa935b01b20304015940d19ee173c74a8ced099e119c1bc87bf06b2562425f87310bc90306731802b2a1e50342ec80c119b2331467091c1135213d45c38cd7297223a48b48c2b02ce04ba060c02b281a543cc25898b0182332c6698cc92382143c4d4850d09ee058c18380d90c323344944814f19650306a0680c10566317a060d40d066e03043a881ff0566315a0ffc98b281a17644d4830102ce2e4a060d1c1250633ec5c686c70ba60e1c0da9626805700ac06081ff04d20cac724940d2a1e612c19383371bea2e545c9835b06010c9ec258327170900ae06082690656543ca06837506c600ac1b4830911110da61598c5c86c716dc629432ba81a0acc62c41ff84d20304a0692bf02aa398c49b81ff199a2e3c19b8387036a3d9a134c507018250342e782690db60cac2d2846706fe13dc1b183690efa1b1cb8888e91d861f421b4c4f7281a33ac68383ef14320da21b1c4670b4a571c353887d11ae237c1b188e510c651642d38cea86ff09a4195846f08ce133c2d2940d0db6173c28380c1070a0dfc3c386a710fa1af475743858efa1b1cb888eb3284d0dfe06085070b9e09a419584cf06fe061c0da893d1c5e160a1c1c3ab12350dfea068d0706d30f445ca4269982203041b492bf02aa4d6c06c85cf01f2388ca70935b01b25034918826881f303e4a82857084d333a467182691bf10da695f815526b603641e285cf281a132427b836908ce541c2088b5f0d86) (ReplayFast.packedGroup 6 0xedc1e681690636479cbb94109a5060924230804b03d500360d8824903a61184025807d063a07bc0aa832f0212078c59d926f0019078e02581e31bba0b2c31141e3859621ea084c10908263562084c04b162e4a0c5d3971f250a354a03ec31d00d201f4b64967a80fb09240e9846103620c74120835306aa25fcaed804b10f601f41528101857a064203ec8d1078a177c3c084610f7e5174a70928316be042472c95890b3616cc9ba828313fa1d7420380cf05a6194c08083810d3e2cd403e8b17024e2c220e9c31d048e595c517971d03a3503406341b184920c7421481e9048e2812074c33300e708fc03981d1287e0822039c26700e608fc13381d301d24d6c36381b083a7099c11f80e90d52078c2d781d306164d6cbc581b111ae174c70941d3ad4a06c42e9884911ae23943d18731055e5e7c0e940e983c603a40d8884911ae2394b88919906161cc4157916703a508fe0f182670662082411f809706aa0abc0e9423f8f821f1c0d894bd03a108ee159830a845316dc91b819f2702016c9444221a57e018c9ad404faa3e1774136804f0355084600781f081d35a9410380e904130c2c1598266840f0af406841ff92ae0ba2068c0d1047507a6be581e903fe3d12102d1eb23d9054e35581528407502c0a6420185161f8c14741f98b6a0b62048c9430432024201fc34b012e1f2c01f41f583ea619461d41f58d521a9c5f841bb83763a0a0eecaf5036a2ac20eacb29036a2af20e5c0b1052a02b45db41c38d0219d45cb41bb9012011cc2c41a7a03e43740ba8f44832b5d4c0c9c30905fd053e09a8284816302bc05880aa82472c2459a94871671034606382b50615031e01f801d803a070a043c5ab032502062798dee803b031c0438081187a03a400e81a32e2223a48b495c704860ae41fa8214810f020401f823a810300fc61e80e9018e00846e2801d056606f416280d105d221e40fc8081055a028c04388ae81a3031c01f85492972255c15688e904fa45a44e0884903f1031e01f82d9040900fe0a7801d018e022c01f82d901a20b9c0db83b7111e09ec160800f06220e342e9818706aa1a2c161825b251e20ec1898021099a117a068c2d9029e00fc12d801d018e369414e8312818f0b6401f825b055e080201fc14f01a2031c01f83b7111e0652068c14f018e00fc00e800f053a07146d282af0451031e0a781a7029e003c0108851018e07d40f882c912ae0bfa063c14f10a203a4010803f003a212406388d704d652ec17e40c79092235c4728081018e52e40dd84f307ea0474bd38a8303b9031e17b83f5055e0822040c5af0172064a01fc14f001e0edc063888f007e069c6f180211b8a068c13280ab05ae0a842e381550d8e03441608187072a245418c826103de200a01fc2d9076e053c447801d001e0c8c05582a101d2371401f815b069636940408133042a0d0c35e833d1ff1031e0a7801d001e0edc16c8277034e543c06380ab23d2072c4748395068645a4279878f0e120d2c2bf80a7072e0d3c16394792e160becafa814b004e183c09141cb818e620c055414f839607540a7821483ab0a8c61e8323029f30f414e814f03971f042fe41a7876e1dec0e58187072a075442488d711ca069ca1a826305c60a8ca0b81dd069e09aa0eac3230346072c1ca801d076e174cbd281d5069e0d54345808b04be097494791cb048613cc22e41d5854608520e5c00f01560a740e241a7860652e40d34195909223843ee88d711ca00741db85af072a0d2ca21820306da50d48cc87310652056c0ca85331b4a08420cac2af03aa369404581cb026606520eac221010204cc35d81d48407007414e81a71b4a0abc0ee41cb814a02e408f84f3039507fe2188f4e83d310f417941cda1ce05cc81341a9921215cc78a816d2029064e35384e483171b1c3658ce0830b1bec99c41058b124cf207dc5b32e3251f207cc7c5284900c6088935a803b03e400783b70316012c00e80e90042371401f84d501f625fc082805d01260d541e7836f283e0a2c8d091a30dba1c4c0b18031214609c41a390e102f24182018c0f9003a008407d810501d20edc6e2805d12fe024c16c8355079e0dbc14587130206507c8d191a10dba4d9c1c0800f022600c20b1c2a103460b5c4ab826480631dcc38484d3034602ac12d91e905ae00c41324105803a062c07c80e9023a13e408a849700423714007803f076e19ec025868702c604141e741638ed6604a082c3cd139d03ee6e280e9020a056c07d811d030a045207dc1051bc6163c2c280e9076e510c3f6836f0126507c1458037007a46848d186dd023612b427c401d8096062c07c801d01f60b6436d8361001e058c14e82a1034602ac12d91e9071e04cc2e9943509aa23a447687fd22d21f6c0ca8791098a029434f80d9022a064c128933682c70d8400783b705b2069c1898323038a14cc26a85d30726212415785af0266235c470822111ca471c3ee83552972466425e84c5032a0f3c181873108ce0364052836d06de0414194815b039604549978085004504e6287926881f7103c36d8361001e0b6407d829d0542068c2e99435082223a416b91692a1e177405382650a1e0cd4160856881f70c4c19181cd09aa1aa42168435228e43ec89595391ea5007616c86db06c203e4007804b0cfa073400e911701f604e200ec01d23e5))) (q (ReplayFast.packedGroup 6 0xcdc60242818b6e48dc01c917684fb190c3e4427b80261e5213bc87b2f26188a138c29d0566336a134ce6304d109b6262857d098109a613480c704d70af403e42698526034210ac29906460a7c10a423b8476437a133d2b50a1e2a02122c2b905660a9c5f34241927221eca6a862283db019403e416f8e7e26c20afd0230a96450a083c18b037e0942050cac705662b32040cf4502fa4372012c1210f960284040894706aa003cb9080252d51020604081070247117c0e984f10a6d041e3e584270eea0d4400786bf029902063e5877706960d4404040a1a5c60d2c1a887690103003c0a687a90b6220ba03cc079004101b626b80208093012408391df088a19e4122806d023a01f2024c04923be11149d38081051202841b9406d8ca2012403691df088a19e473440a18cf24bfc05093b7278a02041408287004e090433c824502464a3c317816e810356048e586790102057c97f4081809202849db8107004e477c22293c50cf201b4011809b01024c3497f81238ab6158418b40818b66020403e40a184d2012432880a1050e0a0431781ec814319e403680270092099c134853123a2477c0838445278a090412291cb0142008c16696488143026c05085990246047c03e4269a78a090433c8245139d099e9e282410cf2091429a89ce824719e403685d523a1041e09191df088a4f141208679048a437c0838f3684c727e44e7412384c6477c2228679048a099c11d97a9024627e40bd8ffe84cf477c2228679048a5ea4083812384c6477c2228679048a5fc40914263a3be111433c82451dd5048e9e282410cf209144e789ab13f23c1206ec0dd0245094636386cb160507e616c81f904a2568a0ecd30b2cad05be1f8816f03b10986b8781a884a31f1416c424f82ee3d4a124c49108da028408a4247a04e05c47a942438016004c049423f854e062a109c213178108ee5448f48813f027c23180208447137c0104213826a36220b7c16f02ea3c02104c20920c21bcc83942098dde1bc482f41ff85b2060a0f9c411004107ae15a82bb042907a619981eb04f6088c0f441eb83660ccc3a582a083d30ccc15e827c835f04cc09a8c68819b06bc0d6892f019a27e418f40cdabb625fc06641e383c63e041388f9883c709bc139909e80f701ec01041d388c207a401041bd84fa0b140ff81bc8363604c0104183866601f20a7c3ef004104062aa857b0aa501f6133823b001e01ca025c5070c2900860a781b100fa060c080804b004106362d995a28043060c35f942f0042377431181b100fa06cc59a8b391c1e2c22010c183036201f4a87802103a637743e5942f0d7e50540c6859b0b66012c0d98b33166a2ce458483950d4e049a0e9c183036201f4080c1b30201060e0e981830f9606c435f818d0fe9074ea17818283835d74bb44183820206c403e822303821d2c0c141b1801e053e0d881d301e2053a0e9c1b1164a0ad464041b180962b8a0ccc31d051906463dc8064831b04b4a0e89fc829f012c592413d8b0e61c2091cab301622e6a06ec0dd2ac9045e2da89a1238a1c441b7869c821302c45e580ad192903a619c8d0881470cf4583407f8b1e17da001c003029e07c203ec1f300fa39145e4407d80fa2ed40f9807f00fa2ed40f980a3178a383c07440a380fa2ed40f9950f0042028c074c6bf1785028e03e8bb503e60c2403fd42f173101f615e804b1571008602580211a8e01f458b800f03662e9a03ec0211a8e0bac03e8ddd1ab101f60108d4700fa003c5d3407d8042351c175942f0d7e342cba98d5480430af458b400d8042092403e8463014601fc08b83ff001a0c74034810880ff003403e80210492118c23085610ab601fc074812311aa16d435e412384920c7403f80690146476c6eb937506e504264a991da81d30fec2d9848f062e4c3432d407f81d201fc0398021049201f400680a3063a01a48ed89530a5e3baa03fc0e90492008403e800d08c60c7403480a323b60cbc4a983fd0a5e59fca8f8eeb00fe0a6c09b82de81d30034124802100fa11842b080a3063a01a46f191da80fb0084124807d23be07a2057c4091f7e101a03ed1df01460c74034821303de0554057835500fa0402057c00d0bba02bc05b8566815f0c7403480a323b6503400685dd01d2062410981ef02aa0cbc39880af062a20a43fe9169021206cc0f59389238217e409141098bea166c2da85b128660d4c0c489fd2cfa34a2057c31d00d2028c8ed940d01d2084c084832f1ab62c5c0d9818d0b6a16cc6ac8d53015e04f41aa8d46831b235400640e9863a01a405191db001a1774074818d1bc606420c6d283281a2ae2074c06901460c7410981ef02aa0d54074807d854a0ccc0df807c81d34a0c15e8bb4814700840068249063a5bd433c867703d217742b38587014603a400780b7009601ca080c04b032103a62c385dd01d217cc03240e981e2003c1db85dd2d3a0f3405b8eeb2c1a0a040748704814717742fa82a5018e0402010c00d063a091c01085dd13490086123800d145e0084006850f048e4f0c3068a2f2492092452f8a350cb60d9c051840c8043008404a4109801a0c749ad874526ea573203ec2eb054a0c3c0c6400da39a092418e81ef02aa0cbc0d881d308c201f400682cf05d60b2c0cc400d8492074c23081b1063a01a4025800d0bf649742c581092b52) (q (ReplayFast.packedGroup 6 0x1a600780c700ca07b43e38069030601f4108838d2d0a201447182b5014d01a603e82dd0e9608d202dc269016501060e6906a802b0054063800f01c2005600a800f01921704020819f112a4f9c06189f5056d010600a80c90bb217041b59671035a0104065925c80834a2400a80c9001e010407582b680830054064839d267e0dac2ec81ad024204a4b38928901de0104278836f00b6003c102806906ae24dc0cc9403036101a600a85c10bb2032402d83a106d606b41ce933f024204a402084f12ce20dbc94480ef040a02fc007819d014601a205fc20b265a06c2051c2eb014603dc57082b9158d01a62ec9671040a0c9a020c0150b82497200ac0150082031c0c14041802a035417c813b0282010418886fb030a074436d8069219e00aa020c015001e03540a0839d00824f9a00ac00f05d60052020c2b724ea375a00ac00f018a02fc00a80cd00fa02842db85d9014a003c1178239047a03440208f71067640c2068c239045e131c1ab86032e6640b2062c0cd00de005405f800f03a2031494e80d1098e0d5c10780e917da0a745fe40e983a20912068c1d101a1033600a80bf019a074407480d1842a0342074d29d018a074400785b7098e0d1c1ab8f11041e0a0c07440cd80fa016c05f800f056e245c35e8ded1e31005600791ad002a05742ec805b019a007a0aec015001e0386175807c802b031c8d692370b6e176450080e127ce0dac4f880390d7a06740e880bf001e0054a87820d06ae1b4c0fa9068802b48dc2db85d9140203849f3836b13e200e408f84f7001e005205fc00f068617642db819d02ba074405f91ad27ce48dc500836b01c227c401c811f09ee1af41a4950f002b09c433681d1002a091415181e286930d5ca678349079203a21a4c6bd0dae07d487240bf82ba0d0c2db80c5098e02fc1a3c97d02264a2499c8659033d02fe1a183d1068e0d0c0ae80c5017e16dc1a78349098e4ce408e865b024213dcb5986bd06164ea4154434f801e0d0c0ae80c5098e0d5c0e885b7033a0d3c99c94c5043607d21a7c5b70693043c92e434786860574062800f098e0d5c45a415d8686007c02d85d9001e0adc48b80cc81470f240518acc819b16dc175819d019a0cec0ae40cd819a057635e8ded0c360282066c357063a1af46f689c70141007e2db85d9003d032e2db85d90196159424584c70242057448380cc829f2fc40a78bf28253480c2988128868b1224023928d2ff9016e02d805d128e59a491b405b8bb24ce40d6805b06d659ba1a1c0c7068303440df807c81a3003c068433f94ae2b3219ec2b92e350cee3b585f6838b07140de4331836606fc5db4329a25243e41469114802f199c3469403264e054400b403f866200fc22b866701ce24c4089811109a60ca201fc4570cce092c081868d007e468449b801c867313d4063433192620cc419ac4f7018d00063f88000866343e489f828f22290cae3729150865343e485391151f9640ac86643279e2a41441489058863f0a4488e431ba1fa44641488f5480ab198c02a4319a1e23d24148910c821717c47394017802e042c96d427180660c5c64381d104e1032627a9583019220cc1b5811f023600e407089f0862f0f1c1538014840f1f2494680118c1a081c00891ec862b19a41334313a35a1af2188c5b708f90c361868f50861f407c81082951e110c3614a9114861706c49948307a27e445414c8f5085b3175495689a506810b367a882bfa1f20ab489f42a99ea243e4148911484f70a7c87c426b836a0cfc16642078c1e1004236415382a602aa002c005025d08065eb813303e334e409a8ba083cf06bc05541d7a00a05e4872401d81a2007413541c5826607a2080c1f3020106f6063807d03270ad405540738f8201ca0c8c0c700cb01f403282bb03ad019618196a500ca04fc15481c4827f0d241d981fd22ce08043af813e800706cc00197930322064c15e81bc83271c742dd850f129a09ec29c8047032603c426e83dc832703c4b6d850109ba01e450a4003840e000c0f88193032a079a0f8c19503e1064e0ca8193062106560d983028007000c0f881e90605000e001820705b206541738311066a0e344f29685057e1fec13488e5297206da16cc2dd03ce26343548234840f0b6403e80650f8e081a181c0c700f901ce007806500e50bfe244928c85fb0dac96a42f78e6e44ba074c0e9182a0cd460340e9867a03a2170c09d05c10bd6021849724b503fe07f8eee85e703c415e971a85d70aec15a82bd17d90ba63df810a83c72fb40f981e285c707cc7a242e1891611b216fc09b12a603ba169c5d523f904f609e834080ab0154186884e85a3001c20542cfa66e27ac08e421183d20842166c07b152d083e369820f253d0b2e2ec807c858f0b1c83342c983e64162163d059051e4142162d119225a0a3487e42c18b625d9203fc58900fd0ac621484188043110c010407580ea0082157c67f00410ab621d8020854b1354010429f8872008214dc437004101c60388020853310d4010429588660082149c43100410a462178020851f10b4010428d88560082123c43d0041057e0af911283431a7c0d040fb89ea03ea0a1c24720d504a60a18128804b114401241318b5604c200ac015018d0a2e0978b2e83370dc40cd40338066031a015c02b018d0a1e72b81fe850b16bc25b42838676) (ReplayFast.packedGroup 6 0x414217bcf1505324162177d06b049f093c80342ed826a1af2174c29b212d00b623b802c856b3e4c14d8fa2802302f4744804d0a1e05740a38599002210243e48007056902f69078405017a101c306957703a508ce0ae814704650a7e18c829f1e7e0a347a242e7889e28f408e42df85223d4a14fc319052a0a7c87642dda1c60a3c86d41ed82ea061428784fd091207b216cd0cb228209fc7e442d781aa13f20f0c6f303c10b4e7fe8ffb051e400a160c28b16622adc58a94bd15c10ade86d829b21c50ad60a3825b00122662158c0d52321097626784dd017d0926287824880930974024825e8543414482c828d20b90a7686e90df051a436a149c29d21e243b414990f6853b0a74886828f224d0a76146829b2225032e851828d2135000e0658002802f005c001410b8216000a141c2d90005007e00f800285034d9400142718fa6000a132d2b10005046608c8002827b04f4001425b8582000a124d35d000509161698002831b0634001423d85d2000a012c0250005048e091800284770a0400141d983b2000a11cc825000501fe03f8002846f37dc0014235a80e000a057c0af000506ee0dd80028407080c00142298452000a118d2a10005045e08b8002845f396400142238d7e000a07cc0f90005086e732800281f703ec001421596be000a05bc0b700050416082800284233924001416782ce000a107c98b0005006e00d8002841b331c00142058a3e000a0ffc577000507b6430800283d73914001402f805e000a0f4c4c70005079623f800283c720dc00141cf839e000a0edcdbd000507364d08002838b114400141c1926e000a0deca3b000506de5108002836329ec00141a79bae000a0d1ce15000502ee05d800283432024001419f8eb6000a0ced5a90005066e46a800283334f9c0014195a50e000a0c8d41500050616a60800283074cac0014181a672000a0bfd237000505f6941800282eb470400141719152000a0b1d25d0005057e937800282bb175400141478b62000a0a0c5d7000504fe2ec8002827713c400141358f8a000a099c7bf000504ae2fd8002825317dc00141278bea000a07ec5f3000503de2f8800281d317bc00140e18b6e000a06fc5b5000503562d9800281a74cb4068c1f914f1033634a82488193000c2ea81e50ebe099a062c7cb0005030ea548002805341a40bb8f50804f000c2c8858b0bee165c2ca8861021613dc01395e106ee4a1a013c59106ee030c01480c5033600e43db802706f61c9417d40c782a606cc6f640c5800616442cb85950b1617dc085802908a6030c27b802706f60d4cb8e97f505de14e4b5440299baa000c2cb85950b22162c2fb80c31c6a031c70882d502160ddc714817102fa00a47108e7705de3b1c31d876b1d7a08dc0ed91f711620314730831d250e4dd46f940c58cba5932061c0030b2e16542c8858b0bee218408584f70efe030c06280c71c2207040a692f70192370c07e8dde81931dfc0d981531d81031e71a81771ba9031600180c30b2e16542c8858b0bee2184062877f0d7a3b042578153036604cc70240c580060ddc06240c38006165c2ca85910b1617dc430810b09ee030c06389cf0ece384429e8a24818f16442c5877f0b2a053497b8ded1d81030e00185910b1617dc2cb8595021613dc1bb845301863844062d721007200644f840c3825a5a4c51240b982be1bcc17b406d80da088c05f40a988be06c2034c0a900d102ce3388091a3da0184319407380c20174a52406581221dac10d405b85da0962027c66b08e5000e0018302803b5ff4007c03d0171000e00e833301e2000c15a807300ca058a001c06504d203c40f680030f8e003c0de81c503d206cc02780b3030206dc42582e6809f068c12d826510965caa001c0f100b607fc03280030bba013ca6f91ad2a3e282c16f817f1259000e00181bc80d301a478440b584aa097402294e481531adc82381752029021e8d0837280a70e54a6388df1176218c46b91c711ca1a9c3bd85ad030e119c26786c70ba6021c8cc8513286a37e4a3488730dea12f4054828f0a8e014c06f8855056101f603e86bf016a030c0628b05163602fc0638b2128222b7a063cddd00f903160618189029a289403e87cb287e068435e900e818750bc03e40b5818602d403e80bf2b521afc06c82311695030e03e95a901b250bc6ee80b5017e06240618b1116ae174c3638df910d61ff4053940e8187062409a807d2b52036405f85ad028e1a9c0938231162502d60c48607016a147403e94572ada05340d086bd200902d6303807d01861f2c18284872b524dd43ad8269031205344bf809706aa4dec5688269090e02d455080d3139e1d8c27e89df2f91030e732807c817f01f42ec80bf164e37745a180c31616031458c950f07be50647078b3c818b030c58580bf164e01f46ee8b430bb250641848b3c818701f405f942f164d02fe1598ae48173010c08f40a796862b0c05c8aec80cb01942ef97350039028e0d3830f04760a54034c9ab1e6d0196063801d00d20194bc980a300f901a600e806903a207b409f81eb00f901a600e800f032201a405380b3818e1d2c03e40a78646068c032898705ae174400e800f032216bc03480c72b56060c47482a10ffa50ca034c069032a06f2034c06502560d02032c01d00d2031c03e800f03660192051c2b504b5)))) (q (q (ReplayFast.packedGroup 6 0x43407d82ed08ea00c41508085065209cc062876b053a0f246414031800a013c0164019800a00b400c92df012100b60028293003200b47e2912727a602d2016c005013e0064016810d025603ec018402d9f920a6c7e04019800a04ac00280d9005a006408d403185da078200cc0b3000a00d414980610076512406697d7007e00cc070814701aa052c0a682e500320bc4bf3402d80be033401a827901660014149806100a207bc0788069044a016432a81f7102647dc01682b5006e5f5c01f809301c2051c0188256805b00b49dc90f680b3001401a80b308460a4a018c0cd006a03141a9803103a206d402c403581664b7c0668035096a43b201ac0050166034407380cd00be014414680cb043200d409587650ebe1dac162911b09320a72068c0cd01b219ac33382da819b001406680d10cd6199c88684bb22550346066800521e202cc02f80e72146034488681c7225204ac10782ec81a3033496f80b2819b00140598293084600148938671016b1ba489540b381b202ca04ec14714cd017e002805f1446017c04e829b016a477c86540b581b2017c96f80b2805b18f4137802c8167001408e409d80be477c85f405f800a0a4c14f809d00be42fa04ec09d000a0a7c149828d00be430a04ec005053e0a4c862805f80be092c0e8953281233f047e1828d1f8902167ce8f93051a3e5a000c00102ae07ea000c1c9000101a617490a4806305340e18030807f0014093815d059d00ce15b81790063400c14d8ffa800b00140a3806906720cd401981110062024433693fd0c1a057428792b50a76096c204812114ce2804b90403180660ce401893492a721a5c0188335067200cc01e840902260012018c033067200fc176814f006604440ca8031077a00ac08190ce807f00fc0d78005030a00cc042863f01d1021619a803f010a00cc088809d051e1ba4885409d84864562042d1210dd2449201fc085000a00cc19c803f01a2086c8f14085806600c4195403380d20ce419a811500660214059823f05da0272059c00500d20ce419a80910cda185c506830e810b00cc04286430c921a5a042c339066a1f2400289cf010a051c09f876b0251021619c8033000a051c09f812905da1a6c1774033800a086c1884005866a0334042801700d20ce400280e102fe0664132977b243a00cc088824b04760bf409281b7061500ce04280b300d209940bf8335019a005c0198339080a045406980d70169034e9ba828903821b6a002c335010a034c0a6970f050e4c540428031066a0214019815b067210141548335019a021400b8235067200cc202800502a606d419340d3810a02cc19a80cd00660ce420280d3139e035e3b5823e81a700c4042c0cd066a0ce40b980d30066101417680d1012208fc12980850496039c0888069062608d406b8041222e48d487381771f6e3dec81a904114de41520bbc179200d05ce0668177035e033419a833900661014034876b013a075c0b990690dca41aa0ebd0e70dca43920b9c17902e61b9402081f5200d05ce0b981d7204a07d601c8121047648d20d7c32b229905de03492df08960452066c177019a02cc34b4177819a0cd419c8033080a02a40a7c0310d2d033619c80d101220cd419c8033080a056c176814f019a45620a7c335067200cc202814f05da03440ad80910dd206ba0adc33903f24c4a0a7c3350d2e1bbc01f82cc8067056c8d081770066053c306833503ea45648ab8a270122033606691210222090e25d8fd083eb1ba40ad91a102ee00cc0a7860d066a456c5138091035f442c1479124829f1bbc3729158806705dc31f86410d120a040a7803303e9053e019863f02ee0cd434480690c8a190c19c90b722123ebc137814f0572602c641417782b64684306806906720cd4176809102ee1a5c32286890ed604d406281f50552090c11d84d32d5202acb7781af200907d619c8005057207d20adc15b042905de907869682b7074496d411384364682087c25904be0d349ba403183a200c436d40b380d20cd4059409180d20cd404840e9828e04fc19c8335022206ac0ad81d900161024441407f8e160c6a034c335022605dc034815d01d201fcc27823e80ff01a4074807e80d301a407b814701c205dc0898335021e08fc8f993a104c1043e07b807f82ee044c19a8f59228a0ab4880406980fe01a2066c291224243bc1568f4680ff0ce49da8113019a05dc19a807f013b0aa437282de80ff01fc170861706724ed408980cd013a05dc19a832d083e01aca7a875f059a044c18e406982260cd408781290ed60c649d080688633044c18c80c302ee0cd415486e5066a044c0bb82df0623074436d42dfa22e0b7c87d410f86320c440bb8113066a0b34054810f27ca4c9418ec6e50285043e0bb81130152043c2ad818085230a4414782991e850c6619c82ed02510c4619a830b821604a20bbd3a9066a0ce4188804302260c2c3778113066a0ce49d48311277a233430782e1021e3d3c7e4911320ce3af40bb9003251a12ec0a091a122810c46466860f05c24ef4744830f82ba0614287810a85233d741489104847f440418f8f5881af074406b823f0055056eabe8039077a056c240430992ba24ec005823a860b0cc405f43039eae450c14c911a85bb0b7486e42fba03e406c147902283bb07740d981bf170d0be678a9067055a) (q (ReplayFast.packedGroup 6 0xbac2698103158d01260008009005602a4007835506a600d4024806100b604d41d14061892a0d4c1aa875d039a0e8a02dc0a9006a1254244876d0c9a4a3c1d18933021e045a024c0a9251e043c34b8495144e03e435e402b800a003c0008009012a0d541a981a7000a02b4076988d25c200f4169800b010a289415e81c2801f001401588fd000200240548039027e00d4068800f00920d4c03a4049800a0024000802b2d8a02a4024840b25b608540648005020e093a024c005005600d400080090152122406a813f0072088c8fe8277001e0d340648205025224bc36d81070ec20694113830280570674011c005031d006616c80e5055a0302007c2f3001d0006000801193d64f940c0400f800a03a419f4001800a00240ae801906a60d34000800f00222a34119809700c202dc002938104724b8404c8119025600149c082ed00da08242848b1d036602aa008c0010012004400080fa801f0414000c00100d64c54004801906aa003c09a802b0d2d001e0d98bb88003001400c8355001e04d41a984fd0ec21d9c0268023000200ac0a6815d000e2a2a015c20b2552069c0654007800a13f40d48a8d0fce5892000c00500320d4c27e800f0ec21d9c02680230d820004003806705550006002800f009a13f40ae801900f60d4c3b08767004604d41a68355001247b410580011516145c2b296248003001418484fd026a47b41058001009a057403d82f9262a035426482690ab6042c232848b14020364002802b163a1aa4145838300bd00ae03c8064804703540ae850f2ea2292415889a7151d0066002802300561d8406280950012005c00c82f90076028200cc00509fa03dc04a8497091201240ae856b2ea200640d4404982ba156c0854017800a005c27e402b82ba034c0028009012a0042011c005012a05740048093000a13f400840098ed600243b5812b001f044401a4009800a003cc27813f001208bc07e829f01aa02f2007c00513210036044808300450016107809f03a2003c00280f101ea037c0e28231022600ac18b812f031600341518b5d1852014c610400d801e001404580490d16050c006835300b60dca089c00504620c42014c0291e0503d60028162813f00140be4097849a0252024c00f01161a2c002809f0092074a03dc497033205fc1ce807585fe124a032cf530dc23d3a01ccebd1baa0a6474d400b858e00e40548293000a0434169816b05f60174047800b2cae00cc1a682dc80730a4c05480050072004a019c17905a5005e15d820f002e0b2c0ed401781ea01d40328113022a0aec03d811b001e085c00b86692b9a1b1c5988ac5070e09ac5a58033012d046e08a821700ea01ec00b8f52822b0abc03a807b1e9d040e00782170205044e10b801481eb03d403d8075018a3d62088c0d5032101d610b8075000a04ec04a410d801e0252081c2eb028903d609d815e80cb02cc00782170206422403280f4820701948ef822480cb477c10b92df0cd61a34322806481f703540cd40f5a3be6002074c2170679039e66f8d951b02181414540d784ba034e06a812681a303140c640cd888a49a2065c00f031d032617b9066816b067c95f87e5020d02ce09f81da815f21ec0f1862280df01bc05493e520360ab481140ad845200e4490988d0301029e05380af016202b45e740af814e02c464d4013827e623404781ab00260762013c371004d028e9d0844b0301026607091ee8023027c00881d2812f0b8c43d409381aa04a2048c0891bc1021e1d28ab6810b09240078aa7124202a203ac0d502c501c60e181bf144901a60d8816880bf36540df8b5680b3005c069825480ab06ac0d683c12d89010e021804702fd01460628096807f00fc35481e6809f01f405f86a7158500fe0f882d5026e080201dc1bf036600545ae4037813e00140d3818e8067057418a403181ea41aa000c0311ea2000414a912880030004018830d221d00c60008307006200041544031800244540188ec1000a09f401b80d502ba00ca01bc34504f900ce0f982408033011c09291773055000600c800107da0b3200cc66b25524e840c0400985ae04a2000c001227e006400480010066613c8f980072ffa0914244817480330004881866b27424074c2785450032477c860800901aa00cc01b8559229600ec346821700aa1bdc8838765221100ee32293df21321bdc10e8054806f05740b7846929ea05442594009800200cc00c8009006a09ec8794035800a13f2004ce8902ba00d40578009000e47b4196860d080a48240dd40339da23a2c321895e803300047a08f5b0c8619ac00c9577081100663218dd9309e47cc003840b048a122406440019ea2006403c807100ea091c894800102ba3b048ef90cd006600c401ac207243d00ce0ae8545048e44a4760807b01aa12242cc85590ab6452c812805502da1bdc8029171229100068c190cd0cba4f9474489eb264a409424b8fcb228e3e9413f8099000100c60149004805b108420f860d05a10076210841f00265f0a00cc67d057d003e0028019041e02f40a381270282003c514803d0812021c00c800f041e4d22007c005023a0064002800f023e00b401f81d3268e007405b812b0ed61d9497989f9014500b60a380d527790066002802d025602dc00c829f023a047c173815d0ebe1dac131856a80330014095802d0032) (ReplayFast.packedGroup 6 0x14e1af800880a3566c3ff87f901c5004e09f80d50252076c3af80131d0260d2009c005027e035409381db01920b1c244803d0b326234009855d0355012e00486c70ba61e840738d81034e03640dc4039800a04fc26480d6806f064c004402d827e0354093804d01920be42ad93ac8057001403a887a803f001407080d50609007683880f720b9006615e8008801f298c004c025000a0064007887b003e04fc002801900562c1c00e85d3001e21ec00480bf2eaa0e3c46b97a511ca2bd4a5c87e502ca2c52015c0050032007400480bf00562ca42d2802d05161a9c0298ab7073a0664052813110ba218c47288df1b7e5162016c005001e084443d402b800a04fc00c800f10f6007400480bf0a1e56d40ba8ab7006a16b4029828b2e061cac34f81a107da1114373856710ba1cc44ec400f800a0074363801903d60a2c0158ab7001202fc2d586a70ba2151400787912f4a235c57a91c709da069a007c005003207ac145800907020e3c0f28b072b6a003a015c005003a002402980be803f0844145401d800a00640128b310266060c0de8005043600640128ab705161dec1348215000a1b0c1ef80191652002405f85ad030e097423395b90095006609f801901be04d40944019800a002405f802d2b8e235c472801f003a00ac55e820d003100ae0028009017e00b4ae388e10fba007c0c481b503bd00760028009017e00b4ae388df10c616ac353802b003a06d44c6812d000a002405f87250e5a14fa00ec005005656d400480bf005a571c46b88e504360072015c02b000a0acc56e402b800a002405f802d2b8e23843ee802b006e00e410d8ac48073001409f8147001202fc10684e7054e02945818a0102fe22444824037836a5caa00fc005001202fc00f893d100a238cae38324803f08ac106801f005600b60028324805700140048417017d007e00288e6803b5c445624019ae222d2a005c085001500260368008800704fc00287e5034e03ac44880d5024e000c1ed4009800a0064004802d003a007c0028037078e013401580d9034e0a9c0ee401f827e001400080d5024e04a401b83c7009a016c056803901521d7c09c801f07bd00e600881ff01950076002802d009a00740be805b004302b417c80a3064d0076016801d001200dc02697110d8e0acc152802b11d223ac06c885900720e243c680ab22d21ff4028967d2abe210c0bd86ef07da008201cc005034e21d2016c13f02e20022015c005054a0eac1e3803900c221ec2328244803b04fc0b38009800a00dc00e80092a1e00b4b88806511d20cdc8b48b1b164200ac56f4065827e0014004950f005a01940ed80370002007436382b3163a10542924065806e01940da822a80cb04fc0ed803700020074823833700c900b61088008803b001400cc8e7006d002600283df006e02cc004875504a21b6c00c85d10f4e23b43ed813f000a0f7c2e8804d01aa0a940f984bd08ca166400e91168033001436d825107be2c0c0f99117309e460c4f59337005a0062004c0b3078219ec004800507be07cc1808036807307ccb8886c711da1f6c1364009800a04fc05983c10cf601341ef80d5024e1f940aa8039158a07cc056807b1e8a01bc82c8009010100e609f80050fca055444880d5024e04a405983c10cf600dc02683df00e6005403d80030016013c0cc80010ebe00e44bf4073800a174455e81f32e22141cbcc40659186019201bc13f000a00dc03983df00ee076c00081f3027e00141de96710cf6020486e92e102f23ff203bc0b300e600dc1de800507be01d633d82c880e7543c01bc025000a00dc598806d81aa030a032c005156a2c6cacd8b20806f009401b4061854a246a01bc13f000a2c5401b806110f61e84a5c88e922d208444f480650f620b02032c0052a9a2bd201bc13f000a2c54030887b016601341d78175030a47f40f68233099211940d086c728621d9406c803680c302cc39a941b02b223ac3ec810080a3051c142404f81c24a52024c133064100fe0138e30805f00140e58087017d00a6079873a804b04fc00280c5005e0144197800106960d541a88237004a067c11184b10406576c4bf9797019e00a403080dd014e00fc084836501b500fe09f8005018a0144000823709620d2c012819f2bb600bc1a8820312fe033c11183552f2e00a403080a701ba02bc03e804f248a2af2012c13f000a0314017805106a200940a68001046e00fc0f186bd0091018600286bd1ed2031c7b5403f800a04fc062802f00a20d440128001046e0d541a58a250b3e0f5c030964f025604a40f184570b0e1af40589379007e0a0c7d68f8b043e3e12030c0250053001409f805106a203140178a25000208dc1aa83d700ee05340f186bd007e00a2012c13f00a20004062822f004a4ad4553875d088a0682012c13f0a1e0314117814700a20d44000802f004a2a3c124875d019901267f580c7201d00e60fe916480571aa43f4401f83e60202003c00503aa06fc003400f800a007c00280e112fe248c94a4001801e04ac00280090002003c0e9809506aa00ac43d8293007a023c02e8761017100ae00280090002003c0e98293007a023c02e80730279003e00781a7000a0004004802b009213f4054803900b704fc03d40498092034401a4049800a01240008009005602a417a803501524f1400280a9092a))) (q (ReplayFast.packedGroup 5 0x6fc5df8007001a004445a8121002e1e8401086c7060a007c0ed8129024e013400a814b02920bfc00582df013a1d7c36d83d500d10056023804501520b7c36d8059034d0036004802505d5001e09f8005001207ac012801b000e0054086808d2e3a076c02a8049037e06cc19880191781001e004801703d60094003800d037e06cc0be823117822edc00cc021177d001e09f8009000a006c0f5802501aa076c09480ad011e4b8401e81bf036600645df87650a7e1d0400380710c3a2e5a00dc13f04e90066002801100ba2484047803d00660b72006c13f001207ac01280350112020c008800d003203840278a0107b603ac0cb4019801206cc0df801c801b00240088025001a254c0cb400d800a07a44914001801e00140048001002e009400c8029002a02ec106834d06a61a2c3b0800d0db6041c00d81210a4e0d74900965700c600c2006c13f000a00540ed81a7112209c4075875312a6003402180a88053002409f800103b606cc0df81eb004a00761988bbf2b8602aa00cc009027e001400081db037e009402a81ab246606b43f280b52ee60dac0a196a1001a026c7d38199005d005e09f80050012009400b81ab035a1f9403380ef06d6026c0cc81bf036608b200bc009000a04fc0358427002e00040ed803903d600940df801d01c200540be80bb041a0d3434580270ece004c00c81a704e203642ad859908ca00240df80090d8e50c41d78160803300142228027002a01ac00d91cb2402024400c401783d60044213806b002e007400a817d23ea00d43b9844d116a545c161401d801206cc0df8025177e0cc41168021047a2f0200bc13f000a0024012806b01aa076c09391df23e6005c54f803a802304fc0029233016a0102007c011001d006609f800501c206842ad8e87009d004600e81eb004a004400c8009052e00244da802180121b1c2e9846700521d3a00ec0e1018607ac01280110032004e0048d951b06570c6464011827e00140708127007200fc0d1807b0041003e01b8019027e0014012801d03d6012c0078d8303b6365401c803f002600ac8378d5100a200b443d8011059100b6002813f03b608cc95a82670059014600480791b12084c028401d80720072025c039004a2f0400ec01d018500aea8783bd005500de0048037057a04fc00481eb004a014c0ed804b00c21d0c02b800880c304fc00481db004a0bac34585d3034e03644da80090b5e1fccb4040538012001401282eb0f42000402991df00ca1b1c36d804100d60182032c13f000a477c3f2889100c34e8454f4053800a002401281eb059221eca878053052e00243a594b911d21ff40e7959b1909) (q (ReplayFast.packedGroup 2 0x2c0be80270012041c36d80130d16048c3b992712e6d004e0be803500b60b7a004c009002222d40d380eb13f21b7c054868b00f203fa001c009000a04fc0d981bf002e07ac012805f178205f405d8013004e076c02d802301521ec400187651a4601fc6c4401584420122005c009000a04fc0d9802503d6) (ReplayFast.packedGroup 0 0x3c0008005000e005c0128011116a048400680150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38854 : (runProg 6 (evenMask 217) (s38854,get4 s38854 0) p38854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h44 h56 h64 h79 h80 h86 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38854 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3455,Z7267,(R u1 Z7 1)⟩,⟨Z969,Z4444,Z969,Z969⟩,⟨Z1755,Z5335,Z1755,Z1755⟩,⟨(R u49 Z2493 49),(R Z6168 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z174,Z3718,(R (R Z7485 u64 64) u80 80),Z174⟩,⟨Z1186,Z4655,Z1186,Z1186⟩,⟨Z1947,(R Z5454 u86 86),Z1947,Z1947⟩,⟨(R Z2652 u60 60),Z6536,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u24 Z369 24),Z3988,(R (R (R Z7753 u44 44) u64 64) u108 108),(R u24 Z369 24)⟩,⟨Z1358,Z4824,Z1358,Z1358⟩,⟨(R (R Z2081 u103 103) u120 120),Z5576,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R Z4256 u86 86),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1500,(R Z5101 u86 86),Z1500,Z1500⟩,⟨(R u45 Z2306 45),Z5723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6950,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R (R Z7370 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),Z4492,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1813 u103 103),Z5364,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,Z7535,(R u65 Z233 65)⟩,⟨(R u24 Z1207 24),Z4704,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1968,(R Z5489 u86 86),Z1968,Z1968⟩,⟨(R u56 Z2736 56),Z6588,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R Z7786 u64 64),(R u65 Z434 65)⟩,⟨Z1402,Z4847,Z1402,Z1402⟩,⟨Z2145,Z5606,Z2145,Z2145⟩,⟨(R u124 Z2986 124),(R (R Z6799 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4306,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1536 93),Z5125,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z5796,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,(R Z7015 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R Z7419 u80 80),(R u65 Z67 65)⟩,⟨Z1017,Z4532,Z1017,Z1017⟩,⟨(R Z1843 u44 44),Z5401,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2550 113),(R Z6340 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3845,Z7592,Z277⟩,⟨(R u29 Z1255 29),Z4763,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2000 39),Z5519,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R (R Z2786 u86 86) u120 120),(R (R Z6636 u44 44) u108 108),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z502,(R Z4130 u86 86),(R (R Z7819 u44 44) u108 108),Z502⟩,⟨(R Z1435 u60 60),Z4871,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2187,Z5645,Z2187,Z2187⟩,⟨(R u124 Z3029 124),Z6843,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u12 Z795 12),(R Z4350 u86 86),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5147,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2364 109),Z5956,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3297 124),(R (R Z7130 u44 44) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3674,(R Z7463 u80 80),(R u65 Z118 65)⟩,⟨Z1042,Z4587,Z1042,Z1042⟩,⟨(R Z1869 u108 108),(R Z5431 u86 86),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2589 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,Z7707,(R u79 Z328 79)⟩,⟨Z1329,(R Z4802 u86 86),Z1329,Z1329⟩,⟨Z2043,Z5541,Z2043,Z2043⟩,⟨(R u56 Z2841 56),Z6692,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u79 Z555 79),Z4155,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1473 29),Z5079,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,Z5675,Z2233,Z2233⟩,⟨(R u124 Z3085 124),(R Z6880 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z925,Z4396,Z925,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5185,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6048,Z2435,Z2435⟩,⟨Z3341,(R (R (R Z7195 u44 44) u80 80) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7275 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z980,Z4452,Z980,Z980⟩,⟨Z1761,Z5342,Z1761,Z1761⟩,⟨(R u49 Z2504 49),Z6184,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z183,Z3724,Z7495,Z183⟩,⟨Z1193,Z4668,Z1193,Z1193⟩,⟨Z1951,(R Z5459 u86 86),Z1951,Z1951⟩,⟨(R u124 Z2669 124),Z6548,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u24 Z373 24),Z3994,(R Z7762 u64 64),(R u24 Z373 24)⟩,⟨Z1369,Z4828,Z1369,Z1369⟩,⟨(R u45 Z2095 45),Z5587,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,(R (R Z6772 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z671,Z4266,Z671,Z671⟩,⟨(R u29 Z1504 29),Z5105,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),Z5737,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3175,(R (R Z6964 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R (R (R Z7382 u44 44) u64 64) u108 108),(R u1 Z38 1)⟩,⟨Z998,Z4507,Z998,Z998⟩,⟨Z1818,Z5372,Z1818,Z1818⟩,⟨(R u113 Z2520 113),(R Z6312 u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z256,Z3767,(R (R Z7548 u44 44) u108 108),Z256⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4731,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1973,(R Z5497 u86 86),Z1973,Z1973⟩,⟨(R u56 Z2749 56),(R (R Z6601 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4027,(R (R Z7798 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1409,Z4852,Z1409,Z1409⟩,⟨(R Z2159 u44 44),Z5615,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2990,(R Z6805 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4320 u86 86),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),Z5129,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2336 45),Z5806,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3237,(R (R Z7020 u44 44) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z7438 u80 80),(R u65 Z71 65)⟩,⟨Z1024,Z4547,Z1024,Z1024⟩,⟨Z1848,Z5411,Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z6368,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z288,Z3852,Z7607,Z288⟩,⟨(R u93 Z1286 93),Z4785,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,Z5523,Z2030,Z2030⟩,⟨(R u56 Z2796 56),(R (R Z6648 u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z506 u76 76),Z4135,(R (R Z7824 u44 44) u108 108),(R Z506 u76 76)⟩,⟨Z1444,Z4887,Z1444,Z1444⟩,⟨Z2204,Z5654,Z2204,Z2204⟩,⟨(R u124 Z3033 124),(R (R Z6856 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4363 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1623 24),Z5155,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u45 Z2383 45),Z5988,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3306,(R (R Z7152 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R (R (R Z7469 u44 44) u80 80) u108 108),(R u65 Z128 65)⟩,⟨(R Z1091 u86 86),Z4596,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u109 Z1905 109),(R Z5436 u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,(R (R (R Z7717 u44 44) u64 64) u108 108),(R u79 Z334 79)⟩,⟨Z1343,(R Z4807 u86 86),Z1343,Z1343⟩,⟨(R u56 Z2047 56),Z5549,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6713,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z562 u76 76),Z4164,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),Z5086,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2237 u108 108),Z5697,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3093 124),(R Z6902 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z932 u86 86),Z4415,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5314 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2459 u64 64),(R (R Z6076 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3359,(R Z7199 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7289 u64 64),(R u65 Z24 65)⟩,⟨Z985,Z4467,Z985,Z985⟩,⟨(R u39 Z1770 39),Z5350,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2508 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3738,(R (R Z7515 u44 44) u108 108),Z190⟩,⟨(R Z1198 u88 88),Z4675,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,(R Z5468 u86 86),Z1960,Z1960⟩,⟨(R u49 Z2687 49),Z6564,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z386,Z4002,(R Z7775 u64 64),Z386⟩,⟨Z1382,Z4836,Z1382,Z1382⟩,⟨(R u109 Z2115 109),Z5593,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2973 124),(R Z6782 u80 80),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z694,Z4276,Z694,Z694⟩,⟨(R u29 Z1508 29),Z5110,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),Z5745,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),Z6987,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R Z7405 u80 80),(R u1 Z43 1)⟩,⟨(R u24 Z1002 24),Z4518,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1824,Z5380,Z1824,Z1824⟩,⟨(R u49 Z2525 49),(R Z6320 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3794,Z7552,Z263⟩,⟨(R u24 Z1215 24),Z4754,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u39 Z1982 39),(R Z5508 u86 86),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2754,Z6612,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z462 12),Z4042,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u12 Z462 12)⟩,⟨Z1414,Z4858,Z1414,Z1414⟩,⟨Z2171,Z5623,Z2171,Z2171⟩,⟨Z2999,Z6813,Z2999,Z2999⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4327 u86 86),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1568 29),Z5136,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),Z5845,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3258,(R Z7033 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R (R (R Z7446 u44 44) u80 80) u108 108),(R u1 Z100 1)⟩,⟨Z1031,Z4552,Z1031,Z1031⟩,⟨Z1856,(R Z5420 u86 86),Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6388,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3861,(R (R Z7615 u44 44) u108 108),(R Z296 u86 86)⟩,⟨(R u93 Z1299 93),Z4792,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2034 39),Z5530,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2828,Z6656,Z2828,Z2828⟩⟩,⟨⟨Z510,Z4140,(R (R (R Z7829 u44 44) u64 64) u108 108),Z510⟩,⟨(R u124 Z1452 124),Z4893,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2212 u44 44),Z5662,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3038,(R (R Z6864 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4368 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),Z5164,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2394 45),(R (R Z6001 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3321,(R Z7162 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3686,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u12 Z150 12)⟩,⟨(R u24 Z1108 24),Z4603,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1931,(R Z5442 u86 86),Z1931,Z1931⟩,⟨(R u113 Z2613 113),Z6497,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z3886,(R (R Z7741 u44 44) u108 108),Z353⟩,⟨Z1350,Z4813,Z1350,Z1350⟩,⟨Z2067,Z5554,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6726,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u12 Z570 12),Z4172,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u93 Z1488 93),(R Z5090 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5708,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6935 u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z941,Z4422,Z941,Z941⟩,⟨Z1730,(R Z5318 u86 86),Z1730,Z1730⟩,⟨Z2475,Z6096,Z2475,Z2475⟩,⟨Z3385,Z7209,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,Z7349,(R u65 Z28 65)⟩,⟨(R u24 Z990 24),Z4476,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1789,Z5358,Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R Z6229 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z7526,(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),Z4691,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1964,(R Z5476 u86 86),Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R Z6575 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4008,(R (R Z7779 u44 44) u108 108),(R Z402 u88 88)⟩,⟨Z1386,Z4840,Z1386,Z1386⟩,⟨(R u109 Z2128 109),Z5599,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2982,(R Z6788 u80 80),Z2982,Z2982⟩⟩,⟨⟨Z715,Z4292,Z715,Z715⟩,⟨(R u93 Z1529 93),Z5117,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5769,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3206,Z7004,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R Z7412 u80 80),(R u65 Z63 65)⟩,⟨(R u24 Z1006 24),Z4527,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1831,Z5385,Z1831,Z1831⟩,⟨(R u49 Z2530 49),(R Z6332 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3827,(R (R Z7581 u44 44) u108 108),Z267⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4758,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u39 Z1989 39),Z5512,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2782 u86 86) u120 120),Z6624,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z478,Z4047,Z7808,Z478⟩,⟨(R u12 Z1421 12),Z4866,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R Z2183 u108 108),Z5636,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3021 u60 60),Z6833,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z791,(R Z4342 u86 86),Z791,Z791⟩,⟨(R u93 Z1583 93),Z5141,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2360 109),Z5886,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3291 124),(R Z7077 u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3654,(R (R (R Z7454 u44 44) u80 80) u108 108),(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),Z4571,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1865 u108 108),(R Z5425 u86 86),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z3874,(R Z7626 u64 64),Z300⟩,⟨Z1322,Z4798,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5535,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6673,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4147,(R Z7839 u64 64),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),(R Z5073 u86 86),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,Z5670,Z2229,Z2229⟩,⟨(R u124 Z3079 124),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z906,Z4379,Z906,Z906⟩,⟨(R (R Z1658 u80 80) u88 88),Z5177,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z6012,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3333,(R Z7191 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3710,(R (R Z7478 u64 64) u80 80),(R u12 Z159 12)⟩,⟨(R u24 Z1154 24),Z4619,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1940,(R Z5448 u86 86),Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6512,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3978,(R (R Z7749 u44 44) u108 108),(R u24 Z363 24)⟩,⟨Z1354,Z4817,Z1354,Z1354⟩,⟨(R (R Z2077 u103 103) u120 120),Z5570,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2901 49),(R (R Z6741 u44 44) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z577 12),Z4186,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u93 Z1493 93),(R Z5095 u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z5716,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3105,(R Z6941 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z960,Z4434,Z960,Z960⟩,⟨Z1750,(R Z5325 u86 86),Z1750,Z1750⟩,⟨(R Z2485 u80 80),Z6136,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3434,Z7243,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R (R Z7272 u44 44) u108 108),(R u1 Z14 1)⟩,⟨Z971,Z4447,Z971,Z971⟩,⟨Z1756,Z5339,Z1756,Z1756⟩,⟨(R u49 Z2497 49),(R Z6175 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z177,Z3719,(R (R Z7487 u64 64) u80 80),Z177⟩,⟨Z1187,Z4656,Z1187,Z1187⟩,⟨Z1948,(R Z5455 u86 86),Z1948,Z1948⟩,⟨(R u124 Z2662 124),Z6540,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u24 Z370 24),(R Z3990 u86 86),Z7754,(R u24 Z370 24)⟩,⟨Z1359,Z4825,Z1359,Z1359⟩,⟨(R Z2082 u120 120),Z5579,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2934 113),Z6759,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z4258,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R u29 Z1501 29),Z5102,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z5724,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6952 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R (R Z7377 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),Z4495,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1814 u103 103),Z5366,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),Z6272,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3763,(R (R Z7539 u44 44) u108 108),(R Z244 u77 77)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4707,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1969,(R Z5492 u86 86),Z1969,Z1969⟩,⟨Z2742,Z6592,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z4022,Z7787,(R u65 Z440 65)⟩,⟨Z1406,Z4848,Z1406,Z1406⟩,⟨Z2156,Z5607,Z2156,Z2156⟩,⟨(R u124 Z2987 124),Z6800,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z722 u77 77),Z4310,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1552 u86 86),Z5126,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u45 Z2333 45),Z5800,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3232 u64 64),(R (R Z7016 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R (R Z7422 u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z1018,Z4535,Z1018,Z1018⟩,⟨(R Z1844 u44 44),Z5403,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2551 113),(R Z6344 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3847,(R (R Z7598 u44 44) u108 108),Z282⟩,⟨(R u29 Z1266 29),Z4766,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2001 39),Z5520,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2787,(R (R Z6637 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z503,(R Z4131 u86 86),(R (R Z7821 u44 44) u108 108),Z503⟩,⟨Z1440,Z4874,Z1440,Z1440⟩,⟨(R Z2188 u108 108),Z5646,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3030 124),(R Z6847 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z796 12),(R Z4351 u86 86),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u93 Z1594 93),Z5150,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2365 109),(R Z5972 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3300,(R (R Z7138 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R Z7464 u80 80),(R u65 Z125 65)⟩,⟨(R u29 Z1044 29),Z4588,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u108 108),(R Z5432 u86 86),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2590 49),Z6428,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z329,Z3879,(R (R Z7712 u44 44) u108 108),Z329⟩,⟨Z1330,(R Z4803 u86 86),Z1330,Z1330⟩,⟨(R u56 Z2044 56),Z5542,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2843 56),Z6696,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u79 Z556 79),Z4156,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1475 29),Z5081,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2234,Z5678,Z2234,Z2234⟩,⟨(R u124 Z3087 124),Z6893,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z929,Z4403,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6060,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3351,(R Z7196 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R (R Z7277 u44 44) u64 64) u108 108),(R u65 Z21 65)⟩,⟨Z981,Z4462,Z981,Z981⟩,⟨Z1762,Z5345,Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6192,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z186,Z3733,Z7496,Z186⟩,⟨(R Z1195 u88 88),Z4670,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,(R Z5462 u86 86),Z1954,Z1954⟩,⟨(R u124 Z2674 124),Z6552,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z375,Z3997,(R Z7765 u64 64),Z375⟩,⟨Z1370,Z4829,Z1370,Z1370⟩,⟨(R u45 Z2096 45),Z5588,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2965,Z6775,Z2965,Z2965⟩⟩,⟨⟨Z682,Z4270,Z682,Z682⟩,⟨(R u29 Z1505 29),Z5106,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),Z6966,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7398 u80 80),(R u1 Z39 1)⟩,⟨Z999,Z4511,Z999,Z999⟩,⟨Z1819,Z5373,Z1819,Z1819⟩,⟨(R u113 Z2521 113),(R Z6313 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z257,Z3773,(R (R Z7549 u44 44) u108 108),Z257⟩,⟨(R u24 Z1212 24),Z4732,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1974,(R Z5498 u86 86),Z1974,Z1974⟩,⟨(R u56 Z2750 56),(R (R Z6604 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z455 u77 77),Z4028,(R (R Z7799 u44 44) u108 108),(R Z455 u77 77)⟩,⟨Z1410,Z4853,Z1410,Z1410⟩,⟨(R Z2160 u44 44),Z5616,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2991,Z6807,Z2991,Z2991⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4322 u86 86),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1557 29),Z5131,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),Z5809,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,(R (R (R Z7021 u44 44) u64 64) u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z87,Z3632,(R Z7439 u80 80),Z87⟩,⟨Z1025,Z4548,Z1025,Z1025⟩,⟨Z1850,Z5417,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R (R Z6376 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z291,Z3854,(R (R Z7612 u44 44) u108 108),Z291⟩,⟨(R u93 Z1287 93),Z4786,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2031 39),Z5525,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z6649 u44 44) u64 64) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R Z507 u76 76),Z4136,(R (R Z7825 u44 44) u108 108),(R Z507 u76 76)⟩,⟨(R u124 Z1446 124),Z4888,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2209,Z5657,Z2209,Z2209⟩,⟨(R u124 Z3034 124),Z6858,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4364 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1629 u64 64),Z5158,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5992,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u124 Z3309 124),(R (R Z7153 u44 44) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,(R (R (R Z7470 u44 44) u80 80) u108 108),(R u65 Z129 65)⟩,⟨(R u24 Z1098 24),Z4599,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1906 109),(R Z5437 u86 86),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,Z7724,(R u79 Z340 79)⟩,⟨Z1347,(R Z4808 u86 86),Z1347,Z1347⟩,⟨Z2048,Z5550,Z2048,Z2048⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6716 u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u12 Z566 12),Z4167,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u93 Z1484 93),Z5087,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2238 u108 108),Z5700,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3096 124),Z6912,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z933,Z4416,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6080,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3375,(R (R Z7201 u64 64) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7296 u80 80),(R u65 Z25 65)⟩,⟨Z986,Z4470,Z986,Z986⟩,⟨(R u39 Z1771 39),Z5351,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2509 113),Z6220,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3739,Z7516,(R Z191 u76 76)⟩,⟨(R Z1199 u88 88),Z4676,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1961,(R Z5472 u86 86),Z1961,Z1961⟩,⟨(R u113 Z2708 113),(R Z6568 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z392,Z4003,(R (R Z7776 u44 44) u108 108),Z392⟩,⟨Z1383,Z4837,Z1383,Z1383⟩,⟨(R u109 Z2116 109),Z5596,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2975 124),(R Z6785 u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z695,Z4277,Z695,Z695⟩,⟨(R u29 Z1509 29),Z5113,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z5746,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R (R Z6994 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R Z7406 u80 80),(R u1 Z44 1)⟩,⟨Z1003,Z4519,Z1003,Z1003⟩,⟨Z1825,Z5381,Z1825,Z1825⟩,⟨(R u49 Z2526 49),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z264,Z3799,(R Z7556 u64 64),Z264⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4755,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u39 Z1983 39),Z5509,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2768,Z6613,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z471 12),Z4043,Z7803,(R u12 Z471 12)⟩,⟨Z1415,Z4859,Z1415,Z1415⟩,⟨Z2179,Z5624,Z2179,Z2179⟩,⟨Z3012,Z6815,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z788 12),(R Z4328 u86 86),(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u93 Z1580 93),Z5137,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5855,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3260,(R Z7035 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R Z7448 u80 80),(R u1 Z101 1)⟩,⟨Z1035,Z4556,Z1035,Z1035⟩,⟨Z1857,(R Z5421 u86 86),Z1857,Z1857⟩,⟨Z2574,Z6392,Z2574,Z2574⟩⟩,⟨⟨(R Z297 u86 86),Z3866,(R (R Z7616 u44 44) u108 108),(R Z297 u86 86)⟩,⟨Z1304,Z4793,Z1304,Z1304⟩,⟨(R u39 Z2035 39),Z5531,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2831,Z6660,Z2831,Z2831⟩⟩,⟨⟨(R Z511 u76 76),Z4143,(R (R (R Z7831 u44 44) u64 64) u108 108),(R Z511 u76 76)⟩,⟨(R u124 Z1454 124),Z4896,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2213 u44 44),Z5663,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3042,(R (R Z6865 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z883,Z4370,Z883,Z883⟩,⟨(R Z1655 u80 80),Z5172,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6003 u44 44) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3325,Z7177,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3697,(R Z7474 u80 80),(R u12 Z152 12)⟩,⟨(R u24 Z1111 24),Z4604,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1934,(R Z5443 u86 86),Z1934,Z1934⟩,⟨(R u113 Z2614 113),Z6500,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3950,Z7743,(R u24 Z356 24)⟩,⟨Z1351,Z4814,Z1351,Z1351⟩,⟨Z2069,Z5557,Z2069,Z2069⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6730 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u12 Z571 12),Z4182,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u93 Z1489 93),(R Z5091 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5710,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6936 u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z957,Z4423,Z957,Z957⟩,⟨Z1735,(R Z5320 u86 86),Z1735,Z1735⟩,⟨(R Z2482 u108 108),Z6120,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3395,Z7210,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R (R Z7355 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z991,Z4479,Z991,Z991⟩,⟨Z1799,Z5361,Z1799,Z1799⟩,⟨(R u113 Z2513 113),(R Z6231 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R Z7532 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u24 Z1204 24),Z4692,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1965,(R Z5479 u86 86),Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4011,(R (R Z7780 u44 44) u108 108),(R (R Z403 u80 80) u88 88)⟩,⟨Z1389,Z4842,Z1389,Z1389⟩,⟨Z2133,Z5601,Z2133,Z2133⟩,⟨(R u124 Z2983 124),(R (R Z6792 u64 64) u80 80),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4294,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1530 93),Z5118,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,Z5774,Z2329,Z2329⟩,⟨Z3207,(R Z7008 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R (R (R Z7416 u44 44) u80 80) u108 108),(R u65 Z64 65)⟩,⟨(R u24 Z1007 24),Z4528,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,Z5388,Z1834,Z1834⟩,⟨(R u49 Z2531 49),(R Z6333 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3829,Z7582,Z268⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4759,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u39 Z1996 39),Z5514,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z6629 u44 44) u108 108),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z491,Z4048,(R Z7811 u64 64),Z491⟩,⟨(R u12 Z1425 12),Z4867,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2184 u108 108),Z5637,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3023 u60 60),Z6834,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z792,(R Z4343 u86 86),Z792,Z792⟩,⟨(R u93 Z1590 93),Z5142,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R Z5894 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3293,(R (R Z7088 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R (R Z7460 u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1039,Z4572,Z1039,Z1039⟩,⟨(R Z1866 u108 108),(R Z5426 u86 86),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z304 39),Z3875,(R (R Z7690 u44 44) u108 108),(R u39 Z304 39)⟩,⟨Z1323,(R Z4799 u86 86),Z1323,Z1323⟩,⟨(R u39 Z2039 39),Z5536,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6676,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R Z7845 u64 64),(R u79 Z550 79)⟩,⟨(R u29 Z1469 29),Z5075,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2230,Z5671,Z2230,Z2230⟩,⟨(R u124 Z3080 124),Z6869,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z907,Z4384,Z907,Z907⟩,⟨Z1659,Z5178,Z1659,Z1659⟩,⟨(R u109 Z2420 109),Z6016,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R Z7192 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3712,(R Z7479 u80 80),(R u12 Z161 12)⟩,⟨(R u24 Z1155 24),Z4620,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1943,(R Z5449 u86 86),Z1943,Z1943⟩,⟨Z2626,Z6516,Z2626,Z2626⟩⟩,⟨⟨Z364,Z3979,(R (R Z7750 u44 44) u108 108),Z364⟩,⟨Z1355,Z4819,Z1355,Z1355⟩,⟨(R Z2078 u103 103),Z5571,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2921 113),Z6750,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4187,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1495 93),(R Z5096 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2302 45),Z5718,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6942 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z962,Z4435,Z962,Z962⟩,⟨Z1751,(R Z5326 u86 86),Z1751,Z1751⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6144 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3451,(R (R Z7250 u44 44) u108 108),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R (R Z7273 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z972,Z4450,Z972,Z972⟩,⟨Z1759,Z5340,Z1759,Z1759⟩,⟨(R u49 Z2500 49),(R Z6176 u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z179,Z3721,Z7490,Z179⟩,⟨Z1190,Z4666,Z1190,Z1190⟩,⟨Z1949,(R Z5457 u86 86),Z1949,Z1949⟩,⟨(R u124 Z2663 124),(R (R Z6541 u44 44) u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z371,(R Z3991 u86 86),(R Z7758 u64 64),Z371⟩,⟨Z1360,Z4826,Z1360,Z1360⟩,⟨Z2083,Z5580,Z2083,Z2083⟩,⟨(R u113 Z2939 113),(R Z6764 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z4260,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R u29 Z1502 29),Z5103,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z5733,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6954,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R (R Z7378 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z996 24),Z4496,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1815,Z5368,Z1815,Z1815⟩,⟨(R u113 Z2518 113),(R Z6296 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3764,(R (R Z7546 u44 44) u108 108),Z247⟩,⟨(R u24 Z1209 24),Z4708,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1971,(R Z5493 u86 86),Z1971,Z1971⟩,⟨Z2743,Z6596,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z4023,(R Z7793 u64 64),(R u65 Z441 65)⟩,⟨Z1407,Z4849,Z1407,Z1407⟩,⟨(R Z2157 u44 44),Z5610,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2988 124),Z6801,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4314 u86 86),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1553,Z5127,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z5801,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R (R Z7017 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R Z7436 u80 80),(R u65 Z69 65)⟩,⟨Z1019,Z4536,Z1019,Z1019⟩,⟨Z1845,Z5406,Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z6352,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z3848,(R (R Z7605 u44 44) u108 108),Z284⟩,⟨(R u29 Z1267 29),Z4767,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2002 39),Z5521,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z6640 u44 44) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z504,(R Z4132 u86 86),(R (R (R Z7822 u44 44) u64 64) u108 108),Z504⟩,⟨Z1441,Z4875,Z1441,Z1441⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨(R u124 Z3031 124),(R (R Z6849 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z797,(R Z4352 u86 86),Z797,Z797⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5151,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2381,Z5976,Z2381,Z2381⟩,⟨(R u124 Z3302 124),(R (R Z7145 u44 44) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R (R Z7467 u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z4594,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z5433 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R (R Z7713 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1341,(R Z4804 u86 86),Z1341,Z1341⟩,⟨Z2045,Z5544,Z2045,Z2045⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6697 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u79 Z557 79),Z4162,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1476 29),Z5082,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2235,Z5679,Z2235,Z2235⟩,⟨(R u124 Z3089 124),(R (R Z6894 u44 44) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z930 u86 86),Z4404,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5192,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2457 u44 44),Z6064,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3352,(R Z7197 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7283,(R u65 Z22 65)⟩,⟨Z983,Z4463,Z983,Z983⟩,⟨Z1763,Z5346,Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6196,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3735,Z7498,(R Z188 u76 76)⟩,⟨(R Z1196 u88 88),Z4671,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,(R Z5463 u86 86),Z1956,Z1956⟩,⟨(R Z2677 u120 120),Z6556,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z380,Z3998,(R (R Z7769 u44 44) u108 108),Z380⟩,⟨Z1380,Z4831,Z1380,Z1380⟩,⟨Z2107,Z5589,Z2107,Z2107⟩,⟨(R Z2968 u60 60),(R Z6779 u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z692,Z4272,Z692,Z692⟩,⟨(R u29 Z1506 29),Z5108,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z5741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),(R Z6970 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R Z7400 u80 80),(R u1 Z41 1)⟩,⟨(R u24 Z1000 24),Z4515,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1821,Z5375,Z1821,Z1821⟩,⟨(R u49 Z2523 49),(R Z6316 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3774,(R (R Z7550 u44 44) u108 108),Z261⟩,⟨(R u24 Z1213 24),Z4752,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1975,(R Z5501 u86 86),Z1975,Z1975⟩,⟨Z2751,Z6608,Z2751,Z2751⟩⟩,⟨⟨Z459,Z4031,(R (R Z7800 u44 44) u108 108),Z459⟩,⟨Z1411,Z4854,Z1411,Z1411⟩,⟨(R Z2162 u44 44),Z5618,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2992,(R (R Z6811 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4325 u86 86),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1564 29),Z5132,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),Z5810,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3245,Z7022,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R (R Z7443 u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1029,Z4550,Z1029,Z1029⟩,⟨Z1851,(R Z5418 u86 86),Z1851,Z1851⟩,⟨(R u113 Z2556 113),Z6380,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3855,(R (R Z7613 u44 44) u108 108),(R Z294 u86 86)⟩,⟨(R u93 Z1292 93),Z4788,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2032 39),Z5526,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2804 39),(R (R (R Z6651 u44 44) u64 64) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R Z508 u76 76),Z4138,(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z508 u76 76)⟩,⟨(R u124 Z1448 124),Z4889,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2210 u44 44),Z5658,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3035 124),(R Z6862 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4366 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,Z5159,Z1645,Z1645⟩,⟨(R u45 Z2385 45),Z5996,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3314 u120 120),(R (R Z7154 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,(R (R (R Z7471 u44 44) u80 80) u108 108),(R u65 Z130 65)⟩,⟨Z1102,Z4600,Z1102,Z1102⟩,⟨(R Z1920 u103 103),(R Z5438 u86 86),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6448 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3884,(R (R Z7734 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1348,(R Z4811 u86 86),Z1348,Z1348⟩,⟨(R u56 Z2049 56),Z5552,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2852 56),Z6723,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u12 Z567 12),Z4170,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),(R Z5088 u86 86),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2239 u108 108),Z5701,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6916 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z934 u86 86),Z4419,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1712,(R Z5316 u86 86),Z1712,Z1712⟩,⟨(R (R Z2461 u44 44) u64 64),Z6084,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3378,Z7202,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R (R (R Z7300 u44 44) u80 80) u108 108),(R u65 Z26 65)⟩,⟨Z988,Z4471,Z988,Z988⟩,⟨(R u39 Z1782 39),Z5352,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2510 113),Z6224,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3741,Z7517,(R Z192 u76 76)⟩,⟨Z1200,Z4687,Z1200,Z1200⟩,⟨Z1962,(R Z5474 u86 86),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6572,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4006,(R (R Z7777 u44 44) u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨Z1384,Z4838,Z1384,Z1384⟩,⟨(R u109 Z2121 109),Z5597,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2976 124),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z696,Z4280,Z696,Z696⟩,⟨(R u29 Z1510 29),Z5114,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z5752,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,Z6996,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z7407 u80 80),(R u1 Z45 1)⟩,⟨Z1004,Z4520,Z1004,Z1004⟩,⟨Z1828,Z5383,Z1828,Z1828⟩,⟨(R u49 Z2528 49),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,Z3823,Z7558,Z265⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4756,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u39 Z1984 39),Z5510,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2777,Z6616,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z472 12),Z4044,Z7804,(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),Z4861,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2180,Z5632,Z2180,Z2180⟩,⟨Z3018,(R Z6817 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z789 12),(R Z4332 u86 86),(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u93 Z1581 93),Z5138,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2358 109),Z5862,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3261,(R Z7074 u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R Z7449 u80 80),(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),Z4564,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,(R Z5422 u86 86),Z1860,Z1860⟩,⟨Z2575,Z6396,Z2575,Z2575⟩⟩,⟨⟨(R Z298 u86 86),Z3868,(R (R (R Z7617 u44 44) u64 64) u108 108),(R Z298 u86 86)⟩,⟨Z1307,Z4794,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5532,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6664,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z512,Z4144,Z7833,Z512⟩,⟨(R u124 Z1457 124),Z4897,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2214 u44 44),Z5665,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3044,(R (R Z6866 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z894,Z4371,Z894,Z894⟩,⟨(R (R Z1656 u80 80) u88 88),Z5173,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2409 109),(R (R Z6004 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,(R (R Z7181 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3707,(R Z7475 u80 80),(R u12 Z156 12)⟩,⟨Z1114,Z4615,Z1114,Z1114⟩,⟨Z1936,(R Z5445 u86 86),Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6504,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z358,Z3966,(R Z7747 u64 64),Z358⟩,⟨Z1352,Z4815,Z1352,Z1352⟩,⟨Z2071,Z5558,Z2071,Z2071⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6733 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4183,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1490 93),(R Z5092 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5712,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6938 u80 80),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z958,Z4426,Z958,Z958⟩,⟨Z1736,(R Z5321 u86 86),Z1736,Z1736⟩,⟨(R (R Z2483 u80 80) u108 108),Z6128,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3399,(R Z7214 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3546,Z7357,(R u65 Z30 65)⟩,⟨Z992,Z4487,Z992,Z992⟩,⟨Z1800,Z5362,Z1800,Z1800⟩,⟨(R u113 Z2514 113),Z6256,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z7533,(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4702,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1966,(R Z5480 u86 86),Z1966,Z1966⟩,⟨Z2731,Z6580,Z2731,Z2731⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4012,(R (R (R Z7781 u44 44) u64 64) u108 108),(R (R Z404 u80 80) u88 88)⟩,⟨Z1394,Z4843,Z1394,Z1394⟩,⟨Z2136,Z5602,Z2136,Z2136⟩,⟨(R u124 Z2984 124),Z6793,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4295,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z5121,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z5781,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,(R (R Z7009 u44 44) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7417 u80 80),(R u65 Z65 65)⟩,⟨(R u24 Z1008 24),Z4530,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1837,Z5389,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6335 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z3830,Z7583,Z270⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4761,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u39 Z1998 39),Z5515,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2784 u86 86) u120 120),(R (R Z6632 u44 44) u108 108),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z492,Z4126,(R Z7814 u64 64),Z492⟩,⟨(R u12 Z1427 12),Z4869,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R Z2185 u108 108),Z5641,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3026 124),Z6835,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z793,(R Z4344 u86 86),Z793,Z793⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5143,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2362 109),(R (R Z5926 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3294,(R (R Z7100 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R (R (R Z7461 u44 44) u80 80) u108 108),(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),Z4583,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1867,(R Z5429 u86 86),Z1867,Z1867⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3876,(R (R Z7698 u44 44) u108 108),(R u39 Z310 39)⟩,⟨Z1327,(R Z4800 u86 86),Z1327,Z1327⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5537,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6680,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z551 79),Z4151,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1471 29),Z5077,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2231,Z5673,Z2231,Z2231⟩,⟨(R u124 Z3082 124),(R Z6873 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z923,Z4387,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5181,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6024,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3337,(R Z7193 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z164,Z3715,(R Z7480 u80 80),Z164⟩,⟨(R u24 Z1158 24),Z4651,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1945,(R Z5452 u86 86),Z1945,Z1945⟩,⟨Z2628,Z6520,Z2628,Z2628⟩⟩,⟨⟨(R u24 Z365 24),Z3980,(R (R Z7751 u44 44) u108 108),(R u24 Z365 24)⟩,⟨Z1356,Z4820,Z1356,Z1356⟩,⟨(R (R Z2079 u103 103) u120 120),Z5572,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),Z6751,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z582 12),Z4188,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u93 Z1497 93),(R Z5097 u86 86),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2303 45),Z5719,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6945 u64 64) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z967,Z4436,Z967,Z967⟩,⟨Z1753,Z5329,Z1753,Z1753⟩,⟨(R (R Z2487 u80 80) u108 108),Z6156,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3452,(R (R Z7258 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7274 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z979,Z4451,Z979,Z979⟩,⟨Z1760,Z5341,Z1760,Z1760⟩,⟨(R u49 Z2502 49),Z6180,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z180,Z3722,(R (R Z7494 u44 44) u108 108),Z180⟩,⟨Z1191,Z4667,Z1191,Z1191⟩,⟨Z1950,(R Z5458 u86 86),Z1950,Z1950⟩,⟨(R u124 Z2668 124),(R (R Z6544 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3992 u86 86),Z7760,(R u24 Z372 24)⟩,⟨Z1368,Z4827,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z5586,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6768,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4262,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5104,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z5736,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z6958 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R (R Z7379 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z997,Z4506,Z997,Z997⟩,⟨(R Z1817 u103 103),Z5371,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),(R Z6308 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3765,(R (R Z7547 u44 44) u108 108),Z255⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4730,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1972,(R Z5494 u86 86),Z1972,Z1972⟩,⟨(R u56 Z2748 56),(R Z6600 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4024,(R (R Z7797 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1408,Z4850,Z1408,Z1408⟩,⟨(R Z2158 u44 44),Z5612,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2989,Z6803,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z768 79),(R Z4318 u86 86),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u29 Z1554 29),Z5128,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2335 45),Z5805,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),(R (R Z7018 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R (R Z7437 u44 44) u80 80) u108 108),(R u65 Z70 65)⟩,⟨Z1023,Z4546,Z1023,Z1023⟩,⟨Z1847,Z5410,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6360,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3850,Z7606,Z286⟩,⟨(R u93 Z1281 93),(R Z4784 u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2003 39),Z5522,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6644 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z505,Z4134,(R (R Z7823 u44 44) u108 108),Z505⟩,⟨(R u124 Z1443 124),Z4884,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2203,Z5653,Z2203,Z2203⟩,⟨(R u124 Z3032 124),(R Z6855 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4362 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5152,Z1606,Z1606⟩,⟨Z2382,Z5980,Z2382,Z2382⟩,⟨(R u124 Z3303 124),Z7147,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3679,(R (R (R Z7468 u44 44) u80 80) u108 108),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z4595,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5434 u86 86),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z332,Z3881,(R (R Z7714 u44 44) u108 108),Z332⟩,⟨Z1342,(R Z4806 u86 86),Z1342,Z1342⟩,⟨(R u56 Z2046 56),Z5546,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 Z2846 56),(R Z6700 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z558,Z4163,Z558,Z558⟩,⟨(R u29 Z1478 29),Z5083,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2236 u108 108),Z5692,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3091 124),(R Z6900 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z931 u86 86),Z4414,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5313 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6068,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3357,(R Z7198 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7286 u64 64),(R u65 Z23 65)⟩,⟨Z984,Z4466,Z984,Z984⟩,⟨Z1765,Z5347,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6204,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3737,(R Z7500 u64 64),(R Z189 u76 76)⟩,⟨(R Z1197 u88 88),Z4672,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,(R Z5464 u86 86),Z1957,Z1957⟩,⟨(R u49 Z2682 49),Z6560,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z3999,Z7771,Z383⟩,⟨Z1381,Z4833,Z1381,Z1381⟩,⟨(R u109 Z2110 109),Z5592,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2970 u60 60),(R Z6780 u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z693,Z4274,Z693,Z693⟩,⟨(R u29 Z1507 29),Z5109,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z5742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),(R (R Z6985 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R (R (R Z7404 u44 44) u80 80) u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z1001 24),Z4516,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1822,Z5376,Z1822,Z1822⟩,⟨(R u49 Z2524 49),(R Z6319 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3793,(R (R (R Z7551 u44 44) u64 64) u108 108),Z262⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4753 u86 86),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1976,(R Z5502 u86 86),Z1976,Z1976⟩,⟨Z2752,Z6609,Z2752,Z2752⟩⟩,⟨⟨(R u12 Z460 12),Z4032,(R (R Z7801 u44 44) u108 108),(R u12 Z460 12)⟩,⟨Z1413,Z4857,Z1413,Z1413⟩,⟨Z2170,Z5619,Z2170,Z2170⟩,⟨Z2997,Z6812,Z2997,Z2997⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4326 u86 86),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1566 29),Z5133,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2339 45),Z5816,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3254,(R Z7030 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R Z7445 u80 80),(R u1 Z92 1)⟩,⟨Z1030,Z4551,Z1030,Z1030⟩,⟨Z1854,(R Z5419 u86 86),Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z295,Z3857,(R (R Z7614 u44 44) u108 108),Z295⟩,⟨(R u93 Z1293 93),Z4789,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5527,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u39 Z2807 39),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z509 u76 76),Z4139,(R (R Z7828 u44 44) u108 108),(R Z509 u76 76)⟩,⟨Z1450,Z4892,Z1450,Z1450⟩,⟨(R Z2211 u44 44),Z5661,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3037,(R (R Z6863 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4367 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5163,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6000,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3318,(R (R (R Z7157 u44 44) u64 64) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R (R (R Z7472 u44 44) u80 80) u108 108),Z141⟩,⟨(R u24 Z1107 24),Z4602,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,(R Z5441 u86 86),Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6496,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3885,(R Z7740 u64 64),(R Z349 u103 103)⟩,⟨Z1349,(R Z4812 u86 86),Z1349,Z1349⟩,⟨(R u56 Z2050 56),Z5553,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6724 u44 44) u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u12 Z568 12),Z4171,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1486 93),(R Z5089 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2240 u108 108),Z5707,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3100 124),(R (R Z6925 u44 44) u108 108),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z936,Z4420,Z936,Z936⟩,⟨Z1723,(R Z5317 u86 86),Z1723,Z1723⟩,⟨Z2469,Z6088,Z2469,Z2469⟩,⟨Z3384,(R (R Z7208 u44 44) u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3503,(R (R Z7346 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z989,Z4472,Z989,Z989⟩,⟨(R u39 Z1783 39),Z5353,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2511 113),Z6228,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3756,(R (R Z7524 u44 44) u108 108),(R Z193 u76 76)⟩,⟨(R u24 Z1202 24),Z4688,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1963,(R Z5475 u86 86),Z1963,Z1963⟩,⟨(R u113 Z2714 113),(R (R Z6573 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4007,(R (R Z7778 u44 44) u108 108),(R Z401 u80 80)⟩,⟨Z1385,Z4839,Z1385,Z1385⟩,⟨(R u109 Z2122 109),Z5598,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,(R Z6787 u80 80),Z2979,Z2979⟩⟩,⟨⟨Z714,Z4290,Z714,Z714⟩,⟨(R u93 Z1527 93),Z5116,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z5756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,(R (R Z7002 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R Z7410 u64 64) u80 80),(R u65 Z62 65)⟩,⟨Z1005,Z4526,Z1005,Z1005⟩,⟨Z1830,Z5384,Z1830,Z1830⟩,⟨(R u49 Z2529 49),(R Z6328 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z266,Z3826,(R Z7560 u64 64),Z266⟩,⟨(R u24 Z1218 24),Z4757,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u39 Z1987 39),Z5511,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2781 u120 120),Z6620,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z475 12),Z4046,(R Z7807 u64 64),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),Z4863,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2182,Z5633,Z2182,Z2182⟩,⟨(R Z3020 u60 60),(R (R Z6832 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z790 12),(R Z4336 u86 86),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5139,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2359 109),Z5868,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,(R (R (R Z7075 u44 44) u80 80) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3653,(R Z7453 u80 80),(R u1 Z103 1)⟩,⟨(R Z1037 u88 88),Z4568,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1863,(R Z5424 u86 86),Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z6400 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3873,Z7618,(R Z299 u86 86)⟩,⟨Z1321,Z4797,Z1321,Z1321⟩,⟨(R u39 Z2037 39),Z5533,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2835 u120 120),Z6668,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z515 12),Z4146,(R Z7836 u64 64),(R u12 Z515 12)⟩,⟨(R Z1460 u76 76),Z4903,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2215,Z5667,Z2215,Z2215⟩,⟨Z3051,(R (R Z6867 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z905,Z4378,Z905,Z905⟩,⟨(R (R Z1657 u80 80) u88 88),Z5176,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2411 109),Z6008,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3331,(R Z7188 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3708,(R Z7476 u80 80),(R u12 Z158 12)⟩,⟨Z1148,Z4616,Z1148,Z1148⟩,⟨Z1937,(R Z5447 u86 86),Z1937,Z1937⟩,⟨(R u113 Z2616 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3970,(R (R Z7748 u44 44) u108 108),(R u24 Z359 24)⟩,⟨Z1353,Z4816,Z1353,Z1353⟩,⟨Z2074,Z5566,Z2074,Z2074⟩,⟨(R u49 Z2895 49),Z6740,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z576 12),Z4184,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u93 Z1492 93),(R Z5093 u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2300 45),Z5715,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R (R Z6939 u44 44) u80 80) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z959,Z4427,Z959,Z959⟩,⟨Z1749,(R Z5322 u86 86),Z1749,Z1749⟩,⟨(R (R Z2484 u80 80) u108 108),Z6132,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3433,(R (R Z7241 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z7363 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z993,Z4491,Z993,Z993⟩,⟨(R Z1812 u103 103),Z5363,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),(R (R Z6265 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,Z7534,(R u65 Z232 65)⟩,⟨(R u24 Z1206 24),Z4703,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1967,(R Z5488 u86 86),Z1967,Z1967⟩,⟨Z2734,Z6584,Z2734,Z2734⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4015,Z7783,(R (R Z405 u80 80) u88 88)⟩,⟨Z1395,Z4844,Z1395,Z1395⟩,⟨Z2144,Z5603,Z2144,Z2144⟩,⟨(R u124 Z2985 124),Z6795,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4296,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5122,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z5782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z7011,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z7418 u80 80),(R u65 Z66 65)⟩,⟨Z1009,Z4531,Z1009,Z1009⟩,⟨(R Z1840 u44 44),Z5398,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2549 113),(R Z6336 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z275,Z3842,(R (R Z7590 u44 44) u108 108),Z275⟩,⟨(R u24 Z1222 24),Z4762,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u39 Z1999 39),Z5516,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2785 u86 86),(R (R Z6633 u44 44) u108 108),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z495,Z4128,(R (R Z7818 u44 44) u108 108),Z495⟩,⟨(R u12 Z1430 12),Z4870,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2186 u108 108),Z5642,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3028 124),(R (R Z6841 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u12 Z794 12),(R Z4347 u86 86),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u93 Z1592 93),Z5146,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2363 109),Z5942,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3296 124),(R Z7106 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7462 u80 80),(R u65 Z117 65)⟩,⟨(R Z1041 u88 88),Z4584,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5430 u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3877,(R (R Z7705 u44 44) u108 108),(R Z321 u15 15)⟩,⟨Z1328,(R Z4801 u86 86),Z1328,Z1328⟩,⟨(R u56 Z2042 56),Z5540,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2839 u103 103),(R Z6688 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z554,Z4152,Z554,Z554⟩,⟨(R u29 Z1472 29),Z5078,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2232,Z5674,Z2232,Z2232⟩,⟨(R u124 Z3083 124),(R Z6877 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z924,Z4395,Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5182,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6044 u80 80),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3339,(R Z7194 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z173,Z3716,(R (R Z7482 u64 64) u80 80),Z173⟩,⟨Z1167,Z4652,Z1167,Z1167⟩,⟨Z1946,(R Z5453 u86 86),Z1946,Z1946⟩,⟨(R u56 Z2647 56),Z6524,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u24 Z367 24),Z3986,(R (R Z7752 u44 44) u108 108),(R u24 Z367 24)⟩,⟨Z1357,Z4821,Z1357,Z1357⟩,⟨(R (R Z2080 u103 103) u120 120),Z5575,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6753,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R Z4254 u86 86),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5100 u86 86),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2305 45),Z5720,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6948,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z968,Z4442,Z968,Z968⟩,⟨Z1754,Z5330,Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z6164,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,(R (R Z7265 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38854 ok38854)
