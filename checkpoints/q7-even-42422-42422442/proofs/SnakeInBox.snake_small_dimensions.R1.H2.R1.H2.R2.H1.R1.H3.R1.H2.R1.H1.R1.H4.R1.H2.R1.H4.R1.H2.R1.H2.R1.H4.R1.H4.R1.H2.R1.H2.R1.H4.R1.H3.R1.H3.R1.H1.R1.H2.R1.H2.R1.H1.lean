import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s37550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 738671708118220820) (lf 57349)) (node (lf 1843345) (lf 14228676692) (lf 1843345) (lf 1843345)) (node (lf 97926681115943860034904130) (lf 9371756733043346669614) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 1071946881670430756) (lf 876647) (lf 876647))) (node (node (lf 1140924423) (lf 3342663) (lf 828752496087728164) (lf 1140924423)) (node (lf 8633859947400709554314) (lf 95667175669776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 123157516910646) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282128667113555558440) (lf 118757658394704) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671497359) (lf 3359103) (lf 129749620490310) (lf 10671497359)) (node (lf 64324987412517) (lf 117658213859356) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 698139315229851656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 7969669054559328321544) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447049751) (lf 112163272884264) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 918844280247222312) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 85221681184782) (lf 1810643) (lf 1810643)) (node (lf 113039213249465437307715638) (lf 9076464693983683182604) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1597575) (lf 3522845) (lf 972858889278717972) (lf 1597575)) (node (lf 125906229436549) (lf 1144037463741677664) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 9298113871936450363438) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1062940781927301158) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3424597) (lf 1107975676206039076) (lf 11476787339)) (node (lf 1062944631225090188) (lf 8855401004873196158992) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 9371954905720602493000) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957263) (lf 783715955024183312) (lf 9076897092324469669996) (lf 5435957263)) (node (lf 134702591025301) (lf 8855211861385427648542) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 1130531058946473992) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194665) (lf 7231871349203642138632) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972877333) (lf 11544059948) (lf 5972877333) (lf 5972877333)) (node (lf 2056363) (lf 1080981565829988392) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 882790749048438804) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 747674509326467084) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 8781388851895389683734) (lf 4630683653)) (node (lf 1035927981531652258) (lf 5829873768000938803216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 7822338320538517733428) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 1062950677531951160) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3514795) (lf 828753596270444582) (lf 112709673787531)) (node (lf 131403384938639) (lf 954848888546983964) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 9372026965513663807564) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091621) (lf 5460866824533992112136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013723795) (lf 9664225296) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 7896125284738862252062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 738675560435449868) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852679251) (lf 8707745983091911983112) (lf 7852679251) (lf 7852679251))) (node (node (lf 1302683) (lf 1135014320159031342) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 7379508371979579588652) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 747682760361295894) (lf 16980353229) (lf 16980353229)) (node (lf 140204310388927) (lf 5534689832924518449166) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 8560262110191096102934) (lf 2617319431)) (node (lf 7046766629) (lf 9297870661063897497616) (lf 7046766629) (lf 7046766629)) (node (lf 128107668906181) (lf 138550545711156) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1130537660042870852) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980976582794) (lf 3309935) (lf 107757508804676) (lf 7527046286980976582794)) (node (lf 7583637521) (lf 9297969746852769595420) (lf 7583637521) (lf 7583637521)) (node (lf 1728595) (lf 138552827412566) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 7969633025762309292040) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 13087506460) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 1008900880973791272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 1130531059214909452) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461525) (lf 8707836055084459556872) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399822) (lf 13422362691) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 9298077842039919706156) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 1107970730551590934) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 9002749776382260445198) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3260687) (lf 6789149498030877360148) (lf 90119)) (node (lf 1351843) (lf 1080981565829988419) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 100067235512366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 828753601303609382) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 3375437) (lf 8707691955289546227748) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 7527172381168909221904) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 138550679928886) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 129752774836304) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222795) (lf 3178881) (lf 1062968266563715142) (lf 11745222795)) (node (lf 64324987297813) (lf 9371954881531346681884) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1130493675550572552) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762366017710) (lf 9076473698983914684424) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488007) (lf 1597480) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 1080973869248479272) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1044920335231418382) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 7969669056758351577100) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335443) (lf 3473695) (lf 8707836061681529323540) (lf 1335443)) (node (lf 1026919682161262724) (lf 1135039060579942512) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504451858498) (lf 8855446057362144362542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 1098969578946330662) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3408215) (lf 1071946878650286116) (lf 1155085)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 138551887888456) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930637) (lf 1130537662458789992) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5435957257) (lf 900799095143686160) (lf 5435957257) (lf 5435957257)) (node (lf 6936804533563976614036) (lf 8855220868584682405918) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1130534357481406472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584161873) (lf 8560036922513145774088) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825377289) (lf 1144008871808360492) (lf 3825377289) (lf 3825377289)) (node (lf 4094074909) (lf 15033172008) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 85222083919892) (lf 8389369941) (lf 8389369941)) (node (lf 8389566573) (lf 882782498147827724) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 7231871356900223533078) (lf 11074084997)) (node (lf 2751782949) (lf 7379400270195359711248) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 8855392017465150701620) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 107762541969476) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3211625) (lf 1044926379994955814) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 6420241642551826022428) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 8265105231896812109908) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091565) (lf 630578719320277000) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 1143993478645571600) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 117658348077086) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917878962176150) (lf 828747552983023628) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880275) (lf 972852292208869384) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478020865789331144716) (lf 12080930868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 98967589650476) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 85222218055702) (lf 1826911) (lf 1826911)) (node (lf 1148555359906676926) (lf 9002677718788222386190) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 9076861016248450646038) (lf 4764852231)) (node (lf 3825541129) (lf 819734300642836496) (lf 3825541129) (lf 3825541129)) (node (lf 127557845983428) (lf 109963377180726) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040927463) (lf 16844980294) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3309941) (lf 1098986069003124804) (lf 25840603766799)) (node (lf 1369155862459121680) (lf 7527172387765978988572) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 16309199059) (lf 9298240000213807661152) (lf 16309199059) (lf 16309199059)) (node (lf 13503584177088541540398) (lf 666607516339306504) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 117110136283269) (lf 900806791725080606) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 1008901980485435432) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866687700) (lf 1130534357749841932) (lf 123159866687700) (lf 123159866687700)) (node (lf 1135041812513980628) (lf 6051171644292049518604) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14966579343) (lf 1144024269602144328) (lf 14966579343) (lf 14966579343)) (node (lf 1564857) (lf 8855446056262632734764) (lf 1564857) (lf 1564857)) (node (lf 1843297) (lf 828752501791981604) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 972855590743834638) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 828743700665794580) (lf 1106053)) (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 109962840309806) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 91269867552806) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3539277) (lf 8560172045895129923620) (lf 900799099506311300)) (node (lf 95119232770189) (lf 7896125277042280857616) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344237589254090412032012) (lf 8855355999663247949896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542600) (lf 138005084799056) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745353871) (lf 131954482479139) (lf 1062968266563715152) (lf 11745353871)) (node (lf 101716973740197) (lf 900806791724859422) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319253) (lf 882790748243132424) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584211053) (lf 738665111048454152) (lf 7584211053) (lf 7584211053))) (node (node (lf 819742003734659206) (lf 900827139401121836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 954875276826345512) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365782) (lf 7231862344203410636812) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 872488965) (lf 3195173) (lf 9003074038853966594068) (lf 872488965)) (node (lf 30239724199943) (lf 16912449603) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736550504384708614) (lf 131953073193006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 882806692436803640) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3539287) (lf 8781623046772594769956) (lf 42333143965709)) (node (lf 25841409253391) (lf 138548129792016) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681615) (lf 9298113888429124780108) (lf 16040681615) (lf 16040681615)) (node (lf 110016382146554406048989228) (lf 1099008061853302892) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956873) (lf 954842291477438480) (lf 9731956873) (lf 9731956873)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 1130538755527983112) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 828737102924939272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261038683465875464) (lf 963865983540813870) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107741) (lf 1135039055815114792) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1130531059751780372) (lf 8389369885) (lf 8389369885)) (node (lf 1139548161054703804) (lf 1062926485121712140) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 7969822184643240591382) (lf 13221601413)) (node (lf 3825541159) (lf 85771570872336) (lf 3825541159) (lf 3825541159)) (node (lf 48933166948361) (lf 8265105214304626065460) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 972885282054144068) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3342697) (lf 9076861025044543668262) (lf 112711552868493)) (node (lf 3154485265) (lf 94568469331996) (lf 3154485265) (lf 3154485265)) (node (lf 62127843385361) (lf 131955623329876) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307497500845) (lf 8707493781512778776584) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3557007381) (lf 783712101566103580) (lf 3557007381) (lf 3557007381)) (node (lf 135802505339063) (lf 9298167906335885885470) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 85221546967052) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 1107960283043250184) (lf 2007157) (lf 2007157))) (node (node (lf 10537312397) (lf 13087719478) (lf 10537312397) (lf 10537312397)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 972862741730230294) (lf 8523604055) (lf 8523604055)) (node (lf 8523751521) (lf 9076473702282449567758) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 747687703466000420) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 9664004112) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1044953874296242312) (lf 112162400469046) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040911015) (lf 129752774836294) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879765196810) (lf 3449251) (lf 1062957271447371844) (lf 9961448981879765196810)) (node (lf 12282405043) (lf 8855355975473992138780) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 9372081019704308629600) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194343) (lf 8707529810309797806088) (lf 16175194343) (lf 16175194343))) (node (node (lf 954862087049461892) (lf 1134993975838007326) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1405154423445291048) (lf 918833285130780712) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 761939) (lf 1130538755796418572) (lf 761939) (lf 761939)) (node (lf 1135041811574325428) (lf 6124985642184786214924) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302685) (lf 1080976068271767619) (lf 1302685) (lf 1302685)) (node (lf 581699) (lf 131952938975276) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 90170355925028) (lf 15101321433) (lf 15101321433)) (node (lf 3514795) (lf 7231799298206673846292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 9002893894868871446548) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 15033720928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 9371864819434403758126) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 972868789379727398) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3342673) (lf 90165322760228) (lf 1138699)) (node (lf 130304812884133) (lf 9371864802941729341456) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 8855401035659521736776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1130533263338471512) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973581) (lf 107212047712272) (lf 1108015258624950352) (lf 1140973581)) (node (lf 103916265447589) (lf 10603528222) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 85221278613512) (lf 134704738771141) (lf 134704738771141)) (node (lf 925807) (lf 8781388844198808289288) (lf 925807) (lf 925807))) (node (node (lf 963870386419851398) (lf 963877534184423468) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466539) (lf 1144026463994478632) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131)) (node (lf 1144050110474928310) (lf 8560027917512914272268) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 738672806958759958) (lf 1409392645)) (node (lf 100617059360903) (lf 17046683715) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 138001057972280) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 9076843009546522525732) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 86871887822876) (lf 131403384971431) (lf 131403384971431)) (node (lf 15973564558) (lf 9298167931624653324364) (lf 15973564558) (lf 15973564558)) (node (lf 132507057873069) (lf 1108016360619688046) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 1080943082922860560) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8855256897381701435422) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 666609718919331852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175186156) (lf 882780298453483528) (lf 16175186156) (lf 16175186156))) (node (node (lf 1261056277933621256) (lf 11677491246) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2072765) (lf 1144052852273938472) (lf 2072765) (lf 2072765)) (node (lf 15101304989) (lf 1098963531162615828) (lf 15101304989) (lf 15101304989)) (node (lf 2089087) (lf 1098955282677628940) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 972859988790345750) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 7379409277394614468624) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 123157382692916) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1130533261996294212) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3162479) (lf 101160439038008) (lf 112711552966797)) (node (lf 7583686673) (lf 9371729701549977747484) (lf 7583686673) (lf 7583686673)) (node (lf 12396716465226405969936) (lf 123159664394326) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8855504637150434525356) (lf 5534662808028219293704) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190509573) (lf 918841536836894748) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617327796375) (lf 139648580960286) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 972862741059141644) (lf 5973401673) (lf 5973401673)) (node (lf 13724904574675183108148) (lf 1071931485487497224) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302559) (lf 954873077803057219) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 7896125292435443646508) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 1062934734277804054) (lf 1843423) (lf 1843423)) (node (lf 211114689167456) (lf 738668408912248846) (lf 211114689167456) (lf 211114689167456)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 8781397866791225835556) (lf 11208351879)) (node (lf 11611234443) (lf 7527046280379342618640) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 8265105215404137693238) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 134150821412934) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956875) (lf 3416479) (lf 8707836088069808390212) (lf 9731956875)) (node (lf 16308953267) (lf 116558702215196) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 139654889193596) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194287) (lf 6789077433839769534472) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 107213926793256) (lf 5838659603) (lf 5838659603)) (node (lf 499763) (lf 900819985864507432) (lf 499763) (lf 499763)) (node (lf 778315) (lf 747682759824424974) (lf 778315) (lf 778315)) (node (lf 65428660084791) (lf 8559955859918876213260) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1843359) (lf 1135019264605519939) (lf 1843359) (lf 1843359)) (node (lf 1663171) (lf 139649520484396) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 1044925283906158628) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 6125057704176870785044) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 8560027921910960783380) (lf 90117)) (node (lf 123155906789520) (lf 1135023662652096579) (lf 123155906789520) (lf 123155906789520)) (node (lf 97926090784102505085681668) (lf 7527091332868290822190) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843811) (lf 1098968479434702884) (lf 843811) (lf 843811))) (node (node (lf 2751602697) (lf 3375433) (lf 828752496758816804) (lf 2751602697)) (node (lf 1417261) (lf 7822230214356251344912) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 9298167919530025418806) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960348811304) (lf 138003205521488) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11745239183) (lf 3383707) (lf 134148203872326) (lf 11745239183)) (node (lf 31339638464533) (lf 8855446047466539712540) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974708232082422267924) (lf 1130484879457419272) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203773452463) (lf 8559964864919107715080) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 116561319460904) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 954873077803057192) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 137998239318030) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 6051207673089068548108) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1204363) (lf 3359007) (lf 1044916484390387732) (lf 1204363)) (node (lf 810742502000967812) (lf 16107044931) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 9371900848231422787630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3473749) (lf 972867685371740196) (lf 13624270987)) (node (lf 1062952877763674252) (lf 117657408552976) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 131954818023496) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 878297594512916496) (lf 1140957193) (lf 1140957193)) (node (lf 103915996881045) (lf 94568603549726) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 1062934733338279944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194641) (lf 747672309632122888) (lf 7584194641) (lf 7584194641))) (node (node (lf 3825393673) (lf 11543273516) (lf 3825393673) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 14362001448) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389402717) (lf 1130511268542185492) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 7231952416195958210572) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3506473) (lf 9002749780780306956310) (lf 4630814725)) (node (lf 1035923583015338118) (lf 702640709391581200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 8265060178308352278580) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 1130533261190987832) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 3162467) (lf 8560118003799113007142) (lf 95118293049483)) (node (lf 131404458745999) (lf 1008892084880736284) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418185) (lf 138552156323916) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 5534653800828964536328) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 13087408144) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 112160789856286) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 1130493675819008012) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577896691) (lf 9002893888271801679880) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 1144009973803499566) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 828747553654112278) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443678942) (lf 6051198666989325418510) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 8707836062781040951318) (lf 4764803079)) (node (lf 31338833158153) (lf 9371657637358869921808) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502109321) (lf 139650057355316) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1107993270875504708) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3342703) (lf 972885277557702724) (lf 7527046286980775231620)) (node (lf 1369119578441187344) (lf 9371756723147742019612) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 5839167571) (lf 139652339056726) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834670) (lf 6124985639985762959368) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516339626117) (lf 1134992876326379548) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 11543085096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 1062934733606715404) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461493) (lf 8707908112678497615880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 116559775957036) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 1130538756467507222) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 9076536752677232869390) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 286727) (lf 3326223) (lf 9002758786880050085908) (lf 286727)) (node (lf 1368227) (lf 14362001475) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 9371765740242601426990) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1130504672680280102) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499207) (lf 3391821) (lf 882795691616272420) (lf 110510650499207)) (node (lf 7315234829) (lf 7896107262643771342864) (lf 7315234829) (lf 7315234829)) (node (lf 59928820162573) (lf 139650191573046) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 138004547862608) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911367) (lf 3244417) (lf 1062977062656868422) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 131951865233436) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771155) (lf 747682759421771784) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 6125057697579801018376) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 138551552344104) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 13422362664) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 1130531059349127182) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 9076473701182937939980) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597587) (lf 3490079) (lf 9002983966861419020308) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1144046255204073539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 123156980039726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 1130537658029604902) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3424599) (lf 1098968476817162276) (lf 24740957888523)) (node (lf 3154436111) (lf 131951059927056) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097464460) (lf 139651399532616) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 1108013062084804712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389073414974177288) (lf 900827137522073616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002857885867424759972) (lf 95668115193886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1098963530357309448) (lf 1761367) (lf 1761367)) (node (lf 925801) (lf 8781397851398063046664) (lf 925801) (lf 925801))) (node (node (lf 5972860937) (lf 1144021519279570988) (lf 5972860937) (lf 5972860937)) (node (lf 8389107765) (lf 1135030259721961512) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 137998642053140) (lf 6241820701) (lf 6241820701)) (node (lf 8389566525) (lf 7969876222341210996748) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 13221568645) (lf 3244337) (lf 747680006213517334) (lf 13221568645)) (node (lf 31338833174565) (lf 7822122127965194256400) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 116560312827956) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 138001863196740) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3228009) (lf 1044926379995037734) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 6641602571436743295004) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 8855401042256591503444) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057627309) (lf 630578719991365640) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946329107) (lf 711654507528044572) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 9371909846634584522782) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108004270019068054) (lf 1130504670935449612) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577880243) (lf 1044909887320539144) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164980977407000588) (lf 12080144436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309023) (lf 9371756731943835041836) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 137998776188950) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 6051207674188580175886) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 6789149506826970382372) (lf 2617434119)) (node (lf 7046897705) (lf 918813493921382416) (lf 7046897705) (lf 7046897705)) (node (lf 118760746287240) (lf 7822338321638029361206) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577798375) (lf 118757658394694) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 1107993268392083524) (lf 81604190059559036492267526)) (node (lf 1369155862324903952) (lf 109961632350236) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 16309215443) (lf 9372026976508780085344) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 666607517010395144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 810733704834072708) (lf 900827138461597726) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655861) (lf 11677319208) (lf 3825655861) (lf 3825655861)) (node (lf 119311374647496) (lf 1098963530625744908) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513980596) (lf 639588118269378572) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 105014031999119) (lf 954875276826345507) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 123156845821996) (lf 1548473) (lf 1548473)) (node (lf 6510321745) (lf 1130504672546062372) (lf 6510321745) (lf 6510321745)) (node (lf 3326211) (lf 1044913185855504398) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 882786895523250196) (lf 1138821)) (node (lf 29140078370853) (lf 1144031961552699459) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 8265060175009817395246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 137999849930790) (lf 1925351) (lf 1925351))) (node (node (lf 109960357789828) (lf 3178833) (lf 8781532974780047196196) (lf 109960357789828)) (node (lf 130303739125925) (lf 8265060158517142978576) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827885064449117683724) (lf 112163608428616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582792) (lf 138005219033168) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 6420178585566483398790) (lf 702640711203520528) (lf 1062977062656868432) (lf 6420178585566483398790)) (node (lf 101716973740181) (lf 918821190502776862) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 1130511267736879112) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584211049) (lf 7969732104954111623176) (lf 7584211049) (lf 7584211049))) (node (node (lf 963857191810515078) (lf 918828892922937388) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564843) (lf 1080976068271767592) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1130485979774369812) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365750) (lf 738667309400621068) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 9076861015148939018260) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 16913031292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 138550143057966) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1130511270958104632) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3359067) (lf 9076770951952484466724) (lf 42334217707533)) (node (lf 61026049777679) (lf 139647641436176) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845455) (lf 9371900864724097204300) (lf 16040845455) (lf 16040845455)) (node (lf 110016824881924623227781164) (lf 1130537662727225452) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9731940489) (lf 963849490866397200) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 7379517371482252951582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 698136016963354636) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 828737103596027912) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261056275651919880) (lf 1080959579020197934) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1548469) (lf 1144046255204073512) (lf 1548469) (lf 1548469)) (node (lf 15101305045) (lf 1062934734143586324) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054572732) (lf 972854491232206860) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 7969876227838769135638) (lf 11074183301)) (node (lf 2751782921) (lf 711647908646338576) (lf 2751782921) (lf 2751782921)) (node (lf 57729259970569) (lf 8855401024664405458996) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 1044942876092203076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3195245) (lf 882806686732550200) (lf 95118293049477)) (node (lf 7583686701) (lf 7527055294175667142684) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192721) (lf 138552693194836) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 9002641686692668473352) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704491029) (lf 900805692213452828) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 9371954882630858309662) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 137998105100300) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415253) (lf 972852292208951304) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12684861589) (lf 918844280247222307) (lf 12684861589) (lf 12684861589)) (node (lf 8523341855) (lf 8265042159511796252716) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 972859991139221526) (lf 6376054815) (lf 6376054815)) (node (lf 8389533793) (lf 6125057700878335901710) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 7969741127546529169444) (lf 10134560903)) (node (lf 1400875) (lf 1134986279256391696) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9371864823832450269238) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 138004547862598) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879765196806) (lf 3187075) (lf 1098986069003206724) (lf 9961448981879765196806)) (node (lf 12148170899) (lf 112160655638556) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 138554572243056) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 9002677715489687502856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087519248516) (lf 1135014319085289502) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639157) (lf 954862082686615592) (lf 12416639157) (lf 12416639157)) (node (lf 761931) (lf 698140415144149006) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 6789068428839538032652) (lf 2023543) (lf 2023543))) (node (node (lf 15100797085) (lf 1080976073842098252) (lf 15100797085) (lf 15100797085)) (node (lf 614467) (lf 9298239971626505338924) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 137999715713060) (lf 15101305049) (lf 15101305049)) (node (lf 3178761) (lf 675621312663830548) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 81369229738004) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 15033172035) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840311429) (lf 8265096203806836424750) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 1130522264866586662) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3342675) (lf 972867685371658276) (lf 1006739467)) (node (lf 130303739076749) (lf 7896161305839299887120) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 117661166649416) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1130534362850115672) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898509) (lf 774708755769425936) (lf 9076861052532334362712) (lf 44531361898509)) (node (lf 103916265447573) (lf 6641602572536254922782) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 137997836746760) (lf 119311307415701) (lf 119311307415701)) (node (lf 7584211025) (lf 9002749773083725561864) (lf 7584211025) (lf 7584211025))) (node (node (lf 7896026205551422750854) (lf 1080958479508570156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 1080980466318344232) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 8781388846397831544844) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 738672807629848598) (lf 2483134469)) (node (lf 127005875364007) (lf 17047249022) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 100067638165556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1130522266074546232) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 9076861023945032040484) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 774704900767809564) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783528078) (lf 9371954907919625748556) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127639757) (lf 1130538762373087342) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 1080971122617221136) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 100066161770526) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 1130484879725854732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175186152) (lf 882780299124572168) (lf 16175186152) (lf 16175186152))) (node (node (lf 237595) (lf 13087653934) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1130537656821645332) (lf 14832804045) (lf 14832804045)) (node (lf 8523800687) (lf 8707836057283482812428) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1105927) (lf 3178809) (lf 1044917583902015510) (lf 1105927)) (node (lf 57727112241161) (lf 7526983229984559317008) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 9298167918430513791028) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1071964473856475204) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 3244399) (lf 1044936275599687736) (lf 6346382602072256233604)) (node (lf 3020234769) (lf 7527082315773431414812) (lf 3020234769) (lf 3020234769)) (node (lf 12396716473473078755344) (lf 9298167937122211463254) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 9298240007368015970476) (lf 6051171642093026263048) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801187861) (lf 954848888547205148) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418967) (lf 900814488306286632) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 972854493581082636) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1098953083654373384) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551816850382935736334) (lf 963880277192015907) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2089151) (lf 8265060173910305767468) (lf 2089151) (lf 2089151)) (node (lf 17114603743) (lf 1130533258909286422) (lf 17114603743) (lf 17114603743)) (node (lf 211114554949728) (lf 738668409583337486) (lf 211114554949728) (lf 211114554949728)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 9002758795676143108132) (lf 11208417415)) (node (lf 15772000427) (lf 8855211853688846254096) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 8855401025763917086774) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 138005084799046) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387271) (lf 3441021) (lf 9076861041537218084932) (lf 96216999387271)) (node (lf 16308920467) (lf 9298113862040845713436) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 698134917183275016) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718443) (lf 7231799291609604079624) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 109955994943523) (lf 3691241495) (lf 3691241495)) (node (lf 499755) (lf 918834384642424872) (lf 499755) (lf 499755)) (node (lf 680011) (lf 828747553117241358) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 8707529812508821061644) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286289) (lf 1135019269370642508) (lf 1286289) (lf 1286289)) (node (lf 1728707) (lf 9372080991117006307372) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 1130531060825522212) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 6789140490831622602772) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 9002749779680795328532) (lf 286725)) (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8264961095818015064110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 1130537657895387172) (lf 942187) (lf 942187))) (node (node (lf 4899086345) (lf 3408201) (lf 7969822192339821985828) (lf 4899086345)) (node (lf 3020251173) (lf 98965710602256) (lf 3020251173) (lf 3020251173)) (node (lf 42336231399437) (lf 9371954895824997842998) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960214593576) (lf 127553751547984) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 96217938911371) (lf 3408255) (lf 135247849717830) (lf 96217938911371)) (node (lf 64325255864357) (lf 123155772080156) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726246480931749908) (lf 698140414741495816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911023) (lf 8707538817509052563464) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 131954482479144) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 963880277192015912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 85221681266702) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 6789077436038792790028) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335435) (lf 3408159) (lf 1062930883168305172) (lf 1335435)) (node (lf 1026919682631049378) (lf 16107724912) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 8855401021365870575662) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 1071947981182058534) (lf 1597603) (lf 1597603))) (node (node (lf 13624500363) (lf 3539285) (lf 1044925280483409956) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 8855446040869469945872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 9298239987019668127816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930667) (lf 1130534363923857512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361882121) (lf 810727102260609040) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460757) (lf 7895990176750040891422) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 1130533257969762312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 925805) (lf 747672310303211528) (lf 925805) (lf 925805))) (node (node (lf 5972877321) (lf 13087637548) (lf 5972877321) (lf 5972877321)) (node (lf 1548349) (lf 1144031961552699432) (lf 1548349) (lf 1548349)) (node (lf 6510321693) (lf 85222083837972) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 828739302619283468) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 9076536757075279380502) (lf 9463472261)) (node (lf 1035927981061849222) (lf 6420169578360718196752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 112162266251316) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1071957876786708536) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 3195235) (lf 8707691956389057855526) (lf 112710479093899)) (node (lf 855780147877691534) (lf 1080949679992406044) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388905489) (lf 139651667968076) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 6789032397843495747592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161436819) (lf 1134986279256612880) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 116558836432926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 747682759690207244) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 9076680864566774104072) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 1144009971319988270) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 8264952087519248678956) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 882790749182656534) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443678910) (lf 6789068429939049660430) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 9076770944255903072278) (lf 1543626759)) (node (lf 57728185999397) (lf 774698303698042896) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 9372080995515052818484) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1130538759554515012) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980976582788) (lf 3482023) (lf 1044942872669372484) (lf 7527046286980976582788)) (node (lf 1369155862459154472) (lf 8264961085922410414108) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 102158438002440724053245970) (lf 9372081014206750490710) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13503521126143666995246) (lf 6789068426640514777096) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670533) (lf 1135014318951071772) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 819750793317302312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 1130533258238197772) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664330421) (lf 9003074032256896827400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546511) (lf 1135017065582231619) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 8265105209906579554348) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 747687708499165220) (lf 1826975) (lf 1826975)) (node (lf 3227907) (lf 6789149494732342476814) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548871) (lf 3457297) (lf 7231952420594004721684) (lf 548871)) (node (lf 1400995) (lf 14362894422) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 7822320302841473335342) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 882796796832153638) (lf 1990885) (lf 1990885))) (node (node (lf 110510650499205) (lf 3440973) (lf 882795692287361060) (lf 110510650499205)) (node (lf 59926403915789) (lf 8855337954478412857360) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9372080996614564446262) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582820) (lf 138004682096720) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10671480967) (lf 3277185) (lf 1108015258624950342) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 138548935098396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 1130494775062216712) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 6789140484234552836104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 810742501865848876) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 1135017065582231592) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1062934733740933134) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 6125057699778824273932) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 9076770943156391444500) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1144046259834699888) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 9298167915131978907694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1107976778201088038) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143932939) (lf 3473751) (lf 1107975676206120996) (lf 42333143932939)) (node (lf 7449468967) (lf 9298239956233342550032) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 9372081006510169096264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1130538761970434152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724190736521) (lf 918813493921603600) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 9297942726354516951070) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1130537656016338952) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584161873) (lf 9002758780282980319240) (lf 7584161873) (lf 7584161873))) (node (node (lf 5973155861) (lf 900827139535339566) (lf 5973155861) (lf 5973155861)) (node (lf 4094009373) (lf 1144037459110920232) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 972862741596012564) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 76971183226892) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 9076545764274534137878) (lf 10000375941)) (node (lf 22542605918217) (lf 8264843985735028801552) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 9298113875234985246772) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 107762542051396) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3260777) (lf 8560262118987189125158) (lf 95118293082253)) (node (lf 1071961176664227982) (lf 7527046286976412385308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 117661971955796) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 7969624018563054534664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941843) (lf 774708756574732316) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091751) (lf 8855446048566051340318) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621101206) (lf 882790748511567884) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16309182643) (lf 1062924286098456584) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606868) (lf 13087703092) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341879) (lf 100067101294636) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 85222218137622) (lf 8523620447) (lf 8523620447)) (node (lf 8523849841) (lf 675618014800035854) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 7231871364596804927524) (lf 4764917767)) (node (lf 7046766601) (lf 963849490866176016) (lf 7046766601) (lf 7046766601)) (node (lf 127556839309448) (lf 7896125297933001785398) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638257831) (lf 127553751547974) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961376916589078724614) (lf 3277175) (lf 972885277557784644) (lf 9961376916589078724614)) (node (lf 1466419) (lf 7822338307344378200092) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 7969660047360073564168) (lf 16175194347) (lf 16175194347))) (node (node (lf 954848892909928580) (lf 10603749406) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 1135002771930857512) (lf 3825655849) (lf 3825655849)) (node (lf 123159866687688) (lf 1130537656284774412) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513849524) (lf 5534689831825006821388) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8191210140077751713934) (lf 954875276826345539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12752224440) (lf 9298167914032467279916) (lf 12752224440) (lf 12752224440)) (node (lf 6510288977) (lf 882795697320525860) (lf 6510288977) (lf 6510288977)) (node (lf 3350935) (lf 1062927584633421838) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 882786896194338836) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 1080987066810892384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907571875973) (lf 112161863598126) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 91269867634726) (lf 1990887) (lf 1990887))) (node (node (lf 109960827576454) (lf 3211601) (lf 9002893903664964468772) (lf 109960827576454)) (node (lf 130303739125901) (lf 8855355968876922372112) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 9371864833728054919240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033566408) (lf 1130531064315183192) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1187857) (lf 878287698908119056) (lf 1071984262045827152) (lf 1187857)) (node (lf 134702591025331) (lf 1008893184392364062) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007239381) (lf 85221278531592) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856913489) (lf 8560027915313891016712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386419851410) (lf 918828887084392492) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564827) (lf 13690830888) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 738675560972320788) (lf 1728667) (lf 1728667)) (node (lf 1144050111280234678) (lf 738667310071709708) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 6125057705276382412822) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 17046683683) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 139649654702126) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 101165472202808) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932933) (lf 3391835) (lf 8781695104366632828964) (lf 42333143932933)) (node (lf 91277957943849737030778894) (lf 9372080975723843518480) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15973728458) (lf 117661435084876) (lf 15973728458) (lf 15973728458)) (node (lf 139104396091627) (lf 1108015261108060268) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79724123619464) (lf 963877532305375248) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 7527091324072197799966) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1130481581190922252) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 8560117987306438590472) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261056277933637652) (lf 1080959575597277230) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1548461) (lf 16912449576) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 1130533258775068692) (lf 15101305037) (lf 15101305037)) (node (lf 1139548160517701820) (lf 1044912086343876620) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 9076680872263355498518) (lf 13221666949)) (node (lf 7046766631) (lf 6346391609265000529936) (lf 7046766631) (lf 7046766631)) (node (lf 57730333810761) (lf 117659824472116) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3244397) (lf 882806687403638840) (lf 112710479093893)) (node (lf 3154452497) (lf 8264925057125391384604) (lf 3154452497) (lf 3154452497)) (node (lf 12396716473473078755400) (lf 139652204838996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368016167116) (lf 9076428662987640897544) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3556941829) (lf 900827138327379996) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669479) (lf 131951999451166) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 85221547048972) (lf 5973401685) (lf 5973401685)) (node (lf 68727329169461) (lf 1044909887320621064) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832345237) (lf 918844280247222339) (lf 14832345237) (lf 14832345237)) (node (lf 1564855) (lf 109962706092076) (lf 1564855) (lf 1564855)) (node (lf 8523603999) (lf 1044920335768289302) (lf 8523603999) (lf 8523603999)) (node (lf 211114689265776) (lf 6789140487533087719438) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 3154485291) (lf 6420241635954756255760) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 8265096208204882935862) (lf 1679563) (lf 1679563)) (node (lf 1108016365787996326) (lf 130852286480454) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 87420906365067) (lf 3219847) (lf 1107993268392165444) (lf 87420906365067)) (node (lf 16308936883) (lf 8265096193911231774748) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 139654083887216) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114734831) (lf 9076464691784659927048) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 1237015) (lf 1237015)) (node (lf 12416630964) (lf 1008905279020367912) (lf 12416630964) (lf 12416630964)) (node (lf 1007709) (lf 738675560569667598) (lf 1007709) (lf 1007709)) (node (lf 69826975260759) (lf 666609716033650700) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302673) (lf 13690830915) (lf 1302673) (lf 1302673)) (node (lf 680003) (lf 9372026947921477763116) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 90170356006948) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211529) (lf 675621313334919188) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1044916484390305812) (lf 1204359)) (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 8855392014166615818286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1044926383417786406) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3375445) (lf 1044925280483328036) (lf 9597722763)) (node (lf 846771849111306380) (lf 8855391997673941401616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 123158724870216) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1130537661385048152) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973577) (lf 774698305241579536) (lf 9076861061328427384936) (lf 1140973577)) (node (lf 101716973625493) (lf 7822194193255813709854) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 972862740790706184) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194665) (lf 9076536749378697986056) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675913) (lf 1080958476085649452) (lf 1543675913) (lf 1543675913)) (node (lf 2056371) (lf 14227767336) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 828747553519894548) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 9002749775282748817420) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3227943) (lf 7969732112650693017622) (lf 4630618117)) (node (lf 127005338427527) (lf 1144052852273938499) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852103) (lf 7527172400960118521908) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 1044936279022436408) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3408225) (lf 9076870031144286797860) (lf 86321394720907)) (node (lf 105015105872015) (lf 810733698323644444) (lf 105015105872015) (lf 105015105872015)) (node (lf 15973728398) (lf 131955086458956) (lf 15973728398) (lf 15973728398)) (node (lf 139104127639725) (lf 1130538762775740532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013707411) (lf 9663963152) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 698140415009931276) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175169768) (lf 7969876220142187741192) (lf 16175169768) (lf 16175169768))) (node (node (lf 253979) (lf 1135002774548742190) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 8264925065921484406828) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1130538756333289492) (lf 16980353237) (lf 16980353237)) (node (lf 8523800639) (lf 9076770938758344933388) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 1062931982679932950) (lf 1006706695)) (node (lf 3825541157) (lf 7895918111459421437968) (lf 3825541157) (lf 3825541157)) (node (lf 99135164195684672269221896) (lf 9371954894725486215220) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 1130534361507938372) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 3260783) (lf 1062950674377605176) (lf 7526974222789667537028)) (node (lf 7583670313) (lf 8264952078723155656732) (lf 7583670313) (lf 7583670313)) (node (lf 12396716473473078722576) (lf 9371954913417183887446) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9298226494919463764140) (lf 6124958618387998687240) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 1080949679992627228) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 918828887084204072) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 1130522263121756172) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 1107960283043332104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960965571011592206) (lf 1080973869248479299) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 8855355984270085161004) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 1071941933532561430) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 7969732108252646506510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 747680011046158471) (lf 3260743) (lf 9076545771971115532324) (lf 747680011046158471)) (node (lf 11745452171) (lf 94567664025616) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 117659958689846) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040680) (lf 135250333057094) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731956871) (lf 3506557) (lf 118753162035270) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 9371900838335818137628) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 1130480481410842632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485231) (lf 675614715594063880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838725143) (lf 109964249595944) (lf 5838725143) (lf 5838725143)) (node (lf 1007677) (lf 1008906378532012072) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 882790748645785614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386390102) (lf 8781316788803793485836) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 15100780689) (lf 1144026463994478659) (lf 15100780689) (lf 15100780689)) (node (lf 1613893) (lf 8855247898978539700270) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 1062939682415673380) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 7231862348601457147924) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 9076536755975767752724) (lf 548869)) (node (lf 319523) (lf 1144030862041055299) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8855256906177794457646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1107975678689460260) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 4899282953) (lf 3457353) (lf 8560118002699601379364) (lf 4899282953)) (node (lf 3020201997) (lf 100065222246416) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162629) (lf 131953610063926) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 138004279394384) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480971) (lf 3506559) (lf 1044953867785797702) (lf 10671480971)) (node (lf 64325255864341) (lf 9298167905236374257692) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 738675560167014408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718383) (lf 8781325793804024987656) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 1335336) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 1008916274136809512) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 137998239399950) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 675616915288408076) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1597579) (lf 3440927) (lf 1098959680724140052) (lf 1597579)) (node (lf 1026915284114751620) (lf 1135039055815114819) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655336967) (lf 117659421818926) (lf 47833655336967) (lf 47833655336967)) (node (lf 8929278100447367282850) (lf 1130534359494672422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 1062939679261327396) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 123154966773776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 990904631520952460) (lf 9372026963314640552008) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478797) (lf 1099005862830047336) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5435957261) (lf 819734301515366416) (lf 5435957261) (lf 5435957261)) (node (lf 134702322458773) (lf 8264925058224903012382) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1071941932593037320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194641) (lf 7969741112153366380552) (lf 7584194641) (lf 7584194641))) (node (node (lf 5973155863) (lf 1135014320024813612) (lf 5973155863) (lf 5973155863)) (node (lf 4094074925) (lf 1080987063388209192) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 137998641971220) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 8707691942095406694412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 6789149499130388987926) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 6641530507245635469328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 8265096207105371308084) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 1130537659237564472) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3178857) (lf 8781478932684030279718) (lf 112711552835723)) (node (lf 1071961176664260774) (lf 10469310492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 9372081008709192351820) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091597) (lf 7231754255613330292744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 8855401012569777553438) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568621101266) (lf 1130494775330652172) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662515) (lf 74772159971336) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 918833285130903604) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 9298167940976408625308) (lf 1130511268676403222) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443547838) (lf 666610815545278478) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9076843001849941131286) (lf 2617368583)) (node (lf 57727112224777) (lf 783705503087001616) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906121) (lf 7896107283534492270646) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 10402529350) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3195253) (lf 1062957271447289924) (lf 1171471)) (node (lf 11216124825265393434640) (lf 100066027552796) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14430150867) (lf 131956428636256) (lf 14430150867) (lf 14430150867)) (node (lf 13503584177088541573166) (lf 7231790284410349322248) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 117110136348821) (lf 1144000075715338268) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 900815587817930792) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 1071941932861472780) (lf 123709622493385) (lf 123709622493385)) (node (lf 134705544077493) (lf 9076861008551869251592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14966579351) (lf 1144024264971190339) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 117659287601196) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 1130494776941264932) (lf 17114587295) (lf 17114587295)) (node (lf 3293443) (lf 78070694854670) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 828743699994705940) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 1135024762163740739) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 8265042160611307880494) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1130511269750145062) (lf 1876163) (lf 1876163))) (node (node (lf 79174032212100) (lf 3457357) (lf 7969876235535350530084) (lf 79174032212100)) (node (lf 90673421238057828838834188) (lf 109960827043856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 134150821412944) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222791) (lf 3342721) (lf 1044953867785797712) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 139648446742556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 117112149942421) (lf 1130504670667014152) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 738665110377365512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145159) (lf 900814488306475052) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 1144024264971190312) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1071941932995690510) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 6789140486433576091660) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3178789) (lf 9003056024455457079316) (lf 1089541)) (node (lf 30239724216359) (lf 16912769148) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 9371954891426951331886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130538757541249062) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3490135) (lf 8560262117887677497380) (lf 24740957921293)) (node (lf 7449468943) (lf 9372026932528314974224) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472097415308) (lf 116561923440716) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792233005) (lf 1130534364192292972) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956877) (lf 918841536031588368) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 8264952079822667284510) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1107970729612066824) (lf 48934106488855) (lf 48934106488855)) (node (lf 925777) (lf 7231952413996934955016) (lf 925777) (lf 925777))) (node (node (lf 5973155849) (lf 954870335063883822) (lf 5973155849) (lf 5973155849)) (node (lf 8389107757) (lf 16107044904) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1044920335634071572) (lf 6241755165) (lf 6241755165)) (node (lf 1139548161054703836) (lf 972854491232124940) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 828744800177422358) (lf 11074117765)) (node (lf 57727112241189) (lf 8855139796094808195088) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 9371900851529957670964) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 138001863278660) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479126669) (lf 3309929) (lf 9003056034351061729318) (lf 112710479126669)) (node (lf 3154485289) (lf 8855211860285916020764) (lf 3154485289) (lf 3154485289)) (node (lf 53331750363153) (lf 123159530176596) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127590573) (lf 8559919828922833928200) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190509587) (lf 878296495806578716) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 123155906297886) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 1130511268005314572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 1098953083654291464) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606860) (lf 12214362166) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 137998776270870) (lf 6510338079) (lf 6510338079)) (node (lf 8523849825) (lf 8781325797102559870990) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 747687702794911780) (lf 4765048839)) (node (lf 57728185999369) (lf 1080943082922639376) (lf 57728185999369) (lf 57728185999369)) (node (lf 127557845983368) (lf 8265060179407863906358) (lf 127557845983368) (lf 127557845983368)) (node (lf 16577847527) (lf 138004279394374) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448974183116652550) (lf 3309943) (lf 1044942872669454404) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 8265060165114212745244) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 139653010145376) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 8559955857719852957704) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519248530) (lf 13087522846) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825639465) (lf 900818886352863272) (lf 3825639465) (lf 3825639465)) (node (lf 123159866671304) (lf 1107970729880502284) (lf 123159866671304) (lf 123159866671304)) (node (lf 1103514964915290292) (lf 6051198665889813790732) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671595665) (lf 1080976068271767587) (lf 10671595665) (lf 10671595665)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1130511269615927332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 9076861011850404134926) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 7969876226739257507860) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1080987068958376032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 9298077843139431333934) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 137999850012710) (lf 1892547) (lf 1892547))) (node (node (lf 109960827576452) (lf 3244369) (lf 9076680879959936892964) (lf 109960827576452)) (node (lf 103915460010125) (lf 112159850332176) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939107644646129676) (lf 116561655005256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 1062968269717995608) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 711647910458277904) (lf 1071986461069115472) (lf 9346855575561)) (node (lf 134702322573477) (lf 1080950779504033822) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510599237781) (lf 137997836664840) (lf 121510599237781) (lf 121510599237781)) (node (lf 7584211049) (lf 8707601867903835865096) (lf 7584211049) (lf 7584211049))) (node (node (lf 963870385950048390) (lf 918841537910636588) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056383) (lf 1135019264605519912) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 1130493676355878932) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 7969732107153134878732) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 7231862349700968775702) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 17046986878) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 9372080992216517935150) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 138001057890360) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217805837) (lf 3539291) (lf 9003056033251550101540) (lf 42334217805837)) (node (lf 96218744414351) (lf 8264852999531353325596) (lf 96218744414351) (lf 96218744414351)) (node (lf 14899822734) (lf 123158993305676) (lf 14899822734) (lf 14899822734)) (node (lf 132507057873101) (lf 1130538762238869612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1204243) (lf 1080953530431176720) (lf 1204243) (lf 1204243)) (node (lf 65424767508531) (lf 8264961087021922041886) (lf 65424767508531) (lf 65424767508531)) (node (lf 103366625961301253300994070) (lf 698139315498287116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 8707691939896383438856) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261056277933637640) (lf 11678277678) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548445) (lf 17046683688) (lf 1548445) (lf 1548445)) (node (lf 16980386013) (lf 1071941933398343700) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 1062926485121794060) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 1107967979624644630) (lf 13221798021)) (node (lf 31338833174537) (lf 6715326490739862650896) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 8855446060660679245876) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 1062957274601717828) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3309933) (lf 8707746009480191049784) (lf 112711552835717)) (node (lf 7583686697) (lf 95667980976156) (lf 7583686697) (lf 7583686697)) (node (lf 12396644407632368042000) (lf 8855446079352376918102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007368016167084) (lf 5460875831733246869512) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704687637) (lf 918820090991370268) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669463) (lf 138549069316126) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 137998105182220) (lf 6510288983) (lf 6510288983)) (node (lf 13724936101522781798452) (lf 1062924286098538504) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8117414155484147122316) (lf 918844288233209928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 7822338316140471222316) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 1130531059885998102) (lf 15101321431) (lf 15101321431)) (node (lf 1729451534465237088) (lf 7231862345302922264590) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 8707610890496253411364) (lf 10134610055)) (node (lf 11745468587) (lf 7379472327789397770256) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 116560447045686) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 138004682096710) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 3391869) (lf 8560262135479863541828) (lf 96216999387275)) (node (lf 12282388627) (lf 8855392004271011168284) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 9372081028500401651824) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 6124994647185017716744) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080563219) (lf 94568939094056) (lf 2080563219) (lf 2080563219)) (node (lf 516157) (lf 12080021544) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1130493675953225742) (lf 778323) (lf 778323)) (node (lf 69826975260727) (lf 7969660049559096819724) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15100797073) (lf 13691805772) (lf 15100797073) (lf 15100797073)) (node (lf 1614019) (lf 138550008840236) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 137999715794980) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 8559964871516177481748) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1098959680724058132) (lf 1335431)) (node (lf 125906229502117) (lf 1135030264486920288) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 116559910174766) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1130531060959739942) (lf 1925283) (lf 1925283))) (node (node (lf 13624254603) (lf 3391829) (lf 1062939679261245476) (lf 13624254603)) (node (lf 1062952877763674276) (lf 116557896908816) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 9298167929425630068808) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898505) (lf 878296495001272336) (lf 9076870070726705397868) (lf 44531361898505)) (node (lf 134702591025317) (lf 7895981169550786134046) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206549) (lf 1044920334828765192) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722695761) (lf 6789149491433807593480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825393685) (lf 1080971124496269356) (lf 3825393685) (lf 3825393685)) (node (lf 1400987) (lf 1135023662652096552) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 1130504671472320532) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 9076536751577721241612) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 8560027923010472411158) (lf 2483200005)) (node (lf 819750800901554310) (lf 1144052856904466556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 109963242962996) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 1130531062167699512) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3440993) (lf 7231952430489609371686) (lf 95117487743115)) (node (lf 131404458746023) (lf 918820090991149084) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783528078) (lf 9298239989218691383372) (lf 130856783528078) (lf 130856783528078)) (node (lf 130307900154029) (lf 5239505895649074839560) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 10939924496) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 109961766567966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 1130485979237498892) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 8560172030501967134728) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286299) (lf 1135002771931029550) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 95669054717996) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 738675561106538518) (lf 14832803997) (lf 14832803997)) (node (lf 115457101795695841518534718) (lf 9076861010750892507148) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1107967979624726550) (lf 1543577607)) (node (lf 2751766537) (lf 86871082516496) (lf 2751766537) (lf 2751766537)) (node (lf 99135754527527676485861384) (lf 131953475846196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 1098986071620747332) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 9076861034940148318264) (lf 7527046280383705464964)) (node (lf 7583670289) (lf 98966515908636) (lf 7583670289) (lf 7583670289)) (node (lf 101553901350691461164236816) (lf 131955757547606) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9298240007367613317292) (lf 639585919246123016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525670547) (lf 10469531676) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 963864884028997672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 1044920335097200652) (lf 6510288969) (lf 6510288969)) (node (lf 134706483601589) (lf 8560262102494514708488) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399830) (lf 1080973874818842696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 112161729380396) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1098963531296833558) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 8560027918612425900046) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3293511) (lf 7231952429390097743908) (lf 1122313)) (node (lf 15772016811) (lf 8855220860888101011472) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 8855446061760190873654) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 138005219033158) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938927759) (lf 3539325) (lf 127550328799302) (lf 96217938927759)) (node (lf 1482805) (lf 8855401011470265925660) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 698136016694919176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040943791) (lf 675614716265152520) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 112155286634531) (lf 5838921751) (lf 5838921751)) (node (lf 516147) (lf 12214255656) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130511268139532302) (lf 1827037) (lf 1827037)) (node (lf 13798700558169410289718) (lf 9002677717688710758412) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1843357) (lf 14227767363) (lf 1843357) (lf 1843357)) (node (lf 46734412161093) (lf 98967723868206) (lf 46734412161093) (lf 46734412161093)) (node (lf 827427) (lf 1130533259848810532) (lf 827427) (lf 827427)) (node (lf 3195149) (lf 738671707447132180) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p37550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81c3338235085e0cd42958796a53f428c94c929b21464a7c838850f14e20d5c0d581f522fe4002287d0990cce081c8518063215a4a5443f8877117223cc41f87f3046a022419a833d035600bc01b92612076400484681d1027645fc8e8819703ce143c2a352a38ff64a86433888124294a7e851866d25324a768d5929b834a40ea94cd0a3035e420a94bc1d1009a474294ac3f10cc614b4217529383a24a46008801d0a3605b2947c407251b456c43c528ba15613ec800528990ce2202943c011003a14741908170a50b22e441f5283851a21aa940c61b0e1114fe2a1853f0b3549fe0038680a4fb1a0493dd213000f4784463400580f641c484c866700ee3f6c0018001000a001c1559251046607644208867110210bc295852d032a49e61ab90aca4ef0ab4119527587de18e427a8406a4e71fec938c8671102484a937c1d30ed910ae1f8842aa4db1e4c37e86268a9b045408e8fdb244e0adc91f84a3076a0a7a2a5c54b0b121532935c7430c9a189a934c64d0a3247b2898c3f72261499e02f8037080a022423f819d022a047409190011fb6498c7ca5265809a498e0e89226a4c300d40188f94a4bf198c299842ea4bb079c91c485d8cb21dec3e6868310ba0dc292dc8b90ff1496603980928f3301140968798a4af1904348525580ca026c0075253840e0cec12c823523f61a0a928c207055608cc075924f907a49364758806a49700540088190a49300440c9433388ce025a197c33307120cba923c5dd0a8d45be1f2916e833316142bf83e10f8d06560cc801d03294916104804f04451dc623a84b68edb04ec0b546df8ee218343b646db8dbe182c36d484591ca2112051c4bd096a028c08952438cb61a02920c877242948fe04e80da86a30d441a583a2a47b0f741af523b8c4600b291cc13b032548de30492358c161c22468c86711a10a3647988772425085e102803b051a085a919c13b02e148c604e81128f33027406f47958f2a18543cc522f87ae45d2916c3f70b6616d4212485791e2215a915c29f054e09e406e522986ae1522913c09d01b948960e281bf01b9488e274874ea44321e490fc8f511cd487610682790059486e03191f4a4330cec11a5217803e189a90ac66724270fc4216521187e201bc217520f85e20e8a906c05502d9482e10586710c4d482646187f2a40f176425b52058ce201d41214831811220c4901c8f50fe94806465884b91d6212a8ffc67f23fb08cc8fdc8c3118d47e64798848a3ef478444951f587e210b4044887711e61fca8f9c459087e345a8f8c27705890c0e72383031b7523ee47d88a191e222828f7c113096d47b61fb84630096108a8f5c4610d1547a6334868ca3cf0fbc20251e587e210a28f1c82f23c323cc43b51df8b0e166425351dd840a085a3a2c7a30e89476e18a83a2a3b30fbc317844b0809475e13b83a28e8b1d142cd51d584ee028408951d38eca1eca8e8c13b02d903962f383e70f910386070801301c9473e2dd840b094d47363d085df0f1a1f1a8e5d14f06aa0b328e4c1bd079605ec0ef51c78ec21d6c31347b58f420f6c2ed87c70cde0ee42db87b50d3246ea24cc5db2389124e2498573093147163d083db0f9114e629c91c38fde209a8e0cce7237f1f3467751bd8b821ed28ddc79f0f661ed43a186470c4d05be0b7801502e546e610480490c9e0c7c1144097812e004404a51b780e602528dac055083d46ce00787e38fc61f828d8c8bf102723c440951af87ca1f2a8d6c643083946ae1058353048946a638b86570d05469e3188216a34b0f848a7518b81420adc089400d801a00048c551a385f20e8a8d0c5bb0955467e1788360a33707948cd8112a33b01542908170a337008c0c9519991e6231a8cbd12515e602cc56848cd8276065a3e5c7a10f95217646688df10b936461fb820900ae00b2474c5bb0b35236647988d88fd31fa44744d8f9b22363c2cd5195a31a23228c9c65100ae10828c8c8b910e5463e0f281910046044a8c6c8f5106120de3a187968fdb1fb441b40a7838a029a8c5c62f0d0245342034acf816202cc56751898b6a45e623a84a697e71f443e78bf2904745e441151878f421f228c2c6730489460e383917ca30305040c8517f827606428bec475097545ee08882caa2f3240c45d415f82ca057c016517787461d2c3cb517584ee0b2a8b9c5bb0a4945c61b383eca2df1e842f187070f9145b636584a8a2d721bc8b4c8eb1001235647588d4a2cf1d0c3b45165a2ca33a43658beca2cb1b1c3698be8a2c716d4253516191d6242a8afc5b7077e45763cf87b4a2b723d4436515991aa23ac43751579176229e48188a6915f206445e48ab918222ba3f7c7ef1155455643988b91069454e1da9140a2a32144478881aa29f1e843e2514d90da23d4464514b90a223c447d514984ee0b1a34ac5110b351a4e34986090d29451e3f888fca28b19bc3c95143841a083c1d1514184ee0a8a89fc38b058d206647c8818a27b0fe41fd859aa277138c29c5139862244d289bc2f1226b09dc1dd83a2a26706ec2d881cca2631934211512f905e230e47988388fbf1f7c4618606908f2394423512d827600b2895c4e70a4d23de47c88f6a253240c411482b918220aa480c9031201449e30388c711e6230a3f8c7f1103d44968928bdf016229f2892c0af016e2a5a891c47b0969) (ReplayFast.packedGroup 6 0x91a945c5ff0bee1b8e19c82348c670fdc028928a894321fc371877e83d307a484c42bd8a361474319908c83d304740918fdb1f2a07a485181af035606948419001207601340e881e50eda0dcc8bf41e982463e5408e8fdb010607a408a8df71bea4b248419299215a1284838820b0cda090c12282bd056e0d1c1f583a2a53318a46fb8df52532423431c90ab0e864b44800819d2076079496cc54506ae0652968c3210a3a1dba964c1a3035240ec80081e5009a074409d91d10326158410152bb86360c4c1d15219a52a18141039218a5631a5c358529d83a2037294dc52b0f2907a604181e921311536365873883d307a42a69070a4cf0fc419e925f25721816942887e8a9b499c85684a1840e198c0318115023a3f6c958887f117220fc95c8233066a0cf4154918f207507a693390ad0416018c08a8df71bea04740918fdb1f2a0274958887911ea21b494d802f006e00cc846900107ee18140e8802d0942127409f859b03d21534918529b8cda0fc494e866d041637dc6fa929b210646ac81d8243048a06741ee82b7068e40041d1804d03a24abc18d8172a563198c9095267a4ce4262945c4a30841499e958907124ce4a2a958c66b04164ac408e8fdb257e068c81d835d0a8a4aea960c4a1093a166a95dc1e503294a2e8518115023a048c7ed928b1f294a862ee859aa4cf4ab433383f100c2081c08a811d0246499c7ed8f9521064a8495c823306720aa481d81e524614a8641d88f510da4a6e0d181a92076400409d804d03a24abc0b6528b8cce0184103928b055208cc9508840a51748c40f2929aa4cf048c7ca811d1fb6199c03082070cd604546fb8df5255a4a6484692a5106e08cc154921510ee23cc3f99266906f048c7ca83f11076210447a886710da22042028407085e11fc2958605106e4a2a95ac4fb2155499e1f88061231e40ec90a819d10f2400447a804d10da499a952c3f100c20cd41ab92b9207620ec41c88f511e621b43f99267033a0134800529987ee190c23080510842108c250849d0a12166c2a092718be215b2931d2bb2105498632f92128c0b013408a811d24c63f6a171c1d1009a0372123d0a5048e0b8c30292d091c308dc3e4d2711081181617186290cda1a441349083235640ec3e4908d0c6a429c30290988f931184965478180c20cec11a883911e61fcc3e480888c6718e485545fd80c64a52287c74707450b8e2fb909905c619b43359071256a143a171d0990bfa1e04319850f20e20b8c94c48c58bee486a3c0d09900c617f431485ff0bee18cc3c090710d1a1c2c39890a9055a2126119883911e62124174478184164afc95846338bee4ad22fed0a70c6a42341fb8633215618a46fa90990bfa1854336866b20e2143c23085192556108c8d687690ede400402885c1077e075c5758153192d17f603190a70c6a423431990ab0bfa17dc3c090a311c21fec4338881252a42b43a188c491c302240d781a5035600bc9309083207640040e883210ed923162fe85f70ff61fe443388b9110220fc21792a50a5614bc96090708f03018c95684610a3202243fd8867110210bc295856a848f429412392c92132181433692d08c0f23d446286068dc722e44774605a5b242b4331806307e218fc346870b0e6242a43dd826904a6420c83891ab04160914121903b066a0aa492f853310fe22e447088ef0dc618143c052d98cd609a4129908320e20d5496bc20b04891fa63f48872a53b428c0d7929ca5ab190c34852d38f762aca919c05524654b2684c90a704d2420c96492d184a641c2967c52106421dba966c87924294b2603183f1041619b48d58245048640ec1aa834d215a497c43c88f510da4b24965c1a521454b261f892ad033a400495792c9211a190c95552c99bee37d4202847f091a3e5402681d102e605b489b802301c50b8e856863f1bee082c122868d069a1cc417152c5840e018490cc66524314b0e34c86d8a563420c94fc355048947ae1f78037080d091e852824720e242648f59083258e00cc95690012146143c94f81a5207645fc0fa8a70a53f0d5c94d51eba1324b1c3e4d2ad257d1f162958335032d091e852866d04164a7c31f8df7048e420c122868d06aa0d3439890ad05c71f1485487bb176d091e95f90a50cda082c94f909900c60fc431f92ad01121fd43fc88f5117221b442692c3066a091c15492c523d64234202847f25620aa419a8df725921e5c3c9854107ca1f2434c82e2a593186c171c6d905060b8a962c70b05d14b0e84c8063255a02243fa88f510da0fc495892ad0cda082c31f8df72586091c4e88c6908c2423420392c9215613ec80081a3258a40ea964c7430f2e1e4c936854107ca1f22955c3f725554b1e333921aa58b151446652c386ba4aea960c79706ba40ea94ed29d21054afe0d790a2a57b206441252a384fe0e8a901d20310d94a7e85390a521324a7c95190a4a577068c81d52ab80aa4aaa95cc2070cce08d295bc66d23554a8e95692a3256342b4331921aa55f13cc28d840721194a8e951907100c64ab404487f911722134958903b255e0d540d19082a56b4ab490d52b391f222f42f752af8cda082c95752b18cda082c1ae92af848e0aa439282e8a547018c95692a301114ab6017803700664004846851b07ee190c955c46108454aa60f28fdaa54f0aac11952a587e2)) (q (ReplayFast.packedGroup 6 0x4abe1458635091a4ac2956c11525e60cd497c4873840e0fc40368139067a08dc41d88f50fc2495497044a1800a10cc85286930e161a4492b86290c7e42ac853828b091a128443988b911ae4a963d486b2a4c73c448528005087642341899001255a19b48388253033a40ec32a8063040e19a485482ad046620f447588070c8610cc95280511f2a048c93181d903ca3f6c04d80eaa4c700142198f11087642348528643255a19b4838866921520c4c8008253033a40ec95280150caa018c10382ad04662104433888124c54ab678892aba14a0014219843b25aa4232953c47f01714a961fb8df71bea108421185bb0a1211d493851f9a3f20b9a938c53f24e2166a94cc84110ce22042184849840e2122948c04701250c4e32183128133026407744a18c86423431484a100821022943c1e50325498e1f8819317c314ac218485fa15a14cc21847f98bc644f2200c4330d210c4e28d92aa83e7240c42f8384812b146c8004005812a429484c81f3000a01d483880711fb60aac02d80732076199c10383f10022006c18990a30a5e10bc43c887f11ea22e4436883f046e0cd419e8375215a19ac123908d0342400419090ab24ea13d431c803d08023e5423f81d102660372189c07520e201c47ed82ab00b601cc81d8667040e004400e8df708ce0ccc08a81331f2a0c4c800928721561fe49768237066a0cf41ba90ad063607ec335929102da1a44846851723a618fc85382a7095e0a2c24687a917c11fe63148639057b0af48f6908c862704e401c92f0800b429404a9099062641c43338f1103e61fe403b8fdb00b6094c08e8837107223cc3f98089255a00148514837840e094c95347f9862641c402d903b21323c443fc808324ce42b433581a521464ab40ce900100fa199c0f983f1002200740918f9525320744949816d211a4abc952886b106e23cc95c8877248305fc21747f99e2240ec0d290a3255a0c4c84c907100b6094c044866707e21fec3fc88671172220441f842f02fe4ae291ec5d90be91e063a187908943190c32092b521190c4e788807b20764b2c03c8fdb00f640ec0f9866d2132016c00f8011003a4ab40ce9001250e1e04250811d0625128685583f1066a0d54856866324be1cfc250431387e237dc6fa837504820c4c18d83d705520e8c15c90a924c221e443d88f511d621b440392af01de05b404d88e183a23e523c0c66d0a5614cc85683550f2a45bc12041f383e6420c039903b11c201d4039846720e2420c81d8339247a025a0f9d08321323c4495f908300b60044931807b00ee41c47ed92ad07e206a480081f3022e49047ca88f3252e21ac95741f38cce095c10392ad07e202243c087f50ff242b447a88b90a8a21b441f92af257247442b4833503e6065297dc63f0d321cc436c52af857a4aba942c5f72425101619c92b883d3011c0484095880a04540f48f11214a426404a808f25f64adc9429070a5f707a478890a5080a0454047804720020ccc8519279834240ea04ac115210602540478467008e49e485152858cce01bc1038115002600540228f9502323f6c0f28113032248541548335250a21fa97cc207026604c47ca8fdb01360aac033823725ef493c07752ef8a3a15ba947c047011d4a2604d92eea43301bc90c5279835a4002470c1a72145101684c83f103d23c448528405251e40ec95b907100de199c470846708ca428c8469289011e00540178047008a49e48008f95085e13dc43c887f10f623d445c88eb10da23bc40384070bf64bdc92581d903ca3f6c04d82ab01d54bde19a83570efe42b2944d2dd1f2a00f494448e1a51e40ec95b90710126025c333806f040e4bcc09883351fb60aac470528f87e201b4947846708ca428c84681a10a5e400496e80471f2a023c01e81311fb6026c97b90710cce4bc4155842f02ee4bd697a887aa5ef01b41f8820b0cda09141218355055242b4974925ea51f01b41f880970126005c017804b008e011484690011f2a04e40988fdb25e241c433682450d22495c1aa8629215642b427d928f24bd49e6295852d24f2065a944c66700de081c1f881311fb6026c15592f703ea06440ca81370a56003c21792890fd54bde3338207066a0d5c11b90ad10824a2494a52f591d6201c07552f383ea492a978c66700de081c1f8809b055649543f587e70fc2219c45c88f5110220fc402842f046e060407552df87ee108a202d0992106101423390a3034e06b481d900125ba011c7ca808f02623f6c96f809b00d2082c336824504860d7415490ad25df4ba494a4405812e024c023804520023e540cf903b02623f6c20292dfa0e2094496f44058cda10143148690a5db199c03783f11076210447a886710da2204217852b0ad64abc28d803d21194bae90992e981de4b9e926887aa50b4a1411b52e58cd61a32971c5910b16151a970c1311fb54b7e333806f040e0fc4155809b0466494441d884103b223d443387e1110210bc29592390326400409b8039001d48f6838908302623f6c12882ab16f22d9c91e83dd25930e6416248018d1a189c13f86ef05951016964908d007a19b41f886910c7e429c246840510de23ac400828b0176026c7ed8131151d4b3643688f500de4b3296ec0450266023a8fcd1f910711f26333806f0f914b6e022813301214b26336824788ca4b520f4d0a503d2) (q (ReplayFast.packedGroup 6 0x254800414d8c9218ca04ac77d0866236c002909908724234025867d00e6024408a815504aa49a485580952636081c32d83f125b604c47ca8fdb0072026c15592510466076441d92d911ea42b43f0873f001e053415e467d82aa001412a82072132196c1f888db207604e433e813102663f6c7ca82ab007208cc92a87e3107519f646d877d0866025a211c155000a095446d90990efa10e4846804b07ee10cc98d865b07e22f8428d852b0846192485387210cfa231c479887708611df698d8155000a426432d83f104aa2342371c2070cb60fc492188c711e620e443b92410469101e1ee9136812b420c98d8155045a001484c865b11b6101c2198439211a0fdc02586e32606429c81d8649033e02542114407800a055412c931b2132196c93e42bd80720fdc3ff88e70eb213cc0a992a7083d05560aa843311b641c403a8005213210e49564245903e0e14460886482ab41c40aa900110da091443f88b9119e23bc15e88db000a426498a90ad214614b432d88db00ea082c002872b0efa19ec85485fb0ce221243bf42bd848a21fc45c88cf000a426432d82bd080d238603a820b240a19c415c82bf261921b68009099210621b485181a7207604ec989887f1172233c470800490db400415e9083000a4c2484c485d82764c423edc2ff02e1055646d907100ea082c00290990cb6055498a90ad048a21fc45c88cf11de1f6c851852d24f24bfa3edc0052636101e33d872b0009091646d9315215a01d410580052132196c1f8842f24be14ac81d8353048a08fc33892fd2151055646d80752106067c81d9185210642b40d690a32636001484c865b07e2236c1359243262e232446388cb0bd223d447988eb10da21dc485872b085e1f6c3ec885d02ae0c1c0aa90ab080e4c6298dc8db000a18b431790ab263349a48465317800a426432d83f111b6490c46488c711ea23cc4368877085e14ac2b4856d09e6118c8468041080d4c5603a885a9083219c420437184d60dc23e2c20707e220e443b82350f8a10ba470c65b04d62382989c8db00ea0014221865b07e210bc94a852b215a4c461ae81968dc70014838908304b2236c390867d2606231c81d88f310721b8a987c47909554c36122930b868e0e8a984c65b07e209ac46842bd91b60014314862f057947f612a820723520ab48fe530784aa2382982c475095547fe10382ad0e2e47fa981c04b08c64962980c69922454aa641c8877046a08cc2178335055614ac954527986a649e297fc2450ce242a43bec7130f7619ec2fd877ca5fb0aa446d8195032e076400a808f022a03fc7ed926110f6493407952f9a3f61a028c2c20b06ba4612979d27b0cfd4bb6003867ea5c316442a752cf8efe17ec33d431b84160d54339824083a711d425a41738636074c0b9485b8416216a954d2a90329227e47c889e9bef0fc46fb52cb8e8a166c0a184f0a5674a043c852ab89f64a7e1f78406a533081c11a46e3840e1974371442d87e20cd421692b8a4ef0efc1d148d191a2490a939c65b24e510b64208867085949c608b8088885b220421650a58cb6484a788c109005937de297842e9beb081c93b4be18a3615aa596c65d106d243e091808891c74acc44f48dba132001478884470cb609b446d88e18e561a0a46dc063000a111c469c65b24f5234646388f310ee10b242fc7430c9a4b3a42dc673253d212619a8244900f0a541d147d5a1521c5c85490ad000a19dc6fb873b0f861eec67a45418f5233ca286d14d248512f63fd88d10cfd128646887fa880b1c1c8d743718e4219fa159c50d0b35091e2dd8526800b128402d909907e242944038f1100e601d4038903b20e23f6c1038667000a19a433590a9215a0acc299833d097900164038f1106e242940029099048e423421b90a30666045421986910c7e429c92b90ab0c1a18a4349870b094201c47ed807520e201cc81d805b1bee37d4155840521521ea43ea833506ea0ecc3d88541067a42b22a0c3350f2e1e4c2a087c10dee07b40bd8b2c8fab0aac3338207046e20ec47a88d30faa04cc7ca47d58516123435944058556199c10383f11092236c47188eb10ce21ec41e880b086208dc0c080f286e3426425088071e2201d4838866700e640ec02d83f1214a420c12884051082219c44083710cd6217a1b8c4a1100e3c4403a907100e640ec84190990cce016c1f88251080a2104433888110be128402d9099100e3c44039903b00ea41c412884051082219c48788810cce42941b886410c7e42ac853885b0f721c943d487d490b718341f88be10f21212634b87110dc90dc625088071e22016c84c8073207601d48388251080a20e4479885b00e23f6c15583390cce004400e800508664294345870b06e221240cf82ff02324004470816a900f128402d8011004242640028433214a37dc6fa84450876428c84686430626108421190010b76142494c86550cda19a483890a9040e094c156819d046640ec41e807711d63f6c403811d01de026c7ca849d24e14a669559098897b4a6411b44b98972162c25e52bf8c7213ec3ac52b583b2064a250d099000a10cc25090a3088a10dc78892ada11a498e0258092900723cc401487391d6236a250c3f1000a10cc852926306664a440499001005e012c022908d1f2a128432a866d0cd219ac83890a9215a0ab443992ad2075) (ReplayFast.packedGroup 6 0x42b40328097022a4c6492890ab20ea3e3432d809b0e5a484c43d924d112e03b407784d902fa0b3c23f924f091632645e8804b20ee1b1421050ab80ca42ac4739253110205ec420931b855608da986c4d90cfe11fc98651fd8cb61cb4909856d10f617a48fe5319a6324c5c588cb8502fa2c4298ccb8502fe2de298bc5e507be07b28c5c2ab0465202e405918b012d003e00780ee89b7019404b8133022a00148378f9305561cbc04d856d0bd24c4c26d80eea62711fc244908b2623012c954c64308414a2e37c84b8a1571974333909ca1330bc4195508d855642aa405c005211a202c7ee843d1fb1423684c804b200301d4049480b800a426493f90012516190c0328097022a04cc954809b1132202c21e90732166199c155853301de4b9c218480b8c862264032906f0556202c850833d2119226633586909017195434844db89b6202c44c530d8c521082822d03d0a5a4112856d03500ce40e481f825521590ce619c91bc813f027c06e53098cd61e02983c20b0ce24b5c01682f7028d429e853908704aa41aa97fc5f723cd003e926800ea5fb164425352f9807a469c32d9282a5ef3e0c81f9039206e196c034803d2506469a978c52f0a624282965c89710dd4ae646386858d0a17dc34152b79f0614bc7cb52b3a106136211ac62d04694abe3249304a55b148489852a99f2610f47cb52a78bce07b2945d03d087a40e2942c479014d37ce6f88df30b3549fe0399259002a064c0fa8096a4f302547e991bd11ce199c43d8881112e210426c82d7046d49be034925324d61f543368243055203cc402924d22b621ec90985f70cc6425c7cf926d8912479a935c0691f1a41b4927809b01da499e402924d22b621ec930d28523cd497e4379255912e1cb426c5137a26e4202929c06911ce21ec92682ab01e5494684e825520dd493e7c6848920d949068a691d2a3f747ec8e95223a3a618bc02088c922b64a7a90ac47f09b1481623e84baa397472c47351ff80ce0aac32e8232a3fb225c26e51d38c5e19fa8e6c65b0e5a484c8e5d1f709b946f647391b58c0a2f828d6c2ab0136199c85551a7891247628cdc069215942a685488e6a33319242105193835a400a8c7c5890b2212da8c5c2010ad94616398868aa26f09ac84e50ad91ce199c15590a8a15703bc9278232a003400484d843f215d42a644088410465429e135825120e9428e3388242a133426484d8435211d4266224843d21152cb62bf8b2ca11b4bdc11b50838e5a4272838c5d90ee140ee19a8194a003115421e909c965b160c25b490da27a4b2a481c11925e123e6337926c907301ec41c40ff80f603fa47ac65d24a523ce1f091ca8c67197431943718c560dc2478c65d23f923b633792b291d701dc8c748e580ee466a42ec07b10b9237e02e8b2c8e231c44957483780c220da460c06b251522e61fb926a916f01bc93348b587e2497a434c205234d219e3cf91d28f6b1ed424c41cd837607320edc1bd03b507860de81e08f5b1e6c3d6421b840a086a10ac205042908661028218839f06ec0e741c9837607220e5c1bb0395100e1f7840288130fbc20441e3837a078a0efc1bd03bd07760de81dc846f081c11b442f87e210ba119c20704651efe3ce87be88630fc4218482d90d220b2410c8691041205646088148fd7219c3f5480b90ce202a3fdc8670ff51f9e45c87e690ff22e443f488f91ca223a443c8e5110d2036472880c90a323c4428486391f2218a3f2c8f90fc9222e47c888a90cb240c43248539206214a459c8df1219226e46f88ec912f23ac44b47ff91ea1ffa3eec8f30fb915f645b857c90cb22cc2be4863916a15f2272c89b09c90e16432838490c3218c1c247e590c20e12007c7e5001d1f763ee800e8fcf1f9c00747eb8fd6003a7edc06924c13e5603992dc97c301bc95c45fd888a17f2485c20b240923be3d19222842f18dc10b48e780de4852468c79f237921de1fb91b490db0fdc8d6484980f2462a0a3c1c3028d1d3e3d1874e8503083414047c38f421f0a3e3c7a10f8d090e10582428483082c12041d7837e075a115c209045508a61048228844b082411242278412089a11fc20b047d107e1fb841e884b0fdc21246a18f4a1a823d9c79f0f651ec63cf87b08f5f1e7c3d742fd841e0bf2278c3fb09e1088e104822283db07040f647b78f3e1eda210c3f7084110761fb841c8fab01ec8c244058bc610123e2c07b256d150e1f091cc81cb1e84072451f87ee464a04ac06900de3f4a002c8db213202540348fdb0262147c84c809500de41c446d87c500e646140348fdb000a19dc8db808f0026012c234854310720b043ea4839841608fc0c68112903f00b430b824281ff082c0ca80ff047d147e84c809500d23f6c46d87c500e604c40f2851f011d10a632d83f124fe10a23f1c4e70a8d147e00a8192864b0c9493741d583aa147c8e847e1900621aa07ac0f500590a9e0ec80f2846b197410392f904690a86150838b054d1f1604a903b00da42623bec70d0cf519f604d80ee8c6709548ff44238d321b5215ec04b08d1055632d87c52332490a04ac00521320254851844302aa196c2118095214605540028255057a40ec84c8443040e196c1f892a8884723cc4639306857b001484c80952146110c0aa81a1034e1b8c9339001210618b431790ad2156217c84640958846)))) (q (q (ReplayFast.packedGroup 6 0x464a401c40901d611a40348005012a01d4219865b242621ec8f0924d118e12e433888030266090c15480ef01363e3c396826b0d09200e04a804b00ea023a3ecc2f10651102604a807501d610cc00284090aa2499c3ec92dd1f26046c421848910de225c9594409800a102484e909b2106025403a92dd1f26026c002812101d610cc25c93152142196403a867112164b5c154833506a640e403292f101de2024401889b118e4b3a821c2f911dd10260758433000a427484d9137081119f681b8f9100ca19f234ac2b90745075613f862681e7075434a890c81e303cc00480f0854f0d4c11f819505520a9a801d003242540ee2c78599096d1b9615786e49fff14842124ff98cb618bc93e4f8d8c261b5247cc5e503d91f6684e8467213504de8a6867a812b03ac2198005026e3f4c7ec8667012a3f7423384631fbe3f5c12a82378e5a469c8e94095826e001447c81271ed23e547e58fd301d63f64333809508661cbc297842f10f622048b0884117460b5411b8335067a3f8c3ca87b90bda1f6247cc1371fa600140758fd90cce025421988f91fba119c2318fdf1fae095439691d31192231c8ad88c323c2210c94c842f1ed23e540bf8fca91f304dc7e9800501d63f64219872f0bda472a09bc0eb086600147ff806911f2048409b907308ce118c83a906d0cb61cb4317921310f221ec8ad87ff249a225c7c684dd09b2011409992dd0bd211fc00d8569253a4be209bc00511f204847ff806901d610cc09b90350a5e10ac43c887b0ffe493444b8ff908ca3e340998aa29f1b41b40908f8d249e026c01e84d901760b4c0774ff981d610cc7ff800500d223e409b90350a5e10ac43d8897024241d4396903a826f048421980731f2a04dc232904320e904de7c6806920da493c01e926b03b248e47fc84f7026e100c3019282a0870484034865b0e5a484c43d8897207717b426e48f99ffe01a400280eb0866199c473887b1102493442090ad08ce048415580f3046e40ec47c817b207923e67ff806901d610cc00288e71102210433382ab046e048443d924d01e605ec7ff806901d610cc00288e71102210433382ab046e0cd4090887b249a03bc04d8003207642b4232846710f2456c81b8f8324ea04cc96e90430042007c3208aa31502411425c874311f142b607584331ffe00144738881108221ec926866700d2048415580f3046e40ec0bd90aca07740ec0794fff9ffe41ba8b5c635013600f4145908d817645ac8f350818aae337a7ffc00501d64234232908b08ce426c21988051f2601140998f9525ba40e400d801d210206847ff81d1253a05ac0b685bb0642463c2914805855604840338804a11b10cc9284805813600f424480ef100a200c8ad87ff1126479c05d84d90bee0b74846503b83b240ec11b52538cd218fc398868ca4a34944929909ca5f33fe42798041253d3ff68ad806907e23ff47c8813901364be48d95321890e4762965d2cb09b1499e933909aa63f16d42fa531d88ea1292840d039034e420298dc3e107454c66079817b046d4c4e2f48202a5f3210c01c8ffca5db01cc04752b9965a48f295ac62d0cf549fe3248424826f0fbc08d809b091204dc93f528d90ca205a93fc86b080504de40187dd01da04dc95a5279835a3f0a933c463211510260908408a3f747fc39691faa4a747fc39688c3257147f6909871525d9469e4638c99a3c2239a40ac5b50949202e34c88b888131ca42f68179902a1372075c00524fe202c0bc807501d63f2c7ec806d012600bc0258045008e3f5c7b48fc3091232647ef866d033e495c7ea8fe1262a18e427d8fe308124a3445a4c9980da4be2075c17900ea03ac33682430d261a4431f8c678df21ce23f0c0ef0fc2100a4edd039206e3e0c034809b0912136e93380ee81d705e403a880b24fe001426d8065012e024c08a802f0096011402380eb2632276c6339315193247f47cc90912172122445a90ab8e5e400e8fb84d89933326485590af0342400a855c65b0e5a484c43c887b22b6225c26e862f10864a7c2ad8f9699333ff40d0908e98cf421c7c792f920fd276e135819f200503ae04b811500ca42748458f931ffe0fbc4218489013604e4435886f10061f748b489db12f602ec0be82cf01d52c463168680908700f48d34815912e232c34244db80ea024c025804525ed09c61f6838906bd05e60bc8b111fb249fc7e5880b000a025c08a81331ed209c493c833503ea2cf2138c47f09124c447eb4179962219dc405927f00fe001404b811509b60fc40348c99206a4c640998f8d0136319c1388843102a42ac0768805249a21ec909842b0c0614bc0bc91b3007206e2855c09b00d20fc40bb817d13b610ac43c887b2366493444b803d01de41b416b92152621319e7c6809b00d200141f881a7033e41cc6338ff89933136c034927f1016025c08a866711ce22044208c9924a605ec98d50778c724a7a64cc8e710f649340348097022a0aac077809b02663e0a26dcb1120de0aac93f903900ca00144058097022a136c099909b1f26026c98980ef1006224c26bc5ed09ad319e189906d249e00f4397926b09b205dc0be889513b646ca59ecb33167a05ec6334b3382fe05f45994b11901649fc64c8fcb1fa63f7c12a8fd9012e2e14588852f03ee15b47ee4605a53218142174c99901649fc00280970266) (q (ReplayFast.packedGroup 6 0x4c404c4429a31a232433f4179813204c488c8a5920d221cc7f78881223605e4886843d14ba11942144a5d80e6498a214c557223a18c4214417982f201a488641798132045452e817916be44720bcc099022a446c22a872d02f12f46467868496bf012c04c864326224b7c2dd8475026612aa550c4e72541296604c813314b129762198465221a473488e4a5984223efc150828714b244640ba911b221a152c297843d17a129667df828704220a840ba888122361194886854b223a14bc1308b5e920716ec9824881a1f6010c31e8099022a446c09881331fde44647df8449050e122404d908c8133446c04c910d1102297485d8a59005e012c023804521f640cc7df843709ee0a1c4814841850e2102548c72d1517469c33f4a5d809229669768098910321cc85d804925d921ce130824904ba447486887c521bd2106130844f1205026604c910c852f0a5c111409994b221cc7df80452236152c04b90690a5e3fbc03284330132447432d842f1102210452e90d104aa462a52ed11901324474834852f1fde1cb40908aa10e6e1be44854099886641a42978fef00ca4464090842b10f6220425c924d108219a452e90d100ea12e4121928f0552026252ec0650556199c98c4a5990e63efc022889b80e2023a43ec045012121ce834911b10e63fbc44d807110f9276e02482a0920718f48ee9155253d226e886911b20d221cc7f7889b086601b4297854b14da276c88e865b1206001c21749db8152119487d911909521224548490380e209ac12a826121be434485d81ef2372447c89087172569226e093911890e741a488d809b0232226c219890303b221cc947806500ea4434868852f0cce0aac97a842e90e721cc83444078cda191496b82430452101c1134903913610cc08c9069223644342a5852f034e297486f81a102ee40cc4ed890321a201d494749db808e00ec01e90bb21f60c7449ac6510451226e08c80e72236226c2a59069126a15645514935951605f452c489b87b223e243ec091008e21ce0d0903290e30e4c15148038ca2089a3edc5dd22f91dfe18990fa8dcb13dc34ad2cd253d19f6024808e8bf71c4c88f45f9825a023a28bc043253e086427987da8a1b19748fd44af8cba096c11944a98952160c25744db8cce01bc15690a888131b2c39b43258c5e143442142b38cb610fc909887b23c2225c463930c81eb04ec07a923883df0b048514137a482210a079c517056503ae279809585fe05ba001c0eb022a000c04a8075000a023c02281271ed103c63178137108503be0368df681d7000c04a80eb097235dc6ba81ee81d7000c0788fcb01d63f740d38fd481d7000c07584631fae119c7ef8005012a10cc07740f180063f646bb8d75012a01d40758433000a1f5496e8fe31ed2198c0788fdd0a5a102433684650f8a090c96b8fd71faa0cd41ee8359007a136c04685f91fc206b47e180f3064a1a522fcc73f24ea1dfc44d887089b74a3c93c4409800602543ea8fe31fb2001407580f11fba14b403a84b91fbe19c496b83531faa09ac5d140f18866119c2318fdf1fae03be03a92dd1ed203b6244925f1085000e0028121012a000c03a92dd0cda090c15480eb08ca119c2198005081201a407884b901da03bc7cb809b091200f426d40ef80ea19b412182a925ba03b40778f831a82350c0d38f8f03df0fac47040ef80d2026c01e80ef13b64934297887b085503b603480ed0cfa4b9c21540f1881201a40028095000601d496e866d04860aa4075846508ce10cc3e287d501e23e5c859809b0cc64baa078c06903de17e491c81d901e249bc926803d10f64a547cf45f98bf23e3c0d68f6e8bf301a404d803d01de1f8492684f710f64a5480341ef80d23e44944909681e701d41058047251e04ec92e9239038207bc165876d07160e8413e832b005a0fe40794409812a000c0758465211601d496e8f93000a122421984b922d6494c84f42a78e5e136204cc069085624d443d918f249a026498340eda11e14bc81b4003812a01d40758433000a10240348803262a4b7400190b91f32198c08d809b242621ec92680ef0552242c25c4003800a0484002840900d203ac219865b242621ec4398897249a21e48ad8803012a01d496e82a701da118c97b872d09ba17a42fc856909e617ec48582a90cfa03bc001929e8bf701a432d921310f2456c2fd8f911f364a7c001885c8bf701a432d921310f2456c04d884310ba424a2fcc65b00ea4b742fc85ff0c5a18bc37290951bde37b47fe909311c2011c28e817281db0014219807525ba1cb4034865b24264784463887d113621ec439924d262a01d433d85f90bf61b94076867112164b5c154833501de026c7cf92b70efd03b6034921310fa226c43d924d217a3e6c85890410a5a026c3bf817b01d91f8604d84890fc1202623f86d4900700140758433012a01d4204880308c62024090909100d240e483692dd1f31420e1ea83eca0db00f4244904589b22254449915b23c2498281cc72f00092026034865b24264784463872d0cf61a14317826b20fd200e0028121081201a404a807501d610cc40190af101204cc7cc809b10ba42d4338824325ae0aa4077924d10f610ac94a852f21720d7481f485d80d23f6c15792e89013200c2048095215e421c0d3903f210e42bc40490b90a5a2a8a404d0af10ba) (ReplayFast.packedGroup 6 0x3f5c01780351be90a5e1598671052e42cc85ac6f904852f4692d8bd0a16702647b3909380f61a0a14bc0991ece09b4385811d056619c402e8eb71d6a437c849824125ae0afc15c910d003a004485890bb052e0e8c18882fd0c1a08a2849d0df01323d9c136870b023a0acc37c9092852f02647b3805d216242ec14b90b31f7d42c632d84472161424e1a3834d056619c404c8f6700ba090c00d8011221a111c32d9093217642c601a86310979424e75b8eb5216242cc7df8297212542ce32d80991ece111c018921aa163088c11383190c160a041d150ad8d3e0a02850c1a522351c560d190de8d07068c83444298c62195c38b84290075101e018805d24e10ace203911d223e1c54159925b119e428488f8407223a195c52e86828e2b1c5488c42b381323d9c159806322190ace85080991ece0acc7df803114ba243a851c05725bd12f625e8088a143101c88e909f8132426c7b342b3880e447404c8f670566426e22c9118a12f11fc8f35095823e44627e5c0991ece06747e542b385664432849c2910745400e0e8813b0bf70c740b542b3a23e101c88e865714ba02647b380630bf60454909921b10f600bc01a80370066225c85d90fb2066194488c8715211e1364159862d08fe11bc890851d084917ee04c8f6700c6447c203911d0cae2974801805121f618bc97984070bf64472801d0030971424628d8876a007027404c8f6700c6447c203911d0cae42440199033253a11fc88c87150252400a848d11901323d9c88f8407223a195c52e81292435423e32b91fc880f02647b38407200304a488c46e7851a20ba203c0991ece44346bb911f221a297420384db21a1101e80090fb223e443432f80991ece1b9c52e8eb71d6a01e420390bb006a486a203c057080d423602a92aca003447c886865f01323d9c52e803724351dfe04c8f6708ae11343bf911a9beb101c85d46618cc237d2373d11f1fde1b9c8f0900122191b9e37390df211602647b3811d00ba29743f980891ed33da48864f9381323e4c7b3508b81323d9c0178035006642ec81990418c8a3e7e18e82288dcf02647b386e7006e00cc87d903306263e7a800cf691fb51ba618290008dcf447c52e82af01323d9c08e805d1fae1fdc425871905d1180637386010dd13f5e04c8f670112443404c8f67088a10ec7eb503988fe40de31e91e6a00f06a486f50018c7608627fec63d24d93f8e32f8031024a486a7f0c4770d413f7e17883628d2b18e427d86949fbb32643f94fd9835240ca7ebc1a921f6446c18990329f9707948344f6f811248241194a5d94ba3dbc88e80991ece094c134825f21a2437c85d87c500a63f0e3fe90689f3f06bc88d4f9b833a41a27ccd2ab22413e5e6bb910c9f27113488c4df781323d9c75b8eb50c8a08a47c190691bee3e4603d84069f0702647b381a3033a437c18e90329edf02641368f6694bb02647b38a5d04be42ea7b4c0991ece35de220911894bb02647b38d7721be29746fbc25321a135de04c82691ecd297604c8f6704da447432287c5045241a418e87fd833a40ca14bc319052d026604c8d770ffa2974233911d04aa434403a92dc9aef1ff45b3c133012d297688687fd008a026452e865b0cce44748688467200129763fe809914ba4474099833294bb29745b3807500e243447f791ff1186231c6fb4b678ffa01140498a5d013210cc231911921f621cc5b38d77118d37de88c88738e5a10fc33f47fda2323efc04c87fd10e637dc049843308c6119c88690fb064a44726fbc7fd1f7e012c02490fb21760a841438df690e7049c02d807500e2443486891ad1fdd1ff604c87fd0096118c049807521a2092412a90bb223a191434988058d2219a439c47fd9f7e049c439906921f60fbc01e84891ed23dbc7f7809b00ca1ff403a910d21a210d440247fd90e641a47df9291012640cc02481392176081414387dd0ffa02ea7b7c131012d3da604c843308ce443488e806d0e5a4112439cfbf01324c0c87d88730866119c88c911d01db049c07648739f7e026498190fb24b2012485d82a110e60a1c88c8df7891212a45ae4defa3ce453433f4d77993243425b3c44b0e5a04dc7df804523a6231c8f08075242601a42fc8fee807700ec14391dc96bf119c024925894bb0264317862d21f649a489048e1808a023a440c64f04511b96900868482f3012404940ef8776450204cc0ef02660262077c88102f242ec0248fbf01de08a41dd88e081df446c8868a5d223a110c32d86e502f242ec02486510c9e43ec890803d24ea21ac8f080ef24b241a2470c8812282446c8868a5d223a110c37281792176012404c900121a2238412a82ab16cd2976886911b14ba10f488c4a5d813223840bc90bb0c8a1b948868099022a04cc7df809b10ba447c334869091031b9488681792176012404c8115223604c40998fef22323efc034843d1102447452cc645044d220632d872d242641b443d90fb112e485428f46e5a21a220404c808b086605e485d80491d6e3ad423484070c8a434411486e521be09448cd88e08dcb220487d843302f242ec88d91b9063a4484819863900821b92470c1311fdd220604c843302f242ec02481151d6e3ad432884650452089c88e911907761cb432d88811fde01a4909887f119e04cc3428fbf04d6095404d90df21a22174470911e9103))) (q (ReplayFast.packedGroup 6 0x25405c87c921a1055604a81ef20d205548198fcb20d20acc04a80b921a2199c04c8f6700c2297414b8229085a492a14bc0991ece00cc96682be82ab03ac04c8f670566025405c90d100c22974029813b045218a40aa41ef81323d9c1598095017243440308a5d033a40cc02981ee81d702647b382b3012a02e4868806114ba004403b910d20d203ac88e84471f0607be11486290dc504f61598095017243448348a5d0672437a075c09500ee41a400886451f0608a205cc07903dd025604c8f67027a434414b8095049a0d6402990ba812b101c04c8f671fde017404a90fb006e148404487f3118604f4868918b0172101c04c8f671fde017404a90fb006e148404487f5231a456c14b813d21a217dc32e929f223a13cc34190bb04320bfc0b7803b03a23efa05cd0df01d6101c04c8f671fde017404a90fb006e148404487f50ffe0a5c0e381d11f7e026c05c8489223103ae20380991ece3fbc02e809521f600dc29080890fea46348ad82970a2e014c85d863d253e03ac10c4517880e02647b38fef00ba025487d80370a4202243fa918d22b60a5c37481a320d204ec8e8851709e642ec94f83270c724482374c40701323d9c7f7805d012a43ec01b852101121fcc46187f522b60a5c09e90d102de1db4279906911824a7a290c6e91fdd101e04a8f9321f5025614b813d21a202647b38fef00ba01541ac809522360c4c88e8407217600d429046e9813242547b34407827a434414b805506b2025488d8313223a146c04c8f671fde194417492df08fe4434219911911ce047c92a887a86b30a5c09e90d101323d9c126825704b642ec86f90412239025614b8fef01323d9c1ac911d2232047c3bf809486b302647b38fef08b6425404ac359012a3efc14b805501323d9c7f7805d011206940d7803520d2437c80190ba86b304f486880991ece3fbc3f988c306b2237c88e43598fe6478414b813d21a244643bf88e72219025614b8055027a43447f780991ece1ba488e825b0cba20dc95691210c5a025488d845b080e045e2508680812b1ba488e829700aa20dc95691210c5a04f486880991ece096c7f78117013600c402e851b25be107c328847f217602543fa8358812b02647b380310ffe463405c8219038e025241bc433027a434404c8f671fde1ba488e865d04b6101c3f988c3106d1ba67f780991ece045c018829700aa04f48688313223644343338445243609346fb4297a0660a5c374911c8e2b194485146e9827a434404c8f6704b600cc7f7805d0a4304748ff883f24b60d6684d8088852f02647b38033027a43447f7805d052e42ec126910d0cce04748c5883f24b635dc04442978c8a0acc33480991ece00cc09e90d11fde0174129811d221a199c41b8691107e10cc92d8088827b02647b3813d223a148486f87c520d21ff409e911d0a42437c3e280991ece1a0c85d825f052e0d6487d468380a641021acd06901323d9c18990a0852f04f488e852121be422c14b80991ece3fbc08e805d06b220d492d808908661a4a1acc2b3052e04f488e852121be0d64890863b211602647b38fef023a017401d82191f7e0bfc7b4808903a21fd40b7915b09e64a7a290c0991ece1a0c04c8f6704d2148485d8035027a44747f7805d023a3f5c3fa918d0dd244840d781a9223640cc189851d21f64a5c31e803b1f7d145e31e85168a4302647b3813d223a3adc75a85211f22014c7ec452181321a0c7b343598c8247a2191c5e30f8d0afe31486510c9e3e6487d413d81323d9c1598671027a40cc15f82b9200d0afe04c8f67027a3f0a15cc07b235504f684f80991ece09b47f7811d056619c402e8eb71d6a04f403d813b04864b5c15f82b906a60d641d190df064642ec01a8631108202243fa915b231a145c374821921f6448417f919c8647014c191822307821db209ed09f01323d9c7f7811d00ba41a409e85210e2a00bc01a8037217624d487d471581323d9c7f7805d023a0a5c84f9069027a148413680890fea463438a90bb108237d44348fbf0506213487d80991ece09b40e8816f02d6008c88c80e30e5a102c5c4484da13e02647b38fef00ba09b408e80890fea463438a90bb10d20a0c6fa8fbf1082456c09e91210c5a479c28b847f0046213238ad09f01323d9c7f7805d04da047404487f522b641a409e8521224218b4159867100a6088c114865121f64a7c279816f02e20f0400e824303a24502290d1210c5a02647b3826d05fe42cc3fa918d0e2a0864290471581321c547b350b381323d9c0448715806a14867c190ba827b41a404c8f67027a0c8438a413d9fde05cc85d8841027a1482420c0991ece09b402680551f7e43ec6fa8453106a496c203452181323d9c01a817102d613cc290851d03a243ec88d88411f7d05ce029864f064e08a209ed06901323d9c15986711d6e3ad400a801d027a090c96b82bf05720d8c1d181730a3a4282849c051083d37d6318803a85d3194402b8424852f1c2c7f782b30ce20a5c88e9119216a0ba486f87c520d202647b3811d00ba00448868df504be37de6fb90ba9beb02647b384412116022490d87f50fe61fdc2fb915b23c2225c21584dd0a5614bc2f4911b0ada15a423084f3253e43ea174c0991ece047402e909305d121360e880e285d302647b38269056619c475b8eb504860aa4174884d24b6) (q (ReplayFast.packedGroup 6 0x38a6145828d071a0e7c15185990386161c2ca81c51b22014c32284ad2542497c8fd8529255a094c7068d991c52123427d8bd6a55b49445ae525f85163824718825324bd4a861c6839522e11006091828b00fe48541c6839f0546100413480b9026a2992200d2150cd2048c145828d002e00641c6839f05460e5405c82432542191420092ab8c3620028b5c48d22d54a8605c807f071a0e7c15185990b0e12ac09a8005091629e2200c0b90cd200640e181c51b22191490592891af638c4246840122d54a261cd859510b64a2294ec39b0b2a35046af8d490c8a19b442d929c91af235c8c891e6a53b189c944d1fb0e9d4a0e94180570096341a941cd11009237b2940c1290246355293cc353249549de6a6863524a2479a93acda5035238d2938c1c3038206a40ce8de91b7e0d4c0c8526f90960baa936c0551b2949ae2508088a4d306bc6ac52679a6e067469e5263855e0464173525f891a2d7292ec66d048549563368736a42b16642c784b4a3ff48548ff8d62a42b0a1c1458dfca403480415782ab1c4948062cc858f0b0e16546bc82ad1b1d264e0e181c524a90a3690a838d073e0a8c90085990b0e12ac14689931a8a092412a8d4114b2357a4c9c1c3038a0a2c4c992510916364470a824900090a360e181c524ba0a2c4c9925109160fdc6c88e151cce00b4002866700de184410b8421105e10cc146525d8386071492e8d410512264c92883f712ee00b292ec1c3038a08246c8802d24a2260292ac2270412183c0164993838607144c9899700594946928848b090e3532928cd55091a3932927d24f0492097c685524f9bca094c6835241a482098412a8de4a48337e41248e1ca42b0e341cf82a32402070c0e28e21242a00b41048dfd0492358c1048dfd050e25da90ac38d073e0a8c6b185990b0e0fdc2568e57248248546fe52418c1e089a900c5990386161c0e2820b005a0fdc30784ad2402358c92082271bf9493632d921aa4830fdc72b9215850e265c2448e88a403161c2cc83f7095a48042c3859907ee12b41448997242a35342438d54a42b0fdc90a52018c1e0fdc900828b132e4856246848b1c9948061138d40a3ff0a246a051fd82fa0772433c5bd077e219a8fdc31f044947d605b81ce8d6f1adc3618626a397044494551ad8f4a1a742cd51ab8b4a1ff28cec185031600b28c9c5cd0f3a06ec2d28862a297152c2a784e70add44de27385630a4908ae193822aa25b09f4165512187ee0fe4252511f8d821ad4313511d8eba1d8c313511b8c2a18243b751198b4a437a846c64d211a4b7c886c0d503ad43ee2ee92e1097d437e1d680af039d43468778f55087643fa85ec435089a3cc285dc0fd097123ee2d487550f5a23ec7e150b9878a1eca7e1c4e30aaa1402240c5c51f8508ae327822a859b15ec24084fe85930b341c982c8a16b040c37c82caa1671b1c25250a18dee4282851c5db21430f948c3509f8b6e457284dc3d7058d42563398240a1171d54186507789da051a834c3b922b9412e03c823ea083177c8e2503388fa029a803c64b044d400e30a9280a00308e41ba4fef8e9213c27ecc5e323893f5e32582249f971e743cd8cac9f870f148ae4fbf8c8e4b0a7cdc5770a013e6623e80f9014d3e5e36286b90c4d22ae1e188aa9f2303247c84f9384ee040c38383e505953e4605f802c9f07120427e4f69894e3d9e32492de9def215c41348ab8b6e22aa75bc671048137de11c80fb058935de41088a494bb0a7446fc64b04512306273854891571b248ae484d8d9603441514841820648ba41bc7450edd1ff60a881cc8f93452c186477f86620e6414f46e987260a7a371c3d70595142e285859a86030c0414745218a42124234ac66d0481181620381b08a43223c40e45179156241a216c64f0449101e40c881086b30a7413d86d4869f4544187433980a6088a161c64504490afe406882880d70afc035806f00da3bda035c2bf1e4601ac77e42bf80be0184031904a856718f401d42978092089a11ac077225907ae333823283371dbc3b482f124ed055601d8123106104f601a8123106237d2075c65d0c620266396867e812b02647b39001221a03ac85d82b3012a02e486886671ed202647b3803500c229748fa40eb81323d9c7cb910d01d60acc04a80b921a202647b38eb71d6a055488e8645027a40cc0198235052e0afc83482c306220c7c18c91210672089c0cd81ef21f60fdc90e83a303d60d3c0c8419b81323d9c333806114ba025443588c323c22f8421783350a563f2c0cd433981323d9c01980570d2a43ea161c13d2066055488e86450452015c0278fbf21f6297404c8f67223212a4092848916e229ac0a881fb157d0afe04c8f67027a1ff214bc23501323d9c09e90330066055488e8645056619a404a80b921a2199c075820914ba3adc75a801504520c4418f83191f3600ac01181430e9e189c34f83a3058607ac14b8112846b02647b3813d200e40ca0f7c4fb20ed04f60aa911d056603ac04a80b921a2014c820813d0276199c04c8f6700c2297404a81e5250e45fc29583350c09055607580991ece0acc04a80b921a2018452e815521be04f40d4903302e607948bf9121066a08d20aac2b3012a02e4868866701323d9c0308a5d02aa3e0c18e9069206600cc0f78be104660cd415488eb052f045490d41ef8566) (ReplayFast.packedGroup 6 0x11041f88063255a2f3c1438df904123644253846d1ca62ba44e989d7015600b40298daf029e1fd4044825304d2067470e92a11c79053e8ad91b3029e100a5e7cd5f1a3e3a147369281255a11042cc81c3037e161c0e292ab1bf208246c884a708da2ba45e789d7005a014c10e8daf02a230f2955c063088200c495552ad80c6110401881c3038a12247298d911bf24aae12f88c502a949a69348d48a41302249048660a54b09a471e52a1a4f237526bccd451c4a384442e8d78a53b00c401b8d4ca513197c90d528384be09a46f45277a25e08ca565c38d0b0e2b2a935c0350062350292fc05304551ace219925f08761acc736525f8866394c359c6690d1503b607686b31a3210fc68a46b38d6603b28cad0b108a6116472650b19a32112c68846b388b2111c733413d816e29d2076c0ed04da4a0409e8d550e5a42c209ec0ed027a1cac8ca413d81da4a04359813c88530b046f2413d84da16642c785870b2a37cc09e842900c2017473a8e110172360291dce491ca237b28cac031250209b433b85990386161c0e28d91094e11b48ca9203a49a39228cac0312406399c32d80632329480e2448b80a3ff186c36e50b1838607146a890b10cb6018c6c88d4d006e465693591d28d6700c435950b19a823544728c063216118ce037863290bb026c08c885c81db33ec7288d1101da3462728ccfb038607147285191881e00b2728cd911a0e09846fa918d119207140e18d911a0e09847284ffd9ffa19c43378e2c9ffb3ae43398e249d6b018c2174e81838606fc029816c9ca31a14720c72d1a3136b634c920a9b5304c40894c958cb21a02647c21d053928362998a0c97bb070c0e2862124752f0e36b8acb95961eca5ddc5f50bda2862566c7bb192929e62cc858f0cd212d2400c63f0b0e16546478c3d0a521d9492b85fd8c261b7225ec83f10fe10c2256c66d0d210a36073903a842f085c1c6839f05460a342fe8e57097a348c02491ff0b0e16642568d631d1212245ef44bd842e0e341cf82a3051a17f472b8d63005e005c00c812314f237f402984bd1d3e39c422986b384da493225ece5714f237f440086b3097920063228599073e0e5412982691c42390433682432512189c35080b9100112f672b8a791bfa19146d984bd0fea456c0f78eb123f606a472044bd824612f253cc25f056620d48c886b31ffa3a22359c44d1d1117f66b1802f00ae012c02a91ff1bfa348c6d9825f024617f4359802f1ce2018c04484411d111ace12f87f5231a477410a86290c760bfc75886b303563a5a359c38d0a32107446886de8bfb012c691812300ae37f412f802f082a104c35987f50fe646348f091dd042a37d431d82ff1d3e3ac42308e711d2e17f43b787431d691ace21984bd8112018c7384401959a2f5a10bc28d071a0e7c15185990b0e48542008e810516085c25e804b095a1acc0468bbb1c9a49440938a7897770a2c2468a7916ba0b541708bbb0df22f72359c5950b0e012c02385250b3212b4740828b0d6612345e78bd7178636b42248da8978706fc566c15315991ace2ca85870096011c292828b1ca249445e7855d17ad12f610b838d073e0a8c1468401097a3a0231bc09b023202ea25ecd1d05160e341cf82a30b32163c2c384ab1a32122c2fa85ed17b5085e1c6839f05460a3490a84011d020a2c01785990b0e2f0c2558d190e4e122c25e92831a2218dc02a8d01042e2f3c9018d15106610fc46a8d1f0d6621b428c87a91a55085e31b84611a3e3454130865b10e6465410b44bd8516122c09387270c6a497c21984bca4bf2f3c21a8d14a40718dc108828b042e086c9278261061219c468f92571a552f0e74085990b0e012c25692032506012c0238da105164944726812716ba29e4130808d1786394a901c5870b32012c256828b091a2f7a5e1c04b0092011c5e1866924ad2f0e0df8acd071a161c1cd8595066214a45e1815b17ad3a062cc858719f6012c02484ad23fe49445ef4acb8c821a2a25ed2cb23cd10062008d5108024854146802f159634cc08e84bd1abe19a49018e8108823552740c02f023a018c04487f522b6463492f8d410c6e3a0292fc02f038607146c89276a407357c146801700320e341cf82a3072a094c12f82691a8a350494e82430c8a4aaa565c02f15963554220925f04a6480a92fd21b0cce480e05c8d449d0347fc8ee8d40959704a46aa44bd80c61c84315826d088e196c25e44019596480c56585990b0e12ac200828d071a0e7c1518e67051601fc92f8bcf1d0211b292fc4591cd93a0602a81bf159a2f3c2098bd702a63692565c5990b0e12ac200812305160a341c6839f05462b2c74087271d1f1cf45ee4e8180c601fc0e181c51d0a1c8413690b1088e00145e78d9108d92b2e03181230916494474280570e4209b4858800488030a2c146802f071a0e7c1518599037e161c1cd84010422081431b825f007620bc74084ab24be0fc40318155087611047268e8f00aa0cc46d4830915962f0c056814b0fb9497e740825f0c6e00ec41988d50516399c73c872709164a92901c48b1ccd3a06740828b071a0e7c15185990b0e12ac5ef4e8184be18dc017848b24a20154740843302aa018c7334e81891611fc43685191b5206ac7404e29a4060222200c401051601fc1c6839f054616642c38e29249e12ac002848b16b9))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac1c6839f01760a7401d81c503820acc0898d5108061be40938a7b046e1cb473644038b32163c2c385951aa20a1c6f940ed9bca0aac6ba40eb8b32163c25b86b3071a0e7c05d829d007602ac10b85990b0e03ac90a82370806129c076843f086a394a076d241024e06fc07687fb02622a2452480b714ed1fee046868b948629ac05b8a6481db49040e181c501d9100e92081c3038a012c076c02d08060a1c0764403824e07140e08df90e5a04c408986f9126d08de10b838d073e02ec14e80ab0c7e29e497d873123be119434540eb8b32163c6a28d41049208dc8ef80eb1abe119420184b481d7092421f91a701d508de0e1858f0b0e071411b8d4d0c92012c210802d08c62eec6ac42378cce10d426d8d6725f608dc6af46b3a07618741c6839f01760a7410b860f0b32161c1fb84a70db202ac1ca86b30df20b1a359c1c5038236a205dc5990b1e12dc05581310cf900ee7338e151aaa02ac2cc858f038a070403786670176045408c8d85022612d438286f9055219f40028249046620ec41f918d10fe37d401d88e71d0a18a4219868a817702ec159c0ab029f16642c78131096d03b60e181c512ee25e401640bb9c2a02ac0e281c10176044c154867d0cce01bc6aa80ab073e070c1c681c5053a001414382491236247c119802d1076012c8c682b31c9902ee70a8d5501560e7c0e1838d072a07141628d850556248c490802d00920a74002828714e902ae0558d191cce1fec94085990b1e12d425b80bb0ffe02e470a40bb8156399c68c80ed13a6085c1cf81c3071a0714219843b080639346c8829c8157085c07689d30c7e16641cf81c3071a163c0e280ab08fe02ec94087fb096a12dc39892fb053a364435980b9029e122472488959c1a1ffe12992c6829f35446a28667029d1fee0e181c524d6364494e414fa436094c12f82691a8a35046a486830f8a499a05dc0ab08fe03b44e982170b320e7c0e1838d0b1e071467d84891a22364414e814e8157085c07689d30b32070c2c381c5015633ec68a81270ff6341c6c884a71a22485497d82830e5e002621a803d09b241b444a80090ffe02ea3fdc0ab0b32163c25a838d073e084414e8cfb050e085c07689d30c7e070c0e287310cd24bec8ef83f70d16103c3fd802c880718fc46240ab842e03b44e9863f073e070c1c681c5015610cc220844d1c92364414e84031cea231634c87310cd22b2c36b44038b32163c37084b481574a0410b80ed13a618fc0e181c501563544031840304a6097c6a28d411b221f7494e8d4d0e164112201c063038607142018d411b224a746a685ff81121fd48ad88c523cd100e03182170c7e0e7c1c68211006a0a7404487f50fe61fdc8ad91e1112e40dc6a68ae91ace1cc497d89ef11ce3512055c0ab0806097c1c6839f04220a742ff47fb8e5e266a2ffc1c3038a25dc5ae897916b646448ef4403815603b44e982170b320e7c0e1838d0b1e161c2ca81c508060a746f985ff249e4a0c10587c510b636fc2a78e070a6626645ec9271005a49b48ef45ff80c600c4940863f1fc6022470087f30e624bec8f08af0880702ac07689d30b32070c2c381c51b22129c20181c5038608240df85ff16ba2afc4c0802d00a608746d2815116e117fe129826913d63842201d2812156018c2cc8587038a070c6c884a7015600c494080ed13a6085c201826901121fd48ad85990b0e129c53581350b32163c47392130bee12d48f380b91c19100e03181c50386364401884030bfe1fec473921325fe38323fdc68300c607140e18d910c7e1f143ee870b20da36840ce8dc48bff1a0c03181c50386364443a87fb0112094c4c987c510b617fc6e288b51cc5264e0e181c11b3206740d58dc11c324b640c98e2d0a56198c75a45ff80c617fa3eec66d0d1917fe39790448807018c0e281c31b2200c471885ff04a638243ee8895080621bc8b486371af602e45748e44880707140e18d911c6207048f384030bee13cc75a8e810a5636740c9819d1b851f768ad92608bff07140e18d911c6208240df808916ba2afc4c087f5005a456c029821d080636740ad8b708157085c07689d3050e1f743f991e1015617fc4c94ae98e3613624c9c5990b1e161c2ca8df31bd2018c57487c510b636fc45a8e0681571f743f991e10fea0a1c1418031042e03b44e9863f04d2264c0558fe30bfe380439892fb15e3477c4f78ae991ce37924f7c3f70cd2070c0e2820b005a103c34545ff850616640e1858f0b0e07146c884a7029f4bec25a40aba2b60a1c1418599038606fc2c381c51be236442538e4907de479c2ff86391cf2497c6d28abf0156053a4c9c0631be2264c02989ee8fbb0a1c14180ed13a61f74031806100be38446f88dc913261f14029927493df06a46d247dd850e00c494080ed13a6022412982690fba38446f889eb9c6a1f143418dc9033a36923eec2dd059e09a4143928101da274c10b81c3038a0fc426c889323c2484c32f87dd1b22494c70047dd850e0a0c07689d3042e16642c384a725f6396c3ee88019c0239143418db68fbb0a0c018839f071a06fc1ca819d100211ac3ee8ad315e21cc41f682c70f8a37723eec1c3038202ac0a9814b080621ac3ee89eb13de158c39881931bb920060a481bf15d2054c0a8880093a716640e181bf0b0e07140e08d5f1a3e3a1473680312502) (ReplayFast.packedGroup 6 0x534212851b08dd21a648d811e8fdb01fc41e811f037e071443c88691776045406e80db16e20a0c14d88750fda236a5ddc8691776399a5b8c47f16e222da434c879107a04a443487f50112016c031805d80ba33ec0978d8090d304a441e811f0b3206fc2c785870b2a07148ad918d1a4630f48ec847f01c60a0c14d8869177637ca691c12900fe20f408f8599037e163c2c38595038a1924251814d084a038c237851905060a6c4348df31c06018c32d862d011212844394c3d907a480a43cc11f0d3220f40088051009e348c61e847f019621e48ad8b711c9222dc6f681290e5a3942691c04f002201fc41e85990b1e161c2ca8283019221e48c688691be62eec09488da90f333ec3fa8879011204a48528e6699f707140e0806300c201747088d810582044a61ec04f009a014441e81bf0382038408a8c3d0fea0224031806100be36947088dc9035249e471a4c3d907a047c8c68c3d1b4248ec6f6870b0c62086436c83090c8e397a61ed18d22b620f4317929f177636946f8815704311fb63f688688dcf1b9c4344bbb907a493253bc28301c5246e45b81bf038a038c14d8004916f128c726485f8b3206fc2c785870b2a07146f98e4909460a6c07144af805e486a201c83d007640ec03c8403123612bc6a28e111c4a3f8c70a44af907a00ec81d80790806246c5dd8077095e4a7401880331aa234f453b8d671a6e18cc0d1862d1a92217c6b544af8076016c075883d01121fcc46184af055a00ec02d883d0cba03ac04487f311864a6419a91e1072a01dc2c78e751bba22dc2178eb90a56461c3ca4bbb8076016c0758d5f1c3a3a8c0189208880700ec81d807901d6246c2018e6d1abe3874404c0310ffd100e41e903b0806246c08f8699007601dc03c805b003e0084075838d0b0e2eec32d921b24264a74018887b0c92355453b88970e5a19bc8dd880909b12eee41e803b00b603ac733872d187929de6af8d3d1a8a35bc22388b6880700ec81d8077002229dc0188d3d0346100c6a44a77907a03ac01d805b207601e43858c3d177629dc3ff8e1c987b39b46a88e67006211645e8cbd101112f661c68587179f46ec2c783950f8d2eee32d844701d620f490d4b718c5e479a405c80b1d4d246e48d844714ef1104742491b9cda1164733483d823e12fe41e8a7716e22b2c01d891b00f212fa5b8c26d04be37e225fca770b32163c5b884be94ef20f453b82331a3e2b2c1308d0696e320f448d867116e20ae4136825f1baa37e43258acb00760044114831d033a36ba5b8c26d25492b2e0278aca95e31fa495f4acb8c960a6c1134a75811629d2548c12d007529de53b8a798022011401d4a7794d6023c53ac133007529ae2cc858f133527be2cc858f0076266e03884b6823f047c74442a7808e05b2146c39f071a06fc0e280dd01c2013c14f4217a59a40da08fc11f042e358c146839f071a0a7c09989ea823f348c4cd828d1bfa00d412f89ef1b1a047c02e80890fee225c0e282171ac629ac02881bf073e0e3414f80e308fe0a9a535c28d1bfa395c31e80430b0e166425289ef1b1a085c6b1838d037e0714535811514ee348c226805d14ea022441887f50506456c8c680e3253e086402684f305fe36cc0f78eb122ba1b7a53bc39f071a06fc0e28045053e038a53ac28d04be37f2535c28d042e358c1cf838d14cb0a7c4f548318c7a010c41891dc949349dc8ee49ef851a085c6b1839f071a0a7c09789eb8b3206fc2c381c501c2036c02884a4851b085c6b185990386161c0e2804f13de38844f5828d1b22395c25292251ce2045481d812d1a4600dc3ff428d851a29246ec428d8b32163c25b80711a460a344f78e211ce227ac10b8d630252094c7ee805b011200cc0d28db325263a5a524ce7113d627bc710807700e63634691825323350a3610b8d63009e161c2cc84a5244a0a340978d8c9487039c25b49eb93d610cc10b8d63009e39c421f8435087a3a7c72b8e9714b24c44068833293df16642c789ef00f212da4f7c5990b1e12dc10b8d63038a013c2c385990386364425289d3825e489210bc0a9051a36344f78a43042e348c12989d29487388403c803a93df085c4f5c99b1a45274e10b8d2300c200c409289d30111085e1468d8d0152085a4e9c7f323c2239c738499b888239c24ccc5d503c1085e0388216932706043bd8de092f344945284977887e473248dc25304da387247dc66f06c923160758a70907f11047f14233871a0e7c11982a319f6348c14585990b0e3464255848b17bd08ce119883d8b32163c41dd25309691fee15691f90cc10ace31f8669230908ce01d828d19fe345403c8d0b0cce01dc6828cfb01d6007c68f825504660ab46938d190e5a10fc45b81371a5e344433782b30d3222e4695862d15210ace68f8d190e5a33ec2cc839f071a161c1518d2309560a2c2458e8e846733fc68f80791a16095402d8d150cce08cc41e884b0ff6348c00882b31c820b9a3fdc28b0e420b9a359c48510c90ace14182b28bf706fc0e0820285670a1c8038d0681d703ac159928119f5100e0e181bf006649ac2fd8d36856703ac09381231a3108de333843081d700ec03880eb1a66049c6c240eb823204846aa40bb8e2e277a01dc03b242a02e481d400989120022055c15711f500ee055839f072a07140e0903b00760b1c6d4403ba076)) (q (ReplayFast.packedGroup 6 0x12be201843314f2017441e811f0b1e165403a807100e6152425780eb244a19842518429000512be1ca839f058a07045338a5314da05f46e082ab1ae510a60e281bf01b60a0c912847f107a0acc318440394f229ac04842b38c7a100a09cc0d10da90176159800100ba04e408f8233029a42c4688862f1a2a196c41e85990b1e346443988c723c212d425b88e7025e197c68541398272000468f82b380ba16642c7899b25b600ea02ec139107a16642c7843300ba0acc2318a79085239b437384af1c3a12dc3f6c5990b1e2a4432f84b4895f1b9c0e281c100de466c6c48a91095e044a373c07500e238748cd8d88885310a453a86e68cc306fc0e286608dcf047c0df81c513de198614d80da885327bc219883d0b32163c099899b085118c67248e0d233635f2214c1bf038a037423f80db050616640e1858f0b0e16540e08661005a18c431784031be6001432d88730e5a231c49d81eb2462326421484b48c6316642c781c11c9239346f6865b0e5a18c433f893b118e085c64c92311c1a0b0425a46618382082c81d9231055217fc31884030c07392426b8e0c8bff16642c785870b2a37cc6f284d780de202a201c04310d10ace2198139000220f408f82331a2a11b415980510946342c912919b0bfd0176201800109ae342c09c8d15046610cc41e811f08da01448cd805d0bff04bc67f44d789ae20f401d808b1189135e26b811e8807047c20180750076135e022813300b9100e09c800104660ace68f8d150cb6082c219883d023e070c0df81c508da0fdc3248051094600b421280e300b6146c141829b1a02341c01f86e68273047c2cc858f02721cc425a41398002291c2338461023e18fc41e82b323d204e2159c11f0c7e1f7210bce4d024235f20f5c005024235d20aac0430c7a477209ccd151a32349c6888d0b086a136a02ec1bf038a036c01ac6cb01b9000608f8001006a10cc48d40358b32163c25a8139023e00040f58217159637c4336820b080618fc41e86990e6200d472483f70946189c0aa86d4806b399c094803500b6017210bc1eb023e2b2c09c8e1100c2399c09481eb0806047c41e8df1006a392425189d3207500d601a80890fea456c0df81c510621fb481b41eb907a04e401d80eb1cce085c02d801f0042047c000863f1aa200c404487f3118640ec03c8e110cc239d434c87310cd207ac36a421788fe135c01d805b01d604e4000883d023e3544159803101121fdc44b821689af477c23f803b00b603ac09c8001107a11846a88e6b006202243fb889709ad085e5748e748273000409c80310066085c94e926b1a6e0c4c3419268842f047c2018139006a00dc2cc858f042e37b425188752449085e565811e8273485409c811f000218fc41e858f0d321cc430186d50dae11fc2518283053603442ff87710cbe1ffc0948e15042e22da3ffc0631062225232fc1c503820b0403c81128bff018c03f88db1bda04a42ff4603880604e408f86030b32163c43a4603837e071406e86d301b517de010921682ab19a439886990c42188c0f58bdc8273047c000803b0042007c09c86990e6219a40aa81eb90be1a645ec41558076047c0008a77027240ec03b80790c7e1a643988063107a03ac04487f323c21b5403187ff0856477c6e0852f08c2386209cc063107a03ac04487f311861fd401d83f1000216642c785870b2a21e40f5807b243617dc301865f1ace363c6ee8155013646cc09c81a3100129de0008a47823e246e159921483d735e490081ea90f303ac01d80790ffe486c32f8e2490bf16642c7885f0e1121d609784b690d3479c8aa91dc90bf043c25b47ed88fe29da257c2a91015100e90a8001080619b4008803b023e16642c784af058212da201c403002200ec0278051005e047c000883d073e06fc1ca8e0d1bca3844031843b242a19a42578e15058a040c094808910621fd4141915b20720382332c58f072a461a201c061002200ec017811f000220f43f692150cd212bc1548403101639f4733866502523dba405c6672151100e08f8001242a1cc433480170c7e006434c80110076100c1c6858723751fb6008803b00a21fb421d844d1ccd1fb672484411c9912be00b80190c7e0e342c386990e621c245e784038daa035c36b421982ae054c523400180fe047c2018001086605348ca80010806047c219814d1ca611347424001907a000410c8e1d1cda202c3f68667095d202e00082191c3a0184201811f10162b2c6fc422b8412013c01642198002100c1158e53006e20f408f81bf038a39b403182191bf20a6c02780e30fda11fc2ff421980c608ac729880b009a36bc3f6863d00c600dc41e811f038202240d487f50fe638f48ad918d23c24a7c0f7821909e63a9c17f86470ede1d0c75588b52541202e1158e530c7a00dc41e81bf038a1fb404488310fea0a0c8ad909701c51fb60948e84845720f408f81c3037e07141fb864900a2128c0a6842501c64894141829b022a37e401a822b1c3a082c0168e6d00b601e403d80891b1237543fa87f3231a47848ee8fdb116a18ec7518eab1ffa202a115c035022a01fc03080890fea46348ee863b1d4e14642374001880601fc41e811f242a1fb4000802f006e00d4019885f0cb621a4094872d10ea128c91d8da1053608ac72f927b162121d60df81c501c60a6c6f68d950c92) (q (ReplayFast.packedGroup 6 0x1bbc1ed8b2699f70ec48994b278dde0fa437783d51b023adc84a904b047e33ec03d83d507b237b45938d9d162a2eb40bd8fd10f763f3a593c2d5164e399c5b44d818dde0f546c08ded980a0b545be4d818dde0f641c88ba91b020b5408a8b2706da020c0bd90471bda3c7a6aecf971aba189a6c0c22f1855323e27185388ddf39e46768e9f1cda3a240df86ef0c2e19cc338823d0cda453c5d491c10e6a1a8c08a8277191e453c917820b0212020c6c08d311a521eec6774d8185e6360464a46ef86e64b5c010820b04ee35143778e969d133a2408a82029d1307c473c8e9f1cda0dcc08a8d510ce238526a8c1c104ee0ae469b92d71a8a07b40108e891aa2163434c8bd89aa335449054e9f9cf2452437c8e7919da3a5e8b791c09d1f10e47a34e898022006c1dd821f053e0a7436880dc991f0eec6474e3184ee38c2742c813036d3a06320873c9cfb44a470048ff91fe1eb273ccba905aa30aa73ac293074500d601a829c9ce3041c47c4e6d87760fb2735cd0f04d63482733c08306da05ec77c4e6380e6064272fc66b0f95396e8ea92310545395e2ee84b49ca70e6414e4dc18bba3702728c67300f2090a726c0711c8a023a724c68d23d219ac8a74e458026044a720cd771f8528863e68a209c7b18343464605876218148994e3590a6205a6f6c3bb00e6023c10e8dec991f323c0474e3182220b12716c7730f7d389603b91d49c433adc84a914e9c3b0b2c162867100ea4b5a647d2dd191d1bbe4e986ef0de6248c6a8c7a31aa1386600d80dc9c2b04449174dc987ca3722708d24b25d9383613b8de093a71b144e94de187c63782704c5552275381e0bd834096e316fc5b84e0380e223e26f8ceb71be138062ea91c89bfb01ec87d4df9802208fa6fac0d90b864c126f9d18f0a9137c682584b89bdb011c1944de987320cc26f2c31f053d378637c917a9bbb0efc6d44dd98d461ec26e4c7030dfa35426e2c6cb0541370e3828d63097137066a485489b7f1b242404db7a27a46ea6d9c0a9039d36a636388d09b4b178c6d0c6f5096936765b480e9162936662f286f9022245f26cac20f1ab1363e24690d49b1b0e441944d898f4a09ec1d146538baa194a6a6c0d91a99041e08681069b0b0f3c0f04d63821e3c42179c1c305e644d2085c10b1ac5058e0b1910c94ef03a41e78a769b03034c0164a178e7e285a6bec3e11af7178c37a91869af31da419646b1a2b21ac20aec15d02c600b261ec5bb187935d620584a89ae713ec9114d6f8d320a7a083c107005935ae1cc838b073e07526b3c39907160caa6b1c10500592bc617a874e942f2bc40f74a15942a285c3134d5f8b5a16c45774d5d88f61a826acc2f3005935461dd913522860bd43134d4d8b86075a53cc78b14f135262c884b49a8b0b1c69b82ca93d7161c2cc89eb09553506028847083ab450c0ea83a29a7b01e442d4d3780f24b5a699c2f50745194e07481e0882310443b386529a5f183430487969a4f0bd41984d238746450c13d86269a3b0fe425a4bd987762f62688c0510849342e01181969a0f1d243134d0181ce05d447c4cff8bc61f0a67dc075047d325613b83bb000244e414e4c3d881612925eec0a105012f6614f8bcf86220e8a5ddc5e707ce1f2a5b8c16703ad2a46381862694f31e143134a778ba6078253ac3c101b20a8a536c0e909ad29ae37e8fe094cf0f7c1d14a538302174c0ef4a478b2212924f7c6ed0de2189a4e9c3bb043e25de13b829e92471bbc379862691a710d44694921886a41b20b2c5bf02c918c61eb863080bb10fc02e4573824225da166c57305990c9621f8324826f112c09b450d8896143248dc4391ff11fd632687f48efb11d43be422b8cae08aa46dc62d192902ae1d580aa919b174c8fe48c5823245aa3fec3a90ff922de03b9286916b019c8c544e587ea1392400c3ad100122562ec931e8a5f0ec429748798b6a4c1243ac043206d21ce32791fa83df01040f7486980e648e242fc06d11691fb62f287ec85671934159480380ae200a418c3b9213d202e2e290b8900316bc8fa47ff8a3e053414e41659596192c114816503ad1fde2d48153076207323fac41d0b86423224fc5af093d1fb61f1811103d91df695784a68dcf1bdc07246d39aba35642cd4661831a4c5a29cc53903bd197e2e9817d03bd18c689f83ec8c07179c1f387c68bff1bd4072452f8b62073a26bc17b03b512be36988d0893f02c40e7442987ce4a9a201c49b093e166a1a2c12f24c90d0e1a2837f06850ace02a8ffe845718ac3be42178b7611d455041eb80e623320e2cedd04923b6a0a7c17d02fe2cea076c1c3038a08aa02ec06f211d000681d800101da053c68a805d1a3a01dc682852f0b1e16542a485871a3217d42f68cd8829f017400080ed1a3a08cc41e81c1029e48c41548d1903d6342c68a843d09ad07ae0a7865f2429053e00080ed025e08ca076c14f14f220f408f81c3037e07142018433095e00ec91280db0cc211fc251828301da082c01687ed03d62462076ca79038a06fc257803b01b60a0c08f9225094611fc3308403086620f40e080ed24620aa42ff82b30c0503b6257803b14f2047c33084030866489425181c5037e036c141847f107a0e7c0e18395058a07ac10b80ed1242248c0164217880610cc08f8a79095e00ec91284a3085107ae10b82b303d5) (ReplayFast.packedGroup 6 0x32dc1e985d50b5e1ff499e8817225226640ef80e702ea4d0413b934585ae30aa9a1cce717520b745f5533d87721e7c108932f009e4cf4965801105260bb401d83a2a6830a7414f81330d4620f41d182f7068e01f47c8533f8b7a471c3d9533d877205441d487b120d21d442ce9151061d4c363e68baaa4070bbc0a89203227e0934986520385de0ea40a88e0124060c2a89fc3d302f644fa91ad1e90cd248d299dc817109e0ea40a887fd061a16743a887b2a673205c89491c8a27f44fc70042b1a252214c0f981db05620cfa99bd311154d4bae17792eaa4030e8c1a382c496eb48045ba4db7837e36da920d241175136de2e28db69c0f0f2c703503787b60c8a722c64f0ed502460388e4501213546011903686b70f9c0df87a1078a35420a0c35b02814cd638e8f56a6673b2c7d981ab1ee94cc63aa815b1de54cbe44082290c961ec2996c7470edd008e011801d0225341e89e8d070b3510b62168fd70f5d05060a0874b05f93bde17783cb1ded4cae2de915ca6530adc1b25327837606f455b4d4d87823532854c17b21514c9658a817b16f94c469888ce6a647075c0b9829ca633093c7aa513b879a44ea988c2e11751194e1e8865295eb054457a4be9974e084c5f4530d879a17540bd908fa11e077a93ac3e324e94c1e0df8216a5ff06343f647c98f924ba297cc4eb0b354bde2758546a5eb16fc55052f382ae3f0a703c82710ae381a978c3cb07a63212975c275074e1f9253ac6cb14e9381e177836b1c0d4ba61d587aca5cf0dac18652e187860e8a96cc64b0da947e61d491f9242d4b3e35e86cf14f10d061b58340a2a345443fe52cb87520544904d2090ff94b1e026816aa1170ea490b915121154b0e36491df0f614afe277874ea56f1e8c17d83a2a56b008c00a80dca567008c06e52af86d60c2a89dc5d122754ab63a887ac95eb055c57a44af878612ba955c3d906ea0fb28fcc15b23f14a9e02280dca54b182438452a38d8e1eba950c17d036933762e98cdca53b1d0c3c9529990a607cc19f8273045a0b12943d15103914a0e1dc87b29fff170436384751ffd4a060b78f74a4f70ee41f652778e86446c3c9486190a22182122c245039142a61e5885322520cfc0ed822d01ce0b1215dd0a91035028615d80a0a4eb214c0f982730fda04440ba82c5045a0cfa938c6a30e7949b61b58c809bc309cc6f052658c964992935c2f7074549a602792678c8a08a2932c0490451498695e8998a4bf0544302524d8c8a0a82920c36f18b1422e0ad908aa47716c43fe5217875216ac0ad81cc94a70f2c52952158c121daa5bacb7506d62df2856c27707c642b249ac0571269482640d885106153bde0c085d306823bdc0ef520390a2209a900c36d06de30e28fec27303e547ee05888fea3f3454418648fd91fa1fc43fe51f5802a007404748ff8b620ec447f852ea3bf0a8c14f91d9809e22028e6cc8119de1dec66c4a91a57a200237ec6fd15214706008816ca3674744194519b865a014c1955195804e006406d51918baa0f4c0ef518d877e1d942de87b693330f4c4cc518b8d0e11b28bec6f922f946168e08cec9be717746f9517b8c36184c3cb51739026209a377c56309ce102c8b9432f8dde0b6c5d4422184420cba8b5c27d20654566106820b058d43ee6b190faa2ab11ec55047cb8bbe1f2a89fcef7067d0ca6194909f044d44ee3bd87bea2731e9495146ff8dfe1c14313513589ce158c896c5bb0816148a0c1c189030600b2856c1110fda42b403d82c4a21b0ecc75350fb859244b411c802c9a671e8c69950ad85960b1433892d6814302848564d51a28617140df84811aa21a6407241638b860ef40b150b9a51e23840eb50b189da166a855c8272153204c0da509f8652193c1964f1188f61b7225dc47509761bb47884a6785e2299a84bd1291199323e2e98555191d423e41388130361423648387bea0db0fb41ec8202a08b0cac1c883eca0731bd48e2503780ee06420b0c16106593ffe98284a51ffb014491f490d88ea24327fcd231002248fa43ac48710e93f8e2dd84a49fbb0f241e88c848ddf1bbc5f548ff904223fa7e7c3db1af53c8678f8f0b04ca3ca2788c4bb0de2189c35b864d094914962c985850a493b7640b83d12252194a76dc5e72279397e3348e5e9d73138c29cc5d30a713a2620381b89c6316ac7184e75a46200449134e1991c2011470c4e3182a6073218bc399062e0a7a6a8c79f0c0603942f3866f1b6d0c9e1dd8327164f0a6c0eb46e98dd20fb2377c6ef1d1235445934e158f3e0eec5ec829f0b0e0c7c3db4d5187ae04542fd8807022a080c1eb83731c2a38c43388d50964f2c9c5d448078f3e0eec2e2880b09020c8418a880703ad380e9768e03011d37961dd83111ce92c9e5938e890dde0eec08a86c91b5239e424087b11bca1d7418f820d04f648ac00c86270de23ad636487389d63054c7e14eab884a0ba4028829c9bcb0eec6f287b09d130eec7448ea787ae0fb2751c3db07d93a267448ba89d3f0db46404e8987763a241ec83ec9d2f19c43844e898dde045410184810d922c9a742c5e3230e1f1c37d8a789cf30eec3b186cf0f6139b600d823e8e6b1b2439a4e3d8cd638f43c94c298162072a593c2d505c230a2377c6ef07ae2c9a733c3b1093d37b6134826d04a6430a6cec2511e4136067428826964f)))) (q (q (ReplayFast.packedGroup 6 0x95c96251f38f461e7c0b985250ed105e6219817923e6147c9d993b9088210ec72753b99a3610d468953b382f210cc8f9851f1a2e392c2268e68894b165c2c284a7159612928f9d1f30c8a10cc34986910cd24ecc5658738a767165c2c293b31006129a9d9c5970b0a1b2c25551f3a3e605e49d951f382f247cc9dc8d1a82f305e4038937c82f310cc0bc422387420e3c11182290c960a8a9e3d14d03dd35ce71f8e331c8e367c38f8d72a78b00dc99053c3872e0fb29e0c545277f1e8c3d086730f214ef621c81eea7771cb468d40999cd2116404c53b9888e39a2722c7a30f3e3912250c67f0942315a94dc7f323c24a6c46b4e45863e39129bec59726f94ece69093b31cdd4ede0ce8db0a36b136c75243358f461e843c887930a560cd48da53b58cde2dc29d9c4411d0d4ec63cf87a1195232ac3e68ca2a36b46d446b53af806200cc69d5379a6f21c529d6c48d23cd4eae28c8768a7530e5c1c783eca74f385c0378e68a74b1e943d1820907ee1944313437186e22c44759512f8cb6197470948b58c5e18b473041558cce092445a912f02a94e8e326912aa74322444108800a48718bc21c92428d031974340443180da14cc21852fd8b764bf4294539f82a60aec7184dc98f4237229cec3db0f8d4e6e0bd91c906d642aa474c47511d1476618f91d8a73301cc94847fb8e361fea908c33511862f8262bc06104a6022246bc66724211c46246803d11ae1c425f4cbe918ad2a562c485f4951b4e6454684c115294e6626784c9192141161d99044a67b4cf462b4a89899a134c54451c1803a4702374c3b50dd14e5e3e88bb8a72b072c9c9c8af0bdd4e461dc87b091c7167c2e588e31f8544ae2d9856122554af667d92bd03bd4e3e3fe92bd0cbd4e361dc8da8a7170f948a752bf8e02178c25a4fe18d763f8292ec07924b9078e1e981e287bf39441ef4b27837e37942c28b26985316bc614457380d215ca286c2550a1929ae13f8a6a9abf168c6af51ab875246aa8b5c10922d50bee17d92bea7130e7c00086a3071a0a8a3f0c11b0fc14e1e2ee84b681eb01dc07a538584c2092486552b783864ada9c1c3cb07a6302a9c0cf3d08963d7a9bfc3ad039d4d7e135826904ba3c5240fc20b103d42fe321935e9b3b367485f82531e5d36761348d9c969717342e785cb16954df62c684b6a6f7146c7f153798a320cb291cc07b247136160748d84a6ef047408c81211d954dd62ee85489d7f04a40938ebea6e7006c00880daa6e3157c6554d1189463442901c267049a432a770d2031fd204a47704d5d8c4e09ec6ae4b2787760c745934fe9a4063fa298bc5910b06149a3eac3bf0f6d0f7e3ea93172129062675b824307be062447c536f80c223d29b6c13f02d94dae124825f1e494d76104935ca6d317143db4b718b1a165c25a43bd877a2dc2477c2f511dd4d9e22990eca6cb192402c4a678382299a9b1c6c923194d8649784c1125539ae735826904da38fa9afc05125bd4d76106829ea6b7192c36e53598e2a12a29abc05109554d563518000a6a735242a7432b8c8219141955351824e3b3299dd33b151d4d3e32192dea69b054c0da4ec59d8a049c799534b879e302a18bc3bb062d4d2676593479eae123479d5345877e44743db51858afe46126f6cded268a09541358f1ea68b37b479482511e694d0e2e084a4865305b419451ff8c1a47fa793c3bd1b2a0cb4195820902b93c4e9a18f2704923c4a9a1c25f04a641ca52dc5c30949295652a8a411002296a99dc4c1152d425e84b88baa637032c01642978c960a5a2fec6090bf923be3af88ee8a2b155c2af8c9a8027004c00881128a17145428541618ebe0582691c3bb1a45363e6c790dca4a343f488784471ea541d6928811e8eff0eec3bf4f218c921072688c6491a212f3e41181de86330c645e7426f8f420bc498d426384c609bc83a824f04ce3c82137c26304de096479050759e1a096c8354263a0ea4cec12582631e414cee861824d1e6941d6843907504ae3c5299bc55f171537a6322864124560a8414f804d1bd14c962ad855f192d4c363228898a5330ef40df8d59a28635641d15203823a04847a94df58d9637d28c2c583096944ce2ad8b44a13f173c0f04fbf8b4616842cf8cb09af30cb43a18d0ba13e35e263fc5570ab6333229ac5cb0a692e9e00d8d0a85630f3c0de82b096eb1884307876e8aeb15d4673916f268a2ea25a9c3cf0cbd21564058fbf090115d62ba81fb266d15d662c9185266e07d45d38b75175a2c245a98c8525e20da42ba83b518fe0bbc0bd8855067d31fe116822f185e0f5c08191f090ab05441d4885510a6206499d913319e115d65d68bef04263214177836903ea2d4c9788b0907524c9c98683d7020605440bd830b2596213c2ba929896eb2c1463f9185266e07d49928b7524062d3a992d18519014c3616b82dd177931fe8c2933703ea31fc1da8b7d05de2c541d48b7502a23804412912910324cec8998baa98ff4cdc8c28ba716fa0bbc0fa8b1525e20ea43ce932716ea31fc992930d07ae040c94c83b926752e9e8c2933703ea2e9a63fcb6105a62da25d3cceb16062e9c5a68c7f26830da49015185a30a3162920c8031fae49142545185a4824612986d30d17594cf61b78ba6a30b2c14677933703ea0f54673918507724d0c2578ba907da1e7c5a78a1d1432) (q (ReplayFast.packedGroup 6 0x1b4c72a81270e160bae37282ea80bb05240068e4f094a05e43d287a30f3e1e8410486a3019a395432d862b0e3e19fc463805d12fa2e345c08b890d5e2d6c39b83352796482c73286a71c1d0cd60bc85850f3e164c327821f0a522dbc730405d801a033472a865b02f2393c234846d00ba182432787531cca1ddc19a8e0e8eef052498a93c11ae6067c6e34753801a033472a862b0cb605e4727871f0cfe231c25285970b1a1e7c3d086a716e2383c27ac0b9096d0176066800d1caa18ac32d81791c9e1c7c33f88c70d4612943d287a30f3e1e8402e8e6516e21a9c70784f524151a9e8f088c307e2081c5f088d70ef21dec3ef8bb90d4e2e6202ec00d019a39543158e4f0f4a1e8c10487530c4e19cc3378e0f00ba39723a9c0cd001a3954727871f0d4613d639e8984819b05e41048645019a1e943d1897d0c4e08a63348b70819b19140068e4f0f4a1e8c104872700830c945d7400d894a033448782290c8a033431a800d008205242528179041213d435284f30a4a4a7c722886b1c7247840d48d1b0092119c92c88991b9e217c74946a58f461e7c3b444f582921e943d185850f3e164c2948e9109ea13ec5ca8b9f13061aa43138687173508a6066800d0082052425281790b0a1e7c2c986a50c9e14a43a9865b04523a4427d8b9f17221aa49114229a642453411447539d0e3aa424384fb17211a960668635001a010425283f102f21e943d1879f0f42082446987531d0e121c5cb898112fe2e648f38b930d4a189c435870f0caa230c75287df241619bc70f8ead0eee2f823a9c8d3019a12943a984870e3e2e4a3a9c65b019a00340bc87a30f3e1c843a948d3a4e2033600684a502f21e943d1879f04120334745864b0daa1c2c3698e870cb61d4e91184f309f61da474846d38f4a1e8c5c583258d0e262431340cd819a47cc19245239d322b2c3694325801a0524066852502f20c9433b8469170613dc27d8e9c864b00340a480cd0a4a12940bc891b11a613ec5c1898308d611a44bd8918819b00342528179019a148c192891b11a618e427d8b83130625ec75089190ea525ee3d287a30f3e0824565864b1ac2189c34386d4923705241c78585015212240eb8b9102a62afa192c00d019a148c0bc832524864f1c46945238f461e7c3278768819b00340a484a502f216142c98529019a16342cb84b5041216343d185970f4a05e4327891b1c8a12dc05c83970f420e742918ba3176e1dcc3bd836116fd246e2b1856112fa2e045c38627098e2e2437884b48e53482c5b845238c9e05e43d2879f0a462b2c36a86dd0e160a0c3948d71024e0022394c7a30f424c249df87911c3e19bc8da45238f423a849848094819b13cc32d87292445003625280cd001a12245ca40bd8f4a1e8c3cf82090c8a189c33586870daa0252006c0cd1a7605cc2c98585017a148c252800d121f121c5ca42298cb61c7c8e9400d845213cc0bc890f1596358432d800d1235243e750865b2799234e7598acb1ad90dc631786391d5108a627981730d060dc446982290ea62b2c31c8eb291a71a0c32281790b1a0e5c3d0839d0b26119c5af8b8f252222642a7807106c62e140f68b7916661dec6f1475382f208a45658d2500c600dc8f581291c510dc63cf8487172e1ea45bd40cd9a7603343a98e86819b34ec05e84a509e6234c745865b02e63a4431c805302f21c8433f88c922b647ac7238f271a3502f669d8179017a033468d8063006e0dc46ab87531d0e490c467925b121d1d4e34193a886e305cc7488639094a05e43d283a10f460e5c3cf820915963a2c1b886450f52262c313866d0cd2385c1638e8d055a2db227ac79f0f522e321b8c3f10f3e3a1c236865b0e422e0c4bd8b8d170219fc3a986a7224d033605e8d3b00a60dc418e8339019a088a1b8c4a502e63a441b88e8309ea2e721b8c8d302e6014c0bc83a1071e0dc47438a5908ce2d9c15143719c723a2c74886390cb60dc4464915b1c8e3c9e6ab8133011e006c17140cd82de05c406691f49c8f00f49d648d38c963e7c9d440bd9a7605cc25287a50f3e4f3c2438489017a191446989191bb71b543988b70923319140bc87a50f46082475989190c4e19b43348e231a7f136c757491992fa260c23384f51d31234e0298a590c8a05e43d287a3041208a45658d25006e04a49448eaf0cd2189c0158919019a05b2114c64502f21e943cf8cfd1aca00dc36a873102524a246b440bd8912121c72380bd045234fc6b08cfd00c6234c9214d3f9596390c69281a3252e376a114d39916ce34fa05ec4870912391c029846d045202f48e8816d23ea04cc69fcd3f00da246a05ec48900a602f4047805b03a2246e48d8d60817b12240b98053017a183c11380cd0262358469a8069123508a6029822902e2192c00e92dd1ac9391e0b981790f3e3e7c18e864b06723acc6b28b6f08da4ecc066816e817b0e842cb808b1e4e02f409880a696f7391c4c087a50f460e5c1ce82090c8a189c336866b06c238ac75e833b16f534ee6d58d3b279f12945ca4d3b890e12246da8acb1a754f36006891a9c5f14b47175157a2ae17ba9e5d1e10f4a1e8c4be86270ce6239c70751f38c9e47ca9e4c71d0cf54ee63d187a10ce60d543c94b6f971a2e0c3aa8b6ea767012418e91f502e12a965578aad0f9e2a92962c7a91d513e7e0298f9e84af) (ReplayFast.packedGroup 6 0x200c2cb85850d4612ac063807b0e2a14649bd912b01b203449d280f50cd61cdc0f740f5800e015c1fb858d0412033607a914a80f7001c40180690b2e161435184ab018e03449d2805707ee16342c9820900f603345b841ef8f3e1e84094872715490336337854f233a01dc382811280f7001c034856508c2200c2cb85850d4612ac06c80c701a24e9402b83f70b1a164c104807b019a19bc2a780f5a33a080a066c58d072e19d42a281ed040501ee00393a50ca20fdc3d283a10f4616341cb8593241619cc165854f00f636440c3823e80d3147c02ec56305d1003612d865d02521cb4250400b855a014a003c00b00fe0034252800702f2392c02e8e6f08da01a47398acb1aa612241368b8080d3001c725805d1cde0034005807f08da12940bc85970b1a121c9e28b8122b6096c4648e1309ea08ac73b405d8016001c7258037001a12940bc82090c8a01a47398635090e479c43788d500ba0a0c07a80cd1ced03d638792b080bb001c725800d00d239cc243800b006e05e431a91e710d6230c32283ef0f4a1e8c10482c314b20064313866b0cda017473f8e131cf6095c18f8e368017003425280070412002c3228e4b00d239cc2438b71019b1e943d1866913ee189a034c0071c96191400684a502f21e943d187a104122b2c07f80691aa639dc24489f70c4e19ac3438acd1cfd002e0038d17001a001c7258e6f001639cc0248179019a354c07a8e130a1a360c09bc0710bf103d633f8b70819b1c7c3178711118a033473b80b91b05002e0038e4b0c5e00342528179159603fc0058d530e160a0c01e8489108621bc8ad9169119218dc6c180cd017239dc32b867a819b384c8978255026d02f62cb858d0b0a164c291407584d638ea02ec6550cd219ac3368e771cfe384c34b873f040e1f7a029c253024601847b7400d800e39a2005c7a50f3e4d6a003c179001a014c02e80bd1d0e196c31783711d22002c745800700ea355c92280cd063a36ac9de915b11924f22066c26b1c7101d6252800d00a6017405e8e8706e23a4400580071d1618bc32d81790b2e1634723915b119201d419c831d1c72096470b822b09ea3a3203ac62f1c8e456c464848d1d2216143cf85931b5614a427d8bd719621aac33d400b82f22b2c325826d04d6095468d8e391c2e012498a8f9f04463a4c0668daa800f0a0c029805d017a3a1c31781791d16001c74686970e1a002c6ab848d0d62391a005c05d1d1602f474380071d1a1c3434b800d00a60dc4748862f0cb60fc40bc8209009e1cdc136826b04aa346c71c8e1700ea4c54749873f04562324463915b0c0e47840f7800b122210bc42f8fdb1b5614ac6e78d8701ea023a003c05d1d16003402980bd1d0e18bc32d817904da09ac12a87211a3638e470b93150ce23a4c15c8dcf0cf6001c42f437184da09ac68d91b91c7102f602e800d0c8a02f40b986a50a4a391471c826904a2346c70b8467095902f602e8179094a19141b880691d1a2b2c6ab885d1b0e1e943d1858d0b26082405e866d0c4e4ea469e87c51d26373c2a78a0c817b017474884a50c8a0dc40348e8d0d46014c006817907420e5c2c287a10b26385c16382ad04a238e43418dab0a5213ec6118c0d135e1eec05e437196e2017474586450f4a0e843d1838f072e082433486270032296415183ed00ba014c2c2879f0b261a0c8ec8dab0a523a4427d87a914090176029800d094a1e943d1820916e2017432286690bee189c00c8a5900d20e841c782a306e2121c4fb4371a6fa02e471182531a4a03c609688e080d31e943cf87310da90176029805d090e12240348ea115963582034cb7100a60174244837080bb2dc400684a502f21e7c03480ff00ba3a849be80b90e4e387c65f8c9104a211b471f91b925890176252806901fe2dc4029817926fa02e402e884310d621bc8f08897024e239c26c871f1c4501a65b880690e7a2b2c6b080f100ba34d21b8c5970b1a12dc02ec00d01720dc426f826d00ba343226fc25500190176038805c86e309546a340f18b2e163452140698e162dc402981790b2e163403484f501e23a8470f8635259a391a078c05302f203c2034c0530e1601a401e8b7102f2192c078812706e2362c05c8e1e86e3014c00684a502f216143cf87a10b26094c1288d211c7e46e47cf83711d5214a46d891e709f621bc6598cb1112e1f3c26f40f18cb603c2034c0690236248233fc5970b1a13d207fc7a50f3e4b62066c2ff142d014e25287a50f3e014c72a8645019a376c72c40cd96e24df435180531caa19143d283a10f460e3c10486690c4e006411382a300a6395432287a30f4a19a405c8e0f0bee00341298d1300bb04b433e40539c9e00340bc865b00a635fc353887f119e05e4135826d0e5a38cc68991b9116a19ea029c65b1c9e00340bc826b04da09543968e331a26383c02480712372216c45a8e650cf6231c8f091e510be14ac6e392ed06a603fa006c4a502f20034727805d1b4605cc0668e550cb622d40298d4f1596396438f867f118e478435383451afd1a9e03490a480a70334006805d1b4605cc0298e4f02f2049c35382830516401c72c40cd801a12940bc87a50f3e082432280cd1cb21b4c36a46a79cc2393c72a865b0e5a2c4419ad26f119501760068e4f094a05e43d2879f0412017472c8acb0c961b7436a8d4f0506))) (q (ReplayFast.packedGroup 6 0xc4741804102e606b46d540418016018471c8007274a19540bc8e91008209ac5884041801605e400393a5126a0bfc0188e831d2218b40208e8d1192487c3ac873f1d2619cc73486331c2d0186018800b1d06001c49a82ff274a194440181790b0a164c18f8f9f1d22149c6d582e909f2088c743862d0082102403040418ce219bc73493a700823a4a030ccd1173a1c5c12a8e8d0ce2385a02bc7cf1769014e65587cf195100ce38e8540806300c400580331d0d00c60188007126a0e3c1ce846106264de2019c00b00a63a44316803280a7001c32887a30f3e4eaa019c6770062002c00393a50caa24d43288179071e0e743a8832d0a3639a48f68d1b1cd6018c93e40318016001c49a831f1d2200c49d280330ce63a4c316873f0f4a0fdc3d1865124163a34336865505fe200c0bc87a10e261eec33d88c9243e1d6427982e923da102468d826d176500c600393a5006619b401840338016001c9d2880300663a1c33484610a3e153434940338016001c49a831f1d22385c0bc862d04aa1a044638c991cd100c60058e86801b2ecc3e78bb08017001c02b85970b1a002c0188463001900c600393a5276a16342c980330062151c5d1403196e201ec018800700c24e92019c07b0062001c9d2803300c2025402940618ce20262019c0750066001c034865107ee05e43d1820917160254205805300c227bc07f4075800e00c403d806910060a0c0bc80bd00ea1cb409382ea80f700cc00580070ca216142c991b900f502563708b7080c339cc29680948067001c32883f70f4a1e8c394803280a739dc75d852d1d3500ce5b8800705d2194400591ed006201a440180331d32386c365872d04aa2eba019c58d000e194400591ed0b264e94337854705d200c40348803072e1e841ce803300c2014c7cf83610e5a02645d78ba316fe2edc365877b012900ce2c680070ca2002c8f68593274a19bc2a3803107ee1e8c10489ef006501862c680070ca2002c8f685930a8e0ba4018806910061e8c3cf84f90ed2018204cc25504d6382a029cda71b6a36f40298d9a80c339ec7598ebd1c56014e365872d0a5a09545d040418e7e4a54910875880671cb45cd8ccb04aa38bc7094031801601a400393a50ca2200c1fb858d0b0a164c018846508c63a847378e9515963584093803323723e7c75485271b620ba427c86cb0082014c337937d1d5a151c29681311535014e70f83a1072e0b1c752871b055a3072020c7a50f461ca2019c00b000e00c423284631d2a39bc9d2865107ee05e43d287a31c7e00cc3948e1e8067094490c84db1d5a19bc7524031800e002c02b85970b1a00364cd8092801701a40038651008200c47cf8053001a001c9d2865502f239cc7378da7159619a433680331aa639dc0058e12801b014c003865100623e7c49a831f008201a49d2865510060a0c1fb81790f4a1e8c7398e7b1b4e2b2c31680331aa604a4136872d001a026470988cb2416212c73b82e724c606741548d831b960d4c82540538082345a018c0411a2e0104003880305064e9432883f702f21e943d18129006219b49058e6b1cde39dc3968335235100c60948041000e200c14193a5006239bc71b8e130cd209a403087fb1ced00c60208069000e4e9432a81791ce62b2c6a98e371c2600c4396805300c223d41568e7f0cde39da020c7a5000e0fdc3d186510e52001c9d28041026e4eec38d8d210cd234a209bc04100d205e4094872d0e3604dc7578e2703de2b2c4048246826f001c9d281790cd23a8470f8acb10123582020c179000e4e9409b8229025201a432a80410cd219bc7508e1f1596094c103921a808304a40318007274a19540bc80411c3e389c11582692426382c43d8683112e366c57481ab08fe386c230851e808301a40038651100605e43d287a30412094c26d8eaf1d4a010428f86cb171108a61148d20826f05e409b82571a1a34a412a84da84af19dc00393a50cea01a40bc87a100c609b41158257025202240188247159634fa12bc7f324224a6a123c4db1ad108ae0348e231c4e2b2c41f8d46826f19dc0348007274a05e4337813700c609b41158e23159604a41038bd08457001c03193a50cde01a4123806302f204a41158c56848f19dc003865102f200cc1038acb012a36d447a8f9f1c8508ae0bc9272840f001c328817900624ebc7cf8206826f001c9d2866f126a05e46868d3104aa01bc47a8d0f063e34b48d388da80d3001c9d2865502f2165c2c68069044604dc690871f0c56345c25a86711a1a09545454137800e200c35183a1071e0a8c00380570b2e163409b84b68447001c11493a4819b132465e40698d46033403442079ac2351c6b8936f1a95033600393a5045203320f7c2531c4d0336003865107ee1e8c10489ef0e6d01a6034807f0d46001c9d287270452033207ac52d1741033623780070ca205e42cb85850b26147c38a8b89095639ac8ec8f9f048d01ee7cf852680d304a4034871f000e09b406688030d460e841c782a326fa04bc5374069800e03349d28b710cde19c403d846100d205e43d08e6f1c3e3ab4393825317662e843bd91bc819b001c03d846124e101ee00386a3274a05e45b886690e7a4ec2034c6a3000e4e94401805707ee165c2c68585041201a425580d1018e036403d871526f6146489580f50cde033207ac00700d2) (q (ReplayFast.packedGroup 6 0x3fc2f4802b00420fe401380df128e25cc1b88113138212dc07485dd0d4d08a607f822b0df207c41ec81c10bca0ae426f80ff004200641fb879f227a16f41148731011e11b434189e284530ee43cf82b9045217a407f80192722198c915906d063e19da331c2b90bd218740138281074641b418a8b74857307d407f8635026e03fc11482070b9a137c33185e907ee037c4b0896f0cf6154415c855b13c6280423485bd0e6241a233dc5ef0cba22ec4e69129096647244e846638bd2198c06f862c89bf08a426f89f70992250a31ed3610992133c4eb44df81fe137c2fcc6350bd213d606f813689bf081c2f5822901fe18d401580210032009c09b89f70df204044dd881f09b326244b084d9096619dc16789a489b325bc015802107ee27440c88e0102f60db41178825209244fc40c848906f2073a266cf6d09123fc2103c20701fd12ce1d984f48813156c20443718df203fa19ac5cd0cb9010e317804304c237ba114c0ff06e208aa09bca3b0f9e28ca07fc3f907ee08a43d0813701fe17049a186a30cf503fe07f834c826f08a407f8335026e2872205c12f00750fee30e860f0dca1b62175c2eb1452269c35689fa869b0b0450e433584520cd42f1834d143a1364160c3fb058228a21fdc7d314490cd619a810104521c1c11480ff0da628742a883fb12c225bc2d285cf0bdd0fee2f183f9096e039c45d9129137625bc1e7909e866b250c114870713760b6451242c18fa628ca07fc2290da603fc2f985f881ff176c1fc84b70042102c09785f3007603fa114ca25066a185c30e87090552183c1fc82290bb216d40f784b70d460b04000913d0f3e1b5c141872f000e0fdc70b93a71c9e39a400286670492010c31e8a48845328743e883fb022a0cd4114871305be26aa1fdc6170c3a1c241fc8943020612dc2ec8a1d068f1f4451d4335868e0cd21b0c4cd098227ca1a3c61d0c2e0d84259858f0afe1c243cf861d0c2e183c01083d7077241a436c827707460fb4162834725ad0d8630b861d0e120fe425b81030f3e0d8489e85b709b21c4410140f387f20fdc1fd80f30a16137a38bc00707420e3c14f471387f20fdc2e180d9094d1c461fc85e5022212da387c6170c1e1a32369c6d30c2e183c1fb868d08d11c3630e860f07f20fdc8ca84a709521b962e086d684530fe41fb82290b8212bc8ca84a6886310c449d84c913e51b4e07a89e28863131c21846b18b4a1972353c193142205f47e646a58d4a24ec26789de8d4b134c266892a8d372a342638a888d070fdc34190d108721a5e2238f3a8d070fdc87081eb21fd1a0671881531d1119fe219867e8a4b0f94292467f8ade03d233dc0010ff119de1e185970d924cac5ba45f9838217e2030c26100c119d64c489cd04262692339c38b1d45198e2d185a113f519762f788af2355196e41185ee8ca30f3c9c7463786da084c17792ca8c6b0fe46d2463381524dfa316c5a50b422562315ca25134a0b7c4a146079b1a0fb206fc80b09021b241e285c503f6037c0eb80210c563a9c3168633251e181a319c80b03f60f142e280df03ae136428e85dd0ad118b631692ef01e918b6495899105a226b2315c80b078a17140fd80df03ae183c01080190c424b4407a808f13c6181e1fb846a8bf31e8476d45f78d8e12022cbc3c30d921ec21b8c5c106e1163690b8d770a01033e06783bc8b0b16f42a0c6c920d114b6430830a8a4b1bdc16545238d9225da290cb2d03ad14367688f4109123d5a06fc019004e4e346df80de89f30f140eb44f586e6420a256c3b30959137e2de852889b741ec1298f1a89b31e7c0df85c5227912b6178837306591296178837307aa0d7a250c9d7098e277a218c4d3125d10be07381dc881700841fc80270bc645bc8f7440982a64e521b8c3f907ee42ca19cd23d067200841fc80270afe12dc0d786f904020dc219cc2010bb200841fc8027096e0ce48b7837183f2044a19cc5d90bea16dc19ac33514520ce451f436180420064912803a869b06fc2dc80fe86731f345194335944a1f3451d42eb85d627cc357899e85d71aa4355899685cf098412490cc8587175c2a442b98abe2872135c3d723e109662db82578bae17d207ac0f50866008400c8092848f198c218422b94661f3c103cfcf147503d607a82068453187430b860f0c42088c50a8a21143d088e11187d10f9e28a2111ca2d0fa628fa103c3f7040e3cf47a484351ea5081e1fb820708821134871420787ee43b421d90fc83df16d489041af8bb2347207ac0f507ee06ba0f5c4531d1d06be0d78f39087a3cea0d7c449086e3d1a07ac45101e9069e73380b10a4104061fc85e5020105e640d88a109fd040608084b682e728ec09bc3f913ee131c2f18da1144903fe3d085db227903d61fb8457088a438205ec0451a8102661a6930a812b1a6434d82ca80f7182430986d880eb055c0a88ac080d32dcc0a98abc80c3097486d4041886a4b3443a40318d324a9436a400b8b6e4a0a003c5930b1a1e8c3d28179000e0fdc4018651274a002c0188e8300c238e402084f305d2088c743826b00d2482c3398e691d1a102474985470e2e03d2034ce1704d639a49d3921911e23a4c3378e8c8083002c0308e3900623a0c00393a50b1a0e5c1ce859300823a1c335866d0a8e0d840d381ad1b9e06bc6d581eb1a35010600580611c72) (ReplayFast.packedGroup 6 0x261c1f5802b1392217c38d81310266024c219846708ca0dbc014801702d6082c03382130ff240347e2900902aa403a033c20b041200147ea8ffb20d63e3c83f90850556019c01c84f70fc1217e1d9898713920fac1db83b30416082442f837104a209a4785485f8052005c0b5820b0426092412f87f91dc521762d888fd0f59216e106820f076a4d749aa83a29087097c1248f2c806b0ed400b820d0412009401a935c907f1dec1a0482385de422a40fc0831de5095e2d982569013202440f901b089a404a40fc43b08824052404cee91dce10d477547fb837e1e7c1e291428ff326340a8894c8bb7176c850434185de0d023f9c6b50fe6461c2bf858b22ba0e2c35047f3870e0e4c8ae85830d4106be31691a483530f7413b82cb037e0f041d182f705f206bc06180d30059068e9bb8ebf1dbe048c7b5419f833e3bfc82781a91fe9067e0cf8eeb034640420cfc19f033a3cca3efc2cb0c560b123e5c2cb22b2042a00dc01b002203723e2c5dd0ee119762e785a50abe19723dac79b0b52218a2bdc4910af613fa3c8c27f1fc11de63c4878309411dde2e78d848e433f0c390865e835f09dc0d7476984ee45d40d7c2c5228206bc14e475984ee030c08490328ea7176c9ce473fa2de301a39bd0ab03bd1cb61df87b28e531f1c38791868b1b16ac0ad858c8e4f05f464747219142209a38fc7010df6128214cc29305320e8a38dc017003e023a389d18f248d1c4621f84d523ee429200cc09d009a006214bc803052e12a2387c66f22ba1a6426c470d89c6172c29b46ff8b9e2f3c2f7426f8f2e09bc3c8423580a23444212864d0f6d006600c82348dfb006469146e58032357236bc01926891b4e00c8d948d6f00646ac46a780324a62352c019267d057600c815c8d1f006496741838032060a341c01921f519fe00c86fe8cf7006437e44bb803212ea33bc01913dd19d600c8e708cc7006474246598032358a083c019020d195e00c8dc282170064085463d803237220eac01903a918d600c8d6a8c5b006453c462b803236b2313c0191f2d189600c89228c4300648ce461d8032447a30bc0190d6d183e00c911c82bf00640af460780323e422fcc019243913d600c91c689bf00643da44d9803246ea250c0190c4d00b600c802c88630ecc30343fb8a3648ca183c04b083d0c1632c86571d750c0e00383031bd638141838d9686070c0c18283091b3d0fe6003826104aa379a1fbc7a30f3e19349d54361829218121a6c2610492387a1a3c007069a0d1c6ff434d85120a1c6b243478516350a192c24904be3432175c66b0f210b068f191dc845718243c8422982a6072a111c3db0f9501d600c80c1263501a603a8068835f00643258dac81db0064076803a82e7005492440ff81fe05cc7d984871f5505ce245848d21d903fe8888fbb091243e2010c8a11119006600c81af143a03fc7ec802081e70f54079413786e6467a080c3db24f5009e1eb9148803306bc50e8027003203fc75a40f5875a38c2079c3731fbd037e06f908904d23c5a06fc25d04be3cda05dc3d30cbd00ae853825d04c20924861402784560b02010c3471449006607f801907f212d42f18021035e28740138a2480431c2c315870b003202ec09983f700421c3c236402193c6006401580bb01fe008409784b8804300840158019035e287430e86170c1e0fe41fb870d0d4a170c1db8a5b17861a0a010c019005602ec01092da81770fe41fb84a707f612a2015c1af143a18d400c8027a71a04da00cc1af143a03fc30e860f07f20064013863d096a12e408085e30bba039c01580bb0dba037c2b680f51322275c4f4896b12aa2a444cc40bb835e287400c8027005603fc39c402b86c21282013c01901fe185c307802b004e1ce43474027835e187430786dd0032278c07a8027000208a433f856d0bba03ca015c61d0c1e00ac26f86d88057009c00c80ff07ee440488b90f1222610e426f80ba804f1a8c07f87390d4603fc21882ea8033187430780190db206bc07f84310699006626f802b0032183c1138005035e2874111802701c603fc30e87390dba0c944fb89a512c219d405b886702e63eca192c0190c1e089c0028467064a12cc33a43258c4a187430b860f0042188496b936b064910c68c29068844706bc2fc8a1c82e7156c500402b835e287421881fb01fe12e408183f9096a17942f191850c3a183c11190690db200840158019004e207c0d78a1d0c5a05cc4fb84d91375088e07f861d0c1e1b7439c8222886303fc1fc84b50bca178c0d78a1d086213d40d7820289bf03fc39d42298f3e1e840d781371439081e21f84591e7106be07f81ae83df4dac00240ff840e28740ff8207143a08a42da80ff03de1b2c1fb83f9094e08048ca4229845227da19cc25f0492098479442298cee137c1038a1d06721874307801907ee009c2f985f10402037433186dd20ea44f411480b70162247a114c3f7045235942438d4e8cef137c1038a1d0672006401385f30be2080406e89150cc6259430e860f07ee1b744a790750d5e02cc6b2913c8cc7008401d913d071e0e84003829c89bf081c50e83390be217cc07f80210032009c3cf88ab227a038c01d4371a0d6094c78642cd9f42093c7da42b989c6054c166886484530ce46aa8d570be617c489e4207857217a411482030452081c3e782b909be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1940dd80b109222224448886510421754297897080cb1e740ed83ef07ea0fc41f987c112a606f42ea808510ca220c22e80650aba256a49cc95108fe076c104820103fe16b449c8929128228c40d3895e9273076c4ae89631f9e24e24b1c4c51f9e27724aec20908fe16b47e78a27127225740d3c3ef07e6069a23bc477027116b62d689630b5e27e248dc3f507e2246a3fac80b078a1fd2430c21710c2258607e840a92b3283c2ac89e492ab01448984951912a27d24a7c887128d25362ac8a0a92971314489494787de0fc4042845c928713144ec493f8baa219249dc1db13ba2794455898e926f123c497c02109f924a626184cb1251104e2099136925716dc2fa491b90f622a429b49118b620fbc1fa815302f21fda47ec89d09f923d66bb8e3091ab0fbc1fa891083b707e40ed896c8f8307e40ff894a8f6b08244a441db83b616dc48d41db83b628c40148a0b13fe174c0de83f507e615543da88f483b723f4518879b0bae17d42c0859d26ea05d40ed83d30baa248a0edc8fd0f82095c0ed8a068f83175c2fa8b2d0b02491c2c18e5711aa1bec3e081310d1e11ac321846e83b723f42eb85f5165a039c2c0937502ea16e4518895f0fee205c89481db079e26e48b78a38924706f41fa83f30afa20b40ef48f5915223d248fc9131b0a254438390a291ab48f48b785430b02235208dc1bd07ea0fcc2be882d1042078408d81ce8b5b16c42d68956923723f491e491987ea0fc40c08537116220b452948fd8aca154450588fd121e082451c491182a613fa487c5d311ea22c441680ba91fb15942b388fd141615442e9890f1222280c2d8891583fe256a488c1bd07ea0fcc3da85ab03fe258a487c5d311ea22c441681bd10f60e0432f48fd8aca23f42e98a0a91fb22a42a88a0b11eb0fd41f8817d0a6d15c62f088c08a0f020c1b781b88a070ecc90742e78a0615c4283409385ce024a478c2910631239e3af8138918f0cbc55448b984ee0e2417b829f2282013c01643418ffa38d41a0487b87e60fd4431485f98b2333c3aa8cec90870134959816c8ff71b2c8a9479187b60ee42e086e48ef3094c12f907c8e531ca465087d319591da679882511e451ca63e887cd193d1c7e2ec81d2802f005c3b4470f802e231a372c0170e511b5e00b87fa8d4b005c421468f802e217a33fc0170f21006600b8018835f005c0d7467b802e1c7a33bc0170ef119d600b870e8353005c0d44075802e01d2331c0170dc9196600b86d68c5b005c6834627802e1a920aec01702b9189600b887a8c43005c3474183802e060a30fc0170cfd187600b867a8977005c25d4619802e19da30bc0170ce9184600b86628c1f005c32c4107802e041a085c0170215181e00b862c8a47005c313450f802e189227cc0170c4113d600b861c89bf005c30b44d9802e183a0afc01702bd128600b8606841b005c45c420b802e13d2104c01709bd071600b84d88273005c250402d802e00b200fc50f0f65005e00b801f0f3e261c30c86110416082429183e90d1a00aa00bc01f09f2005a012c12f0589007e00b83b5130e4d74351883d041a00940ff801e806b0714129825f1fa5007e00b83b5130e4d74351883d041a007c01a89870272187c16a82d7126d0976128825d1e1500d6100803481370efc3b740658b6648f2007c0650136003a46dc2f720ed235e27488e891ab2cb4475854891a716f446448cf878a4da2464c6410c7e1eba440c31f1101065e00a8011032d231e0e186072711231615088c3926a12a2030c06100091da61ee8277058a08e43cf83c30ed2181c0e1926a8ed30f0c3cf83dd04ee4e248d187688d070f74341470d8aa61c3214cc007053108a62d5822883d7112c0f5418981720622014c5b3005122d602392ec915f0ed4753413787aa04da0f1c5d503c518d61c98634911b001c6f3487f800e342243dc79f1b6d21d61ee920090df0f049914683a2b21a0a0c4c67103111b9633b86e4900f06fc403486b800e379232bc6190cad058617a81608633001c18c466387c2198a31ac3a10c69218681d82168f23177c8d787910ef1217e2ef87790f8d216e5d787d1176d210e2ef87fb87720f6c39447f985f21d3a3f0c4e70ac64dd23b5c79f260d1c6e13b8a7489f30f0c27c420f81a23712106c20d041e1e841ed83a28c471e7c970461f937a26cc3e689c28273187c308820d04120a7409c935c86e30dc4124825f1e3d148e42d801689f31b249ae44f78786148a26dc3a9093d0fe6791824f1e95007e1da820b004e0f5c9ae885b24a6007a1a6c4e30b190d1e1248261219d0a2e2e791c88513170495142578ac2095a071c5c509f1005e00b83d7136e2684167898681b7142496040259432009451740298ace48f2012c7cf146d005e01286190c221a3400b89871342082c10682db059e24fc4db82c5058e1cc40978346804b005c4c3801f841608241fc834d1bf5005e00b820d003e083c012802907721fec1d1800100761a8c46880e28053268427b8029041a007c10783a3037e036c01d4029876e0ecc27b802901b6184431182090ed6136c145828881b7005c012813301b50a261448f9c89ef217c105820d041e08241d1924f130d136e3d48a2e80530004014914288cb095478a41559086136a049d07304aa42ba033d0b704aa41ea014c3b70766082c00b801f0412) (ReplayFast.packedGroup 6 0x472206ac5970d9239e43ae86190cc61a1c39940658bc61242010c06503b616941f983f5004228e42e681bb0f3a219444e848f1042056c3da938d13ea0fbc40089a30a82165c2de875113fe1c1c27e40218302008437a8a2280430f6c0c0815b0042076c1de896d0b9e19ec30a861b07e21a3c4ff87651416035448c9283139e181c0cc43bd87b606040ad802103b6179c1c08603092227d43b98889098e0ef41918a0a877b076c2e583bc86471bec34741af8ee60c8a0c0c0210d421fcc3da83db01ca33fc34781af0ee625b45058181139d1fce7e7815b271a019451c89f5091e20844008eb513451a863508fd90f6b28e444381da8d43184c30d815b03b64e3427a87f3272241a43a885830b7a1a8413d88890f6a173443d48898e0e076a43dc06503b616940dd83ef07ea0fcc3da879d10ca23f44ff47b580ca076c2d283ef07ea27f450389a909fa35dc40043f18772189a010c1db004217b4305860900ca16941f783f302b60ee431389ff01aa4e4435186cf0d9a268c1f889f481ab01940ed85a50ea2136406a89ca82b72244444402180422244010860b0c120ee429a862709b2056c4ff40218c16182444483b90c4e27fc010939109b2056e0ad89ca8043182c44486090772189c4ff87b500ca1b3c36689a313ea02dc0a980208f6b21ec3da888983b628c43e98a228f6b21ec0ed83b91446131c3da89f490f7076c43d84c111221b044444891912228c243dc89110f628c2448c1db0f9e3f3c51c488993c21a2439e487b8c16182403283f507724e3429a86270ea213644f6858d138d1ed62e086cd22b914d63609390891f01940ed85a503760fd41f9879d0b9a15f21f8d3a1091d0ef603281db0b4a0fd41f891570a6906060ed85cb07ea0fc40c0415b83b6019490b815b103622841de476b88ea473a06ac0d5114a208490b453b89d62bc2282c6eb0fe5035603283ef07ea056c282406580ca035450d453988ea395a24bc5e109f207b20c0c18114a6470c29d40d581aa257a0eec66b0a721a3206ac1dd092e1c1a062c0c501aa00b229cc6410c7e233a24bc4971462077424b887b0f6a17343ce83ef07ea0fcc3b589f50b4217b424086a303e2123c4b68539111121ee2ab8a0a8f6b155c5188a390f6a282a383c55b13fd125e3e784970b9e1e6c2d181bd10f620943e987070eee28e47e7916f13691d96505855313fd07760ee81db0f9e07740ed895f146207c44b68765271a221e3e88a228ecb27d40de85cd0f3a0fd41f985a110ca22ec2f784c90e0f07ec4a043bd87de0fd42cf84fe82cf139c2df87070eca46340b383bd029a14a2441c1750a9d16b62b1924683bb257c2d681dd146228e43e0c5c50d491ed62df86a48e0f1714273876502ce158c29341dd83ba282a2ebc5c5056516b651c81db0fa63f3c5114539837a21920eec95f03ba05f424b41dd83b607744af849783e225b2248c5bd0dad0e062f3879083bb0fc41fa85cb0a6e22c441681bd03be0e0448d859d0b42168c0ee445d8bc61e420eec1df079e46440ee8a3901ce0acc4df89f90bc6460a159c5e30dad076e0328a1a834f0f142e2823501c6015415984250c92233a08dc22f068500861f783f507e60082032c11b00ca076c1fa83f103fe069c50989e703f208044ba89490ba605f42ac8537115a22c4443882d128e077453b84c509a2039c4e289fd145617648be41a783f225b43a98773041201940ed83f5034e283c4ac817d0a720f3c8b789be834f080424c8065034e24cc7e7870714120b644d841a784021d4c3b985d30f3606f41fa83f107e605f429d88a91162218c41685b1123d046e03281db13c2282c4a6890f03f225b2032c201034e11742d781bb023601942b0855107de0fd41f9893103f2054c48b84ff113a229441087f71c6225141be893f0f6911760d3811b00ca15842a883ef07ea080449689310b56054c27f88a510421fdc07a8945095e2472010c5a70922008427f41a7823607fc1008912823701942b085510236069c24b85d713da251c442889f08ba16b22ebc497034e01942b085510bae251c442888b122a0fbc1f980b10b5e12422ebc5d7114607fc22e895e8baf125c0d380650aa2253a24bc1a7023601942b0855103b627544ec84970f82279224bc5a700ca15441f783f507e620c400586a30ea224da0d3c11b022a076c0d3849713aa24a44ee4497898a13444f841a783b601942b0811b034e1c2c2eb8497098a27e40ff88ab12ae265422e8d7701e9125e08d80650aa2076c1f783f507e627544f2893b0b4e20c400580b30d461d4449784968baf076c03285610236069c2a885d70f8324440ff89528baf076c03285610236069c2a884c5122216b60ff8956834f250c4f6411b80ca15844ff80650aa2069c48881a700ca15440ed845d114622944438821146227849c68947095e03d408d445d8b5601942a888d4834f07fc4af411b933a13444c7406592a2175c0ed83f507e624e40ff80650bea080412b859d0b6e07e40d381bb0236245c4a48931128a17543ce928d0fed046e262896913ca279c7e585d507a60ec408d41a79296254a032c93912a20fd41f9806503f208044898917129206ec2d785d507a61e744328923102e05ec3fe892709662492032c93912a2175c0fc847f125616b40328967034e28f2032c47f0b5a0fbc1fa83f30f3a)) (q (ReplayFast.packedGroup 6 0x1ec42de911a84971a4c12549cd99a61f4c66849cb975e1f4c5da43bd84720ef407683a2835309ac11c81a8928b09dc1da8944939301dc8c049c7800203ac146c6a305190ef617c823b0779271611c826a93870c6414e49758f3e270a1a5c34b12e9270e2de8aa09383446c346459f8b42167c65744f98b4a102220acbb5158e1fdc5ce4235846a105224bc8f9030a125c23e84f8937f156c5ce49bd8c7e49322fcc399028e17e24ddc46f08d6190c8f449b98cd64b8a281cf9513b64bb215ec2bd1be501860f2850280bb254c92e846d08de0174030441585d2105493f922a8a07004c1da88eb1c4a01dc2818e5b246229724dbc0b900f2028a4dace51229526ce5d88ac51cce2e4a4d8c6611bf2125a4d7cdf5040526b627587929357266460549a9831e269a3fcc4eb0ff1269e3308203121e074446dc18711b51fe63c387f8934713242678c92928b454c4a2829e92a7254c128c26904a11ca62f48729134526967a981231f65268e65287cf194d2686234846f0096380a127c6bf1879092e002824f04ca092c865424fa1b6093c86042bd857a4bb2006c00d0fa64e5a4cfd2ff2159267634b8984933709dc1da8a5d22a51056028841506b1265e3048f8c932b1984101499183ca080a4c7c3d704ee0ed48a9897b012a1b524c6cfcd02323e1a1acc3590541262e00d887c9313302c0ad8c0088cb020c232423fa0963adc11f90951bf9196e2e7865b0eed119619c84651e15261e61087cf184526165c787cf171909461288f24930740847a9819d20b126060418f2504aa3d524bfd1ad0e1125f614e8f9f12f70a8c325829c92ef008435f49759b1204e24b9c0d30026068a4b8c2ef02a24b9a48bc1570ab6245c2f7496f88b6113c79d496d8abe1bfa4b5c5df214125a64ac860e92cf160452349658bba258e30c81d286770cec5344411843e1a24208495f8bba1f8a32cc5c10cb1257630e867e92b71c5415049418786160427587b3128245724a2c04f244d231606b88c48317062c4a2494b92962a7a4a2c107128925660e190b0928b2514063802c8433086452581511505255e237846b0c8610924a9cf3304a643024a8c07722fd253e8c7854e925f24bc5a240cd89a603324a6c18f030e00b2368c0b90da1252e5588755150925262ad8a9e8da30bc41b246bf8da21afc09c4945928a00b24a3cd0b1af213ac2a74697a1a207ac34b90e089f3062c27c85f9014d25162fc9284928713ac3a7490f8186243a4a0c6cf0edd24fe36491409277156c66a4939998632a41ff8cd2926f09dc14e4933813208ec498c5230e2d24be3aa8b30925b2ac43e98aaa92532d5c3e98b54924f2acc492c7cf156123565ac88a98f9e2d5a327ca97098e2aaa27bc4f7156a1f4c55744f78f9e1f4455643e3924a12641f185410b7a161c2cb86c907721e7c1ec83ed115209dc27b8e150746193c99648a991aa2a8a1f1c6e5262624641ec81c109320ee43cf860301ca19bc454827707c622ba492c5e90dca080a48fd1ab18a91b9624c86e50b8a150448f8aa29247026401082c78a1e0b1a48fcbe7123b0b6c5d14171803a00440b842b38566246248dc27710dd1b960ff8aa30dca0f6c48c93108dcb07fc24c85c50dca336448cccdf0fa2338a48bd1b10a0d1b961dc85e30dc924567fe931c92271864488c6870e7513ee7dc8fa909f63dd23ccc75d09b218648c584b90f3201c425a80e308fa057225dc4750e8a12ea487c0d3005923f6041836f036d1af636786bd0271235661382d5174502f605e922691730f946bd48b1881e0162456cedd1ccd22463e993108933126467047f38df21ce43f5c6b90e7500863d191a2801f008400747e780421faa3dac0210fcd1d4e054887889331fcc24c45db8d96319a24cc49907ea1d4c3e585da8ea7176c1fa849915461ed43a988908f6b0fd42ed849915461ed4448c8d517cd1ed636587390e7a19a42da8895263a15ac20b86908ea71b2c39e85b5112a118498e4499915a1ed41fa85db15462c040fc85b50f4212643a987010df622445a488b10c22103498e86d119be309c1698be6916311d42ec85b51a5e18b407580a90a5e205c8948c27117231f2448c3f50bb62a8c58081f9112a17642da856b16922244308877d082e4c7436888b09123126437d87010ea61e8423a85d90b6a34bc31680eb015214bc40b91291122309445c8c7a919f21e47b3918891633fe43b845db996a22c41fa8b01119e2a8c7338817225207e42ed83d70df21cec39c863f16921ae436e809501ce266467146b98d46000431f83b5115e09dc91780270d7219b469b81390f460262467ccb51546399c40b912903f23f3c4678b4891ab0b4461348cf984e194c16a8ba491730f2c53648b1915222b68b787b491532a8c66f889185b2309a444c5a90eaa4ba23e5c6f90e3d0f8e1a8917681df0f8c0e086cb077609dc4e980ef1a661c5c06b850f05e61f2a443c3cb10f705ec432c15325791fce0ff83f48f6b337c3e68ce2857f266415f812a8ecb1b2c6ba473381b21daa137cd3304dd1c1e3e78ce28d43314c8d58afe87df0fbc67243f58d422a8c1fa93108d430fd433dcce10c371f4c66f44fd82f61bfa1fac3f51f9e338a247c6f9004d0fd61f78cd887e705ec63e43ef8f9e3382079c0f3247204da1dec5231171076e05480e283034ce4400415b9c0e) (q (ReplayFast.packedGroup 6 0x7b64d6854a83af318c9658b0e820f006482080cd076a0f641f685e109720794024885b03de023c49a81071cae11b42c8864525ca153a083c6931301023e10e8311063a41dc083406b8f264a7469340498bba0f7c9a9403f803e1af2018c6990cd21cc43844019938e012425883b50bd202e400c809700e203c4047867d0026011c19182a1053a0f640f8839913221f84018803f06ca1e1c3c785230e1100fe1da803103e2494c2ee85e925560cc401f86f10d92148c2e38744807f0334002938510b500c62a182f52556191c1984019938e012425885dd076a17a400c803103da00fc0eb86f107da41b4475839107260e5c1ec897325ea36fc03592530dd20a8c9338345128d07b625885dd03da1bc4148873d0d9201aa148c3d50172494c34487170c3201843c3823785f20d92035c46f0ac601aa0f6c3d501720ed491a923713120e641d0827b00c223ec38441d786ce00640188375007e035400c80490962271c018803f0de2177407385e911d61f847df806b24a61a2438b861909d6166c9ba85c70aa207c40eb84c9172a23543128083104e204c0db82d502f6300a0ebc8d50b9e196c2f788bb225226648e48c0a80d711b439e86c50a4610943d184eb0026166c0f885c6807f012405c9235137611b42b182e9019a07bc42d4031876a0f6c2a18d7b05ea0fb41ba8e7913b1006602480b9138e12c41da85e9057a00641f6906d072e0f5497a82908033012405c82bd138e177429585e900621bc400c83d500d6148c39e803f24ae165a035c3d50f461e1c030914a807f271c14187170e7a0184348806b0c5226f43218645068a268c0f78005130a2024042803f058208da00cc031009202e415e85e900321b2402480b9057a271c2ee84b100621bc42f480190a461e8c275859b13461cc41ba83e9052223ac43588c10a26075a00cc3750de2177439e869124ae18344de86450efe451400c914a8063012405c82bd138e17742f4900303da0b343cf80310e2d0b361f483b500c2452c3c7835104f61c2215ec3b507b6150c6bd82f507da0dd434d8e79043e07bc4e542aba3aa48c414e4295961a318419a8cf8852323ac0f6856f09d64dd211bcf47046e3c9211acca30fa632a210acb7723562b1a0f6c5dd228a23ac8a541898e2e0ed45ec83ec82e30f6c34741198f9e330a040c55b195d01261da852b0bd217740b8906d132a08fc1ba80490cd2494c6f491e90d221c2c2198503096e148495a847d003600b401785e9076a41b41ba82ff138e0a0c1f488f1010200d60f78121006902065ca84c9000a0854417883323c2212c17282ab010204742158fe6809317a41da817120da0d9c2ee818900fe025c485829104060af41f4866103da4aac2a885630a8a125c0ba8603009208d406a811909922e540db881110320b54093898704522b4a08cc005023206dc4088819082908d6066885b000a0466166826102323faa0c4c5e9076a05c483689c70346006c10183e9134e062495582350de21cf429182951a6508d62f483b520da068c4e3801b134e080c95583e911e2238459689a108da158c11a48e18bd21a6c0f789cb266e219c2b78fe885573c941558ede8fc7157c029432384f635ba17ac3db06450a462ee92a708fa12da0cdc0b11f5105c62ee89c7076a17a40f8819b1f9e36fc37881710e62140c29088d50b4607444708689231e198c3f1898d099217b4312882710262674934829105ea34cc1f4832d0ebe251c0ba8b95010606dc16a836d180526762ee83b50dd20a7c1b3837507320cc43af91670a9e05d409481b6931b23544ce898c8fc71e1c3f1498d8bba08fc4c6499d91aa0ed4934829105ea34cc1e383e9065a067c3af817506b21bfa4c6c3b50dd20a7c0f7837507320cc43af916706b2153c32d817516ca0f2c37f48e18bba1a4432286410dd21dfc1ba89a7135201f41aa914a8a43025c470846700e637ca281c9bd03461a4428184671be505c60b881f1033636fc7e788d50b9e1bc44e386e1076a1cf429182950d8a1e8c27587ff0a4213244d186251056262448391f513ba1dcc3a583a3078e1efc60c82d517311ffe1ea80208a43066c378873d0a4613ac3d186c502e20a5414d81f11b7e3f3c46a89c70dc20ed411f87ff131247d470889dd0fc21dcc3a587430a420e8c1f49044931311b423785631d551ffe14a829b076a025c3ff81d783de26720b8c19b0de21b840f88dbf1f9e23542e785dd076a068c39e807f012e148c59682bd09d6075c85c85510ac605240b888b50966153c3b9898d099218944c483d3079e3062312c5cf0c4926362d1865b131a05ec60449df8bd2452c2a381750aa21bfa2d1c5a30b42330a4eec5dd1cc6153a4c4c8271056204c48381b30f7e05ec63946258eee472460145218b9e3efc1ac865b0bde22ec4c4890107a61efa1acc93b0f9e156c669419b8c4a48dc8f48625200648dc2ee89c7076a17a41ac89d90f3e202c24085c5053618ac14a86750336216c290802a83370f540cd84e70fc726a42a7452186ea0fa440343598c4a400c91b85dd076a0d6440585c501c621bc33a839307da201c96887e30edd0d663129237076a00c41ac82a307260fb47cf85208c4b17741ed87c7076a1c0437d862513b1276e2ad86fe84971a6c12549d99396275e16a89d598661f4c61849d1847e150c74b49cfa2ba) (ReplayFast.packedGroup 6 0x1b24150821d05551a663a893908d1f07ec579467d81ce2cb2314cfcf161d18961468ab88bb7156c5f14221876a0dd4751407d826a01f425041698ece05a411045c7954218644dc873a83b71e7c281847325c6125497781da8b7f0f3c4ef45ad8b7a139c8ae92470d6a19d448881c48a8b293c4008a7a827b04f405880b3159104f609e8a448a430b4416c8bf4882716f420942f58d4a2cb417a80f901fa177c8e2854307b6148405086a50b0e0ee40808131025e0dd43cf811306321adc95d93648a4339e41ba81008a27156c60f8be305a63342069c3c101a5093e23a824e819b033432744118d8a1042281c1bf25e90bd617a8fd8892f0ea44b8448f8f46235a1a5c3cd0695006608a801888630f0c49f44098e1622421f1c00d07c503c603880f0877b04544e343978aae238a1a5c17f107d08de3ad8761046d042625c81090cde1c4a052c0a505010a361e9828c866b054495e431b8bba253a171c88303690b3624086b50d8217142a0880b0bba059c0d38798852305941b2428d8bba44a448081e103be039c0ba84b9231e1b84716854e847f2cb411f424b877e13643d9423f8bba12e48c786750a9d08de30c84b883bb39e433b41718b4202dc2044113877e1d8c3d840d982ba038a024c5dd12ea20da006c049076a09dc006811312d6036425992c3124d036602481130bd217ec1da83d707da09dc37c8d450c2a03641ba4113809200348b78326818709dc1de406180020a349c44049809201842c2800d1f9e249a030c061009200342f48171001a044c4a48049096617a42fd8061076a0f640f880c307da249c3cf84af0d92165c73c8415062a1d7491582a10dfa38640288a711e26462c2b7411380c2012400685e9022605c61018dbf124d044e2f48061009200342f089270d922504089856f02e206342a44171801a17a40248061124e1b242cb81130ade25042f092770a8d044e1da83d907da07c42fd8375031a265411b82910e79030e825833480c33f3c024c0610bd217ec11f83d5018607744ba817108fa02e403c88390092044a0eec23f07aa0ed41f6823f06e625040b241718bf60cd410185bf0582274425c4165847e177418d83530a9d030e030823f0a860b32030c5e9076a17741a58171095e030c27385bd10ce4574030906d02ca00ac12581dd0b5901861da85bd22ba1b3c3d9886709ce1e7c2fd83e906ea0af42a3854f0a3a01844d480e31329030e0b884af06960ed42f4839707da41b41c984810b8a202c43786cf0536030c171802b086227021cbc171001a0fa41cb832688571f44555441590d60c7c3d843978bba150c8c383751cf20bd21a8c04b08490d2e0068a70866b198473689b0864f2aac3e88ab286472044409889f117e3e6c2f742cd801a13da160c7a522a905c6006892c821340ec2ee84b9165a463c4bf403f955e131c54c400d803200342ed8019138e0ed41eb88af001a09dc01f80d906ea24cc00c848f001903661eb827713a6062428787ea807f00846998374801b00644578277076a17a4006803f0406034e6a680d912f900fe4cf8018801b006401f810f022204248b789c70bd2003410188af07ae09dc3cf85c51016188c48d820301a6243c35382f706e900fe00c826b245e19c44cf916f138e0f5c13b83b50bd2080c006879f0902171401f400d801a0b84160408f8dd605c200cc019064617a44d78019095e0c8c7e78057010617a41da8df520da0d9c19386cb08ea30f41ac873d0d12259427585dd059a1a1c39c871703820f64030829126ea153c955929d08c2023c3bf916d029202a40dc82d51022261c40c822915ad0c9e1668097003212bc19186cb1f9e1534378873d00ae02e4348864503de133c0294323803212bc4ec431184823adc92a42f9881e11b2166c7c500310aae1da86c90b2e0a8c150839311020fb2083ccc519f2399c587406b96aa1f445ac405d862230d200cc06b00320aac08384b3047e17a403582030032410416680e7064636fc02b88d50b460cd426482f900ba1ce40f783e9164d0be62e780570fc60b542f782f9117605ec89489aa8647216c06689d709021714405832703dd0aae72684b8820f17a40358203003241042ee81071b7e015c25c87390146004c4db807111be07bc2648334820f041c2f4806b0406006482083b510b6275c240880b0d9e0b34009889b11be0aac03c807708ca1f844e041078bd201ac00c9041076a1774166810700261cec39c863f24ce1a44155866b00ee452a083c013012e1a6c349885b136e041c997846486231f3c61942f98cb64e0c37f41079252168c394855f0cb62752035c9c7003241041da85e107b20fb408382cd03ca0c4411b84b305f2412c0358057066a1324191433582320b5460c4311859a079408383b507b20fb42f089c7003241042f48097136a0c444d183238e721b2443581ef00ad0c462f482cd03ca178408383b507b20fb44e3801925561cec39c863f057a452a035c07125ba19f494782a100d61cea11bc3b507b20fb4955873b0e72497431f8687057a08dc291406b8d0e119c291806b25ed015e02b8bb685f31e7c2cb87351cf21d7418a86870df90b963e78294859b006425c42c199e61f3c67a41078032410406681f107b2041c16088f9021a19f404b885b009200146e0846727090b062f4899109710af63c3878f0695)))) (q (q (ReplayFast.packedGroup 6 0x2aca13dc00d17f108fe3578cf6811f2fec2048bf480fb01f417a8019198a023c17a807c83bb13f45e641898bbe0f6c3e387890f061a942c381dd0d7a09ec0c4408f8032023c0fa8b58811f023c03e80190b7e0f3c1dc823f10ce12cc49d8c8b02f61bfc2638cf4847f0f3c2e78c630ffa205c89481e103be039c0ba823e811f01f41d785df238a023c3608e810a690ebe0fa8019075e2d6234cc6a30d310ebe00c85bf00320ebc34d4181991606045fc46a7a392322a34dcbb7059e2fe21d7c07d003215042cb86c9075e1a0673c867d8eba186439c465d989e18960a98736875f0f3c63185cf0ffa205c894867d03c101f603e83af0b8f330c3e98cbc875f01f400c8fcf19890c061d786af0f36200405b8817103a23fc0f98845060113ce0ba92bc80fb01f427985ad83ea24a2281cbf70fa62fc2279c01900fa0c6c2ef83db0f8e1dcc2a184f30a060ecc2e78c89239205ec41383ed10ae0d9c1a1822f1395140e1d985cf0fa6321c8e4817b104e0fb442b8367068608bc5d744f38b9e13cc630815b191113ce2e787d3190e056c62f431b99ea1f4c67c407d80fa3f3c0fa88d480fb006403e831b03f63f3c272c5cf19160604587431b8a8608c6167805680fb006403e831b046207ec27285df207113962e78b0f19164724412881919f21fdc66a423183f618a47e783cf191605ec15580530ac6173c8e491291176209c42b882510320ecc67c83b1257a14bc0a48039029602b411885ef035a257c3b98343045e015a118c79b146a158c47b84e709e6173c0de81d90a56122c24187ad10c61f844af87510e821dcc29384e5165a1f9c4e48231065a0d9c1a1431b80fa140c631831b06b216b42dfc1fb161d16b62e781512736322a18dc1fb0635140e2e785df07b61f1c1108773179a056c5e4431b961e140c631407d879e173c2a184b303f62c3c63185030ffa05441ac816f102e206c46d9129102607840ef80e702ea0c6c5fc83d5076a0fb41b381b900fe0d5403e4503879e173c3fe88172252077c0ba87e126e2014c26086b085230eb434040198522003400c83d1952e0b445ef429180321f4465e850303ea00645a185ad0bda0a441e88bdf059e2e521e8ccaf1b7e2bcc0a983d118e238040bd8827102606d41b68b9487a317342598c450dfa46aa148c1f5168606f41dc83d10b9a1e7427388670b0a16f462281fb17be45743d983a715e609d435a81512356082c9cd881718e244a40f983d50f1e464417683ed02ea0a422d6c0190a0607d45a185cd0b5a32bc2ad869a8b5b07d45a183b910ce31140fd8af30cba1ac464985718aa216b2281c7cf0032330a0b3c7d10f720c9c5d782db17e1006600c8167001a1f443dc82e3864e0b361688bf085831f443e78cf2855713044b6416780321f443e78cf3175e07d45aa81670b9a0a3440788170ffa317c43384b319a2321c2ad815302f60db40da416783f62c2a06ac55b0d6101261b6811a803300640f8801907a2173429580d51b7e07ec0b3804905c6132416885db0cb5012624086c10d6a202c2e28dbf076e06fc52f89490092092c15586ff059a4cea155c17502f62a1c1ea83730f1e3f7a024ca9f00921dbc542847d02ae0a049cd87ff150d059e24086b51b7e1e7c2ee81670a060fc416082aa85c70b4459142c185a20b545b142ab89ce297c54282ab25c6158c99d89de85571dcc3c7815b150d03563e780d5058207ec492414187a21e7497540d583f60f8a00cc0d5003208dc26485cd05c616fc0a082ab05a22b42155c4c909f20b445f1414187721e7c1ec81c110ce16f44ba82ab22ba11cc1d186a3092a222c45e85ef0aa215c40a092e28b7f00643e782c085c7045498942c185a22fda11bc0b301622b4206ac3d10f721e742f480d5124e003453e8a510f3e0ee413a8801075a06ec3f8838505da08dc52f81c107b217841d182c1097212dc37680a4858302848918bdc855716f44ba82c1014908de0ec820281ab17340fa823711522ae42e39133168a0aac2608b3f0b7e2d140a985dd0a82165c36480d50b021cf4598864123562c643b7881b06de1d0c40982e28b8f16142dfcb23059e2c6211bc1f507a2173414a83b9046e16fc57c855b0d3613045758625113a171c56882cf158d171e57c85410b2e1b2406a8b2d0ea22b7c0b7815705ce121c244812f1ef516fe3cf85dd09ce16f48ae87b30d461ad4360875b0416000430c85c70e76158c3358aeb098216fa11bc5cd046e1a9c34d86b70dd71bac40086fd851a205a375cbe302a60a3440788170ffa2f242598bcd02f606d41b68b628d6f165c36487510e721bc437684d9051a205c44e87fd1896054c114848905cd1a9e2e6855b264a0a3440b91ab1002312c06a85da8d3717342f7828d117508de1dc879f0bba0f442e684e710ce16142de915d0f661a8c35a86c10eb6082c11b80010c32171c073873b0ac6078433588250b7e206426088010ffa2f0214ac5cd0f9e1ee4586829506b2334c0a9828d101e205c3fe8c61096632240bd81b506da015a14ac7cf161a17742e687b909ce1a9c14a84c100a6158c34d46a789ce17742e687cf0f7215443f1869ba6ea491c14681750ee6205c8c887fd1056318448384b30f7e1b8485d91850e76395c891917f0d0e4c5c1069136852b0a5437f84b302f63222155c6b102e213e45988b230152) (q (ReplayFast.packedGroup 6 0x14c1d8817d0f3606f41e786510cbe4af4631882502a612cc40c88f719aa1e540e784110916120c3d688630ea2138457889130cc51b468bd938a8853219c58e40a184de02841408ba708511af61da81830d670dcc3ec4699876a060c1b99098858b05fc0be8a56843b0ecc0ca817305e20dcc8d941838f420eec533827907c20bc40e08d89043e0874303818317761b442144239876a09dc162887504721c3a2bbc1bb09c638c411481530aed1a3e55c87fd16611a0e48f8b008c9f4d8c326cae70a2631da313c17f00f5176e1708cf48aef13fc1be86b28ae3055c1cb4513913e20642ab85a109c6054c1149193090b121427f44fda45e009c4a2823b0d7911ee2ab92a0885f31942898c3688272d640a78b3b0ef64192160c0fd011604d203dc08306da06da00cc01900f60b048b78cc485830b0403d83f18fa232f2160c68f001a01ec5ef82c1152d0c8e5ef82c185b62e5203ecaf30ffa311203dc07b099201f40fa82c10c9d075e0fa84c9124d01ee00c807d03e245bc0fa800d058207042d0832703b601ec0eb8b0f127613e466a41d78b9a1f440eb813c80f70ee44ba85bd08f641a403d8626863716842bb8a7c858301f48e5801882bf1924326939080fb057c03e800d1646297c0b3c2db1631057e00c916f02bd023e2f48bf3011d057e0af842f00fa003415581dd001a059a155cbf90fa22fc20edc2c10635057e2178019077a01f43b081db02be077616d8bb682bf10bc00c807d077a1d840ed83b91d4e0f4c0af84c90b420dd443382db137e13f45bf415f87a617a4101880b0ea2120435a86c107723a9c1b3879f07ae13242e785a106e6248c1cc827d02be0b6c5bb89bf173a055c2f78323117606e4894811d1331057e2f4820307ae168410585db0de61e3c164836502ea01dc0c382db0556057c34184131715076e0068bf907723a9c264800d0b420f4c0ed869903b9076e2f4820309021ad436086a310160ee4753879f07ae13242e7800d0b420dcc4918b6317920e6448b8be30416176c1f8878f06ca20940ba888b0dfe15c40ed4761885e01f400687358d6e1bae16d80568d6f2fe43e78bf6885f01f4193801900fa10bc00c85e9124e0ee41018ea70902202c35a875126760c2c10586b709b20dd235bc92707723a9c1b3800d14fa173c2598ab314e22a1454f828d074e084c0ab884f061d10be2d0800d0bd2249c101848114fa0ee47538ab307a610bc543817b0dfe252434cc86706e910be00684b314e23f5c542821300090fc61eb83f10bb61bcc3c78365059205d421745db90ce0fc411d837486171bcc48842958b8a120403d824a8187001c061418990022fc203ec1fb00f9035658c8213164501f600c807d0b8e03548b78b5881ab1ee4035407d803201f42e3813d22de2c3a03ec69900320a5403e830b01aa173c00c818922de06020ebcbf102e233420c4c54319ea2fe416e8bb681ab006418585cf0b42075c06a87350bb647240c48867225233d449d88bb098e17ba06ac5cf2356205c89491c91916321c2ef8491098e035463b45db8b42318c62f8c3b0bbe1244263817b0796276c62541d784ee0f5c1dc83ed06ce150c259801701f604bc205829d0c46084417681d686170f5c1dc83ed06ce16843e886b7190e12cc2ed8baf18be1b3c5f883a902a2207440d80b704262114428830a8d6f38040bd8825104e206440987fd18be219c668855b2699176e259801718be039c93091aa80fb01f48b7831a852b173c2d0896b052a176c1dc84a11d4e0d9c29ac3b903022fe435b84b3075a02dc40e881b18c62edc422885102a2084c29a81d68bb725ac67c42958b9e168414a84a10ec21e4c43385db0bda1baa2edc3d30b9e16840ee880102e2205c73e8c7683bb176c0ee47938b421b3c40b85cf05191d8625085a109661b3c40b91290e832664073928a8d9f1ff44008bc889430ee475383d704ee165c36486fd23bd0a561e985a105290bce1798e150d461b3c0008c951a66128407d87de8e6b322c0c48c3a8e531ff44008b1a8dfb1b2470a46b789661ada218c017025e10c235bc7fd10022f2a353c17b07960cd234dc38b21691a6600c916f0d1e1e9c3e7831a8d1f00642e3c103251516fe2e785ef0d6222ec631912909661a9a289c37322190ebe1eb827721690bd613b8937271225ec0038922827b1f44585407d8fa233ca00cc019182a01f42ef80190b4216fc35284910b8a171c17a800d0a2604f43478ad7075e307a347c4c7099229fa17ac5bf05ea01f22e3cfcf00f916fe03e80191f9e275203ec019182a168400c857900fa00345408bbf05b62daa2bccc310fa230d203ec01903ea07ec02e83b9186a2b5c595807d177e02dc40083ad102e207440d9129108a21447008c0907aa12cc1f68b6b17fe0d9c109815106170c2c29ac30f07061d446ec828e80fb0f4c2e68585183e156c35b86ff0d6205ec5ff84b31811006600c85a100fa00345ef82d10b422a5a1e8c5a10b4a2bca03ec0190b421694347401980fa003400c83d084f73f3c2e3401980fa006413d853505a21a942e285df092200342bbc5db17c62b4427cc4c901620ebe0a984f9045215e42bb881d1036223c45083ae8a6b01f400c827b001a0b447e7850284f709ec7e782d315550ebe24a86990a0109ee0068a7c8033006403e83af05a209ea1d7c01900fa) (ReplayFast.packedGroup 6 0xfc08d8019078e19ea215c5a10bde22f440c86b110022f1a1e3c50312520e2c263916f13aa0f3c32f882510322004585438b82fa155c2d0838b0dfd06a68e4865f079e1cfa08dc3b5003219ec1ed87a10b4224a40be81a9098e0fb41b383c7104a209c42b84130966272c64385e322de1f1c61887730235104e40c8b0b0ffa317a1e3c65f07170f3c11cd16f13a906a6494817d0aae172c2d085e90dfe17bc1bb83cf079622ec45e89d52252206445788cd0406039c11c898f1b662b9a01fc0c9071606a420983c7099200fa1e3c01903b6059c240880b0c8e1b641f78b4b0b4217bc45d912900d6197c46683c7079e039c04a8578882703241c5801902ce0fbc2d0843103f603320d4c0c903b60e2c00c83ef169616840b381a90992104c01fc1fb007d104e0fd842a835310c42f788bb225201ac3cf865f119a47241e780e7191606a42bc438b803203240ed83ef16960e2c48c8483098e33d403584c70825120e2d084830bde22f440c8b0f10020aaa241c5a1086301ac217c17d07a61bfa1c5c0c900d6006406481db07de0e2c00c81db098e24642098cf48577054415d4413817620941e985a11616144c9c7841199a2219c62f43ef8aae24621c5cb4b123201ac2d0817d0bde1bfc45d88bd06ee0f3c1e983cb2252206446680e719162c3c2bc849f002e0c9a15cc3b51d4508561e7862481933f3c06441998a0a1504364859703323a0430341dd8a4a23cc33941d797fe1ff456b418182fe1dec704416783f61b9206ac8a103760ae2064c0d503e2032406a816703f62fe40ee8ab282cf032406a80191696075c40587510b4207ec37285570302219c0b385570f3a168452f8a9f037a05f41e980bb09c61bfc412882d0afa227c7c141818aae00645a581d70b4206040b3c4c90bde22ec89480bb02ce2c8a0c0c5570b42297c542817d07a602ec37f88252676227c979820b153d035606a80190192060467181f50b96155c2d08bf9161e2acc40084c92725060606a8019019206042ab801903ae17a40fa80e1042a219c2b4831b05ca12cc3ca8fbd0ef62dfc16d8a86842b155c2e6838b0aae17342d08ad114a213242f788bd10320b6c10a438b81c200640eb85a10bd21b3c8928819117a17bc264933b150a082c0a8856902de3dda0c0cbe703ea247455140d5803203240eb838b01aa075c5a58181161d082e1dc820a830316841dc8b59030214d41ea917081ab006406a42e5816625e206ac5571696075c2f480d510ce12cc2b4821d029e1e54209906501761dec326882481ab0ee42ab85a107de17bc26080d515722b7c57580bb104e204c42b834b15ce0f541f6836708f6055c57c820b8b7a41a43d986c10d6a1d6c489820a81ab0ee42d086cf102e207440d912910a6211442880bb16462cc41d680b702a20d2c59d83d507da03541b382e487df22ec45e9129103202ec347438b99c616845f38b491602200405b8817103a206c894884510a2380463e8ba307aa0eb41dc84b307da31541b3821302a20b96965830f07061d4414786a32721075e35b81070aae0b942e581f103ad0d3658687cf161d075e2d0834d03ae2c3a1a6c5a10f9e2c340ebc801103222f40eb85ee85cb1adc0838b4b05ca07ec375892685cb2354172834d096613921a6c7cf01762a4458642e58aae16841728b0f09ca318c3fe815107aa1944358881b00ba1324409892708f642d41b3838b07d90b963e783d3161a4e3c63041078e0e0fba064c0c905ca041c0e081f507b20f0c36484810bd241b400c85410b7a15a463f85970ea216841a684b30dfa105413b82a1062238647898b9d14e213e4563434d882213245288a9f069a2a12208c5cb0b4217bc1d78af90ae22b7a1d7c8bd113e206445d87fd0aee312a172c1f507c5041e2d0801903ea126449381f10b96155c26485ef117a206408385570b96249c2f788bf10261f3c17284b31912189c02b42ad8b4240a480b84870bdd03261568019082215042de80190bd215a463f842f16b21b2424085410b7a165c00c8b4b0b4217a40be8431032a418c10184a1075e44a445d85ef0916121c39e8f8920a619040648424886305f42a085bd0d9212041e1820308620f5425983ed06ce120c57e8ad915c60f3c0ab8736890705f42418377079e4e7c611448382fa4e3c32e442f8b2e1d442a085bd0d9212042178b451572138c2c68681166110be2cb87510a8216f436484810176209441589070e721b8489d842f0966193a217c0bb104a227c2d0842f15f24bcc56f442f817620941e985a1271e144c62544118d9215042de8597169612042f4856918fe1d445808ccd02a61ce437686f109b21a0c62a816f10361ac481488a1090e0b9a156c01905590ebe8e4934b0cbd0ab65a585a111aa10441f78557055a2c342df8411055a2c3446a848307dd0ab646a841107de05f42ab8b4b0b4210bc2648927075e23541f7817d00ba0f3c328865f1056241c63084b3032a1e5467c8c890ef644ec37082ad055e1cec826925d1fa110be37f86b1079e0f4c1e5842f1919104646a8b4b0b421c1c3e78557082218a427085bf87ae09dc0fd86f90596249c07384c9212e17ba270cb4b11aa1c1c3e784110c52120e0be85570b4201741e786ff099207ec49344118e0e1f3c2ab85a10b7e13244938411075e30d2208c5a10f9e1c1c2ab85bf0982))) (q (ReplayFast.packedGroup 6 0x19dc3ae853a85fb17043ea8a6b0cb21d8c381867e85cb1b3432c42d397d60b4c8b78c2a857719d43e342ada5920d9214ccd2f0c5909e613c8f98852316cc293428d8eaa163213dc5d5051908563ae84f482273c84436873c820313d48ae40cd85de0f3493a4015801620c432383b90b6e1e7c10083d704ee22bc0308623003e07fc18a861f09fa0bf400a92b51335032618b91de812743bc88784511ea9020601f8af30192155c00c803f0012082c0808167042a02042f3860301ca19bc24881c107720f6c3d085e90ad234bc8bd87970e861d2c9c883a30db209dc14c8e211c92024c5ca40818bce12440898cb5010231142e580cd0d6109be2ab817d034d085698981018032002410581f5007e059c5798cb504de45bc2ab8b4302fa169413d8c4510ce172c0808b430b4a08541e58cbd0e5e1bfa13dc1dd18e109be00c803f196a002410581f51686155c57985a504de12cc622426f82fa04040d34215966a300c10a8c6a84c70dbc0d3420b807e09ec00441dd86d6069e15d87fc832f05fc0be8b3482271e841df8a6701ca0dcc301869f0f16181c26c81130c96359a0c4c18915b6055c576418982a2054c62041679f9e002206ac6f703b9002601f8009198901f626983968013002401f83f0801300fc662800903e2002406a807d007e006465a85570b3e2d0c43381fb188a2a5c0be80bb104e204c47e8b9481ab168c03ec07d007e331203ec009007e00642f4807d0b8a0f143d9915d0d6a03540b3886709b207c42ab81a70ad22d0c0fd842f152e133c649868708d1035600481f100fa00242e280d50aae0f143d98751007e2d0c0fd8c45085e02ec54b84cf104a324c44f92f3041632ba06ac0090032059a03ec03f01a900261e880c900fa002209ec171102d01f601f807d19890466041829080fb00642f4803f01aa219c2b48af30aae32bc0a984b30f2a31c40bf877b20ca40b40cb91d080130324004803f15e607d42ab807d188a2a5c40d81511026141c5ca4009819200fc38583d101aa2bcc5a1811910ce33140be8557085e02ec4128827195e206444f88130fde138c0a982290e1a03d40d984ff024a002208cccc507a64e3c62240d582323312064c019196a00fe00b81f101aa131c00c8017007e04f40fa80c9031203842f384910bd231fc2b4831b05ca3eca0b8c8a71c11035600c8017007e04f40fa80c9031203842f384910bd242042b480d514a213245678fb281ab17a42b4908104c6172c06a84c906360eb41e340d58b96168454e8a7b0a8a02dc0b888171036356c06a42638b422a8c27c8cca831307d42f3849101ca07042d083e30b96155c0c484c70bde098c52882e1158d098e45e889f103222ec1d785771cf218f454f81a985b2307a0c4cb0b03ea0f8c2ab85e7092216840c484f919a106260fa8aaa827b006406483ef002e04f42d08919055601942e58801103222f42f784c903ea0c9a09ec019019200fc00b81f5027a1f4419385db176d04f61f7813c82bf205c06a881a827b07d41f185cb0b420c9c26485ef117622f440c889f00ca1ff42bb841080cb04f4587403f802e07c400b80c90b42006401f8065098e1f4c0c4815f0b96155c2f788bd1032140c4008b0c83131f4c26385a10bd207d41fa85cb0aae17bc45e88bf1032204c2ab81f50b422c3449687fd185231840a486bd1396189c6444065802e032400c806502be172c2ab85a10a062c2c4008819117a17bc26481f51259057e0fa849880cb005c06481f500ca17a400c801703ea0fd42ab85cb0b4217bc45f8813117a20642f48019002e07d41fa8557076a00fc07286030cde0f640e080c90b42104c496826f13660e6413b8627190e0f7c30886bd03060dcc1af832b023722d4131403f8192076a00bc03f002e175c064803f002e24a408d84c903f624b208dc0190716059a032c4c91259005e01f80c90236006400b806502be2ae426385a10312172c2ab85ef117622f440c889f0e5220042bb842883132c7c169916f1649057e590916f16520b3c58b40658032005c2d085cf00ca155c0be815f098e17bc37f88bd06ee20640c48ad105ba2b1a0c4c5a110021b3c71881d682bf006400b806502fa155c2e7815f055a12cc0d4882510320622156c2ad02030d9c08043c78b4217bc45e8819085638c440081d790ce2f8a032c019002e337c5f382d322de309a00bc5a1002e2d242e5855716aa131c2f788bb117a206444f806510ce2ae42bb8b4480cb155c2d085cb0bde22f440c868e802f17a408083670b42173c032855702fa0f1c26385ef0dfe22ec45e8377079e0f2c8948819119a039c00b81d710ce2b9c9cf8c7683af2b9c3588c3a802f0dcc00b81d6878f17a4080806502fa155c2e7836707720f6c0af82ad10ce39e41b985691c9206540d48dd120c2209c20a8813207a11ec13081531735057e1ed85e322de12443e38ad702be2bda156c2ad102e206c89488130cbe11ec1e7815122de2ff2156c17d0aae0f6c2d087fd0bc645bc24887c717fa31240afc773079e3ae200bc017040501962d0815f098e173c580806518fa0a2c1e5817b104a1bfc40c8c7f10ce247a032cb0102020dcc62a86b100ca31fa0afc10121022bfc2e7836707b617a42f1916f09221f1c612856919960f3c0a9873702f631f41b986110c421a840b7815f103222f4156411b8192) (q (ReplayFast.packedGroup 6 0x64372808081f303e424c8381123106068b781da81f30bfc00681110bc21dc207ac407223101f60f68548807f1d7c26f40178096129a006c4b3001a0cac03e803f079e197c4138813104a20640be85570a5617a40ca8017041603d40ed8795041e06042dd81af03f60d3407c856d20ca1dec67c852f01524c1436582310d6d03e62d281db01f21dac31986b6835f249c03d80568303076c10583cf0cbe209c3f78825103203f40c08cf90fee0d340fd8df5085103d67e783db0f42082c295803f01ea16ec0d785e308ea3f6438086fb0f8e34bc31689612075023e2d2808e835f0f6c3d0820b0bd217ec2f184751fb21c0437d82990f8d03d61ed83cf139a06bc393401780fa00342958195065600fc1e7865f104e204c412881902fa06f42ab83b30bd21e7c43385691ba2374c1ef81cb00121e5417188d1095e419413a86bb05a20c9c0fd80650b4a03d41d6937f0fca02a417682b320a206dc1f4807f002e0e8a159c33718ed072e22e85d7010100fe01f88d51f9e24a201fc03f271a1174035403f807e2d0a00bcbdd02690036006801702b30f7c7e7810681f303443b2401780fa03e423f801681f3003433d8cb50b820aca006c019081200340fd832b01f24e342598fcf069a083c0ac85a50516209440c81cb015203449bf86b68397177448186a3000221841fa8b7082b312cc00c938d03f6173c1a6835901fa072c0ac86b701ea205c89491c9041f322c3e78c88839707ec9c6834d02a611d41e785cf07661f1429c80e70dc2078441288291032211c07a82291c621adc054837b0d96083c0e5916d056a1cf41f6813100ae094c230831d1dd903f666987cf19a903e619583cf076601f420880f910ce076a07cc3b3079e104400c84750bba0ecc2f481db0f3e17043e290690f66256407e80f90d9a1d7403a802d22f2395c20786750c5615bc2a58137249510462ee801903f60f6c3c88543082227342ad84778b9e11dc3e98b0b10f6321a23bcb0d1912054c2e7817b22e21cda218c55b12761f44668408f815203449bf8502801b0cac047800d065510a635b82d1124d003600c8fcf271a249c00c8fcf271a003420a408f8862003421484f705a2023a214c019086210a417144318032177c3c8800d0861102603e840900324e3403e8fcf11a91026204892888231e84430440980321704352806a87cf027401641cb87260e1c42683e282b310441f140b5816a05640e543dfa71a059a195c07d0656059c9c68fcf00b90cae195801718290cae4ea845d0af101f603e832b0af20f7c01f8c1487bf179c3c889d4865717fc03e8009271a017203ec1f500f9073630a921482e31f4c630407d80fa2a140f881710bce01f42f480810bfe1e44630840918bd05c603e81710307318c3e88c5e82e301f408d813d98c61f3c630411ba71a002203ec1f500f9028609e8e3080fb07340f8807d0bfe179c0408791125901f60f880a1039a17fc2f387a10382020408d81710d7a1a640a483e70ea21e441f18cf300fa334a0b8c5ff03e202042f3879107c6155c2e5800d0382039430187010ee61e5c24789cd1912060c0bf8171101d060e64486271769046e0e685ff014207c404085e70f220f8c00683b3038217a420480e50c062c2c5d7870107be0ec423b837303061af4195811b094911de2ab8c870f2e05fc1b6848f273e27321f3c51111d102860e685ff0766179c07286030df60f9c1b980a100321e44218c92d085f0b4428143e7839a0ecc1f383ec885715448968514814319bc1f381c10141104e3bd8a86839b07d40e642e3877e12bc6d482aa839b002420987d1039a0efc2578da905c510a61688326839b104c492841303b61f3c0e085e5082a0f8c0e984b30a9a334c64486e10399104e20983bf095e36a429083268827104c493441787c6105616886b688270b5402b41d387ea074a208c0d10d964d6410743f58de211d4247861909be105c7f1435b81020d6c0044045808a48fa1f8c5f700110fbe06886cb1186083a1e8c6f70c610f2617783c90a590f1e1bf92ca878b12a48d0841708ed0ebe15d82f385e625bc04942f38892115422b8f3e85a73d5492884431e8d0aee9c08f5284430234045802c827704ec90641cd8302145c89d41a7890e43120b2c16505a60f0c3cf81a704ee44341eb82f2834f05941698e79034e1b2433e8596834f2ea461582d719cd06662c3858f057619920b2c16505a612842ba416582ca15d462c82d3044215042ce86c9078649b4677879d18563f740cc8c8105de07320ccc1fb160905962ba81991856316416985970b0a1b241e1873d0c821dbc3a191df073215042ce81f503f605945a78b050ca233620b2c2d30b0a07ec57a83d507860fb41b385410b3a161c2c0859703ea1b240b2924702ea15440d381b5156e09ec407416582ca1cf415ec3650c820af20ccc19919dd0e5e008816a83330b4c0cc8574839b05441d481bb25960734108881723fa0a7a1c5c0f502a616ac72041818ba20602169c2d30b8e2fac5d482cf18550b4e1698ce68637040c2ee831a86570dcc178832b0d1a1f74335813686bf30bc642822f17590b4e0fa8beb169e0d7c2ba82d303f6320470088251032219c66780f516090b4e1698cee86bf12cc2ba4329803a0044194431b88ea1f6c2cd84eb0c3d0c5e2ea8cdc85fb0bf435d86cd12ba) (ReplayFast.packedGroup 6 0x24a400c83e30416014c2f584cf046a178c8b787c713aa1dcc1e786510e4e01d439989cc80a7003449683e30aae082c2e786b100ea272c16a89d5019622ba00ccfcf0a0608e400682d1125900360068003003201940b8818303f602043c885df18a9006600180531f9e04f49c68019001a3152032c05301c6041c42d800903f612bc1b78065055606042d28637035d041e07181fb02cd038e029815903b6272c0b181cb07b6177c0a387c705de0da43c48783003207ec03a85a5259618dc10885030d7e1ba2029c3df02b207ec17f800d1f9e041c02b834d00320dbc8d5815107de038c40d86b710262144109806b000a3fec3a885ed02de44d40dc808700a5056617f800d06ce05641ba818110b6150c5d1418183960ee40c0800903f612bc2e0806505561ecc1d491ab02a2084c3a8834e8303072c2a181fb030202048d58151095e170440d8199250621443a8806a8397076c2a18162835f322c3e88c86833300345f34181801a2c020b1c00d0c360034670415986ce0bfc0ac801906ea07ec9c683ef03ea150c1a686b700ae23542d2821323564b2c2e7881706fe44a40f080e70f890566006815880d70e9c109836f061d00360fd8163001a060403281db07ae16941dc83ed03ea0d9c001806b04de060a0c0d16f0019023629585e90ad2023417f86df139a0544815875519e500360b181fb001a060403281830b4a06bc3e88199186906be0c0816303f6019400681830b4a30c40ccc65103ea01aa0c0c1fb02ce00340b181fb00ea27540b885a50ca216b20b8c17118bd059e22e80808207051c03a85a50aae040a0b1c1fb02c607ec2ab8fcf069a1694001813d03ea23540be826300ad058e9c68080826b40d412a903e8263137c39c410382fe077207ec4e30519010e0218b0e81930e6406440f98fa646fa07ac5ab1d6102d62d380b481df154417940e387de490206cc7310d7103461dc8ea6819f173c18b400d85fe003205fc0bf04f1029e2ee854e803f1e8c00f408f9116227c2bd408d8aa63342045c6ab198d01ee8cb897880871dec573403f8df2395a00bc5090805000e00180ef05fe00342f483d7221a005c10588070101005e1dd827707ae4434065820301a24e244e140038006059c00182ff001a005c6ee804300f625ac85085150b12162c61e830b007e10aa03dc5571bba041c3f183b301fa3a9a021c35912d631fa00bc07b0086000c6ee82ff001a0f5c25981fb1af6015c1078017124d01ee2f4800301de0bfc00685c70405010e0018ddd01de0bfc00688b911a9005e0bd828b22e601ea001c0030416000c17f800d077e002400b82f107ca066489c82950101005e001800900320bfc0068081052a2154368400385fe0034001801707660f5c1f685570ab6157c4e6823501fa19ea00bc86718fe0bf4218400381de0bfc0068003002e24a41d983d707da12cc4e58367028e05ec1458827102606dc0438234802f010c0fd80430b820efc001886711a2022c23a801681170bfc00683bf11a2170400185e910ce15bc3d980ef008612cc34983d707da0c7c190808b043a040c09a84a313061cbc04682bb089a116487b408d967a2e2483082612079022e1df88d10d4600042e081af0f3e0bfc18d800c80870efc46886bb0b82092c32a80030bd2219c2b781af08fe03bc17f800d040612cc0b187f5012e1a4c113808b0dca06540a7905920a6418481e8f010e5e1164021408b8bd2080c2e0879f0f820c9c07c8ee0800703bc0718003019e219c49484b3028e0a2c41288190ed6023c03acb0b0fa62c32001c0e3000603bc17f800d125227341d983d703f612cc0c0400381c603d404682ff001a029c04586d302660a5c110813100fe03bc2f483bf0b821ecc06c83d707da12cc1b38321039615a410e800300ea01ac48c82ab02fa0a1c7c441cb81de0bfc00682fd20ee01ac0ba81b7101e44a41459191191503d607181fb01de0bfc00683b307ae12cc07a8929139a060623b83cb028f321c3e98c8881eb0bfc00685e901de0f5c1d983ed06ce038c259879f11a217043d986a3062a0c7c00083a3028e15a410e846b00ea34441558065026a0eb415b8f1301e9051e17f800d0396038a07ac06b173a4e7c0bd8b7e81c70bfc00680e310ce0602071c5e901de080c0b185c309660bfc00683d701c647d444d8e1d04fe45bc32b824b03b5038e1d982ff001a0f5c1f685e90302234440580f5064215a407184a308d503d617f800d07ae0ecc1f688d1101606bc19080e3094611b48f4853880eb0f5c1d983ed0b821ecc36b81af0eba0c54190831f0b1218740a380f500ea029c110813501f622c401640c181f6102a053c27d01ee11e406080a681eb03ec07a41e7875a4e7a0e5c1030f8906be304860b05c9046623a8c3c81fb44d419086ee81f3177423a896881eb1b8c164823d0c69034e2209106819709dc069401782663da4065801681df0bfc00680f902321b9c07e886703ea07c42ab8009124e015c259834d01de083c35b80f50c4d03f608c816705fe003408c86e701de37740fa83b31d4e07c41b380fc823307c408c4169a33605a4473411985fe00348b781db01020bfc00687ed076607043cf85c10f6603e4295886703ce243207cc0f9023207d41ef849882330bfc00680f91b32006207ec9270d6e0d3407e83590232015a07cc1f501f2))))) (q (q (q (ReplayFast.packedGroup 6 0x33603e84d3019a06be1558299031b4e3403940cd89a6099c066414182a60aea066c4d3019a01cc2698d99271a0b441e040cd875a06ec03e84d5197a0ebc16581510392205c2ff81ed0f3a135416584d305a208c497f80d1065e0d9c066407d89a601cc03e80c8821b0f0c95540c989aa032a03ec38d019204341dd847f09a6045407083a9093e206c409881d101a02c403e81512396134c08a83d9077241b41b3814102ea26440d8807f0345050626984d511f2039c095808502821f84940407d8bfe134c08a83a9093e206c40981510bc20ee4094906d06ce06c40dc81750aa201f20a0c1af05a206fa086c4d301924bfc0a082d10519032608683bb076a134c08a84d50d92165c83689cf01910436269838d07760ea424f881b10a2165c3a884970655032670683d9038219840c6810d0e7a032412182bc89bb059403a44d982ca11da26ac0c709a707d403a44cf8f3a1e6c0ee44c98f9a2aaa263c36b1045099e385807284b73d8c3918f54849b096c864824d2139096e133825b20dd130634e84aa891f0b4c21f8f5e88b7001490193191e490b4e10380d308aa10f47a540d388b2115c069420785a6494422d844521fd04ee28d813a83d7123c34b81eb040d12ee86b90dd09123e9a254c19702f62d02247c697091e113421a8f4a891f3cfc22090e48907317c0ab8af688f316dc39643df9e42256a0efc5d507a636040ef43b7879e1c9a1d3cbf117f21f345fb428b852e084c065423d847a07c4145439f820e0e360f88254858f05449438478847f16d448a8878838716d498e408b83861ab404541c3847e3302060c1c301820b1c307417f82fa05fc59c42c7802200ea14acddf00663752076c6a30b0e0e343db8d1f006634aa01dc03b01da08b61cf838d00021a8c5324141852a0b6c1ef40e580ea120c177817b07960dac8e4882710ae0cfc11688250b8a0edc03980e522ba1ecc36083cb037a0bbc18b81db052e1d6c3ce83a702821f94085827307ae0b1a241c17b07960dac0ab908f0903020c09e447b86d60bbc3aa87c8851b0b54146447985de05449574477818e01d222ec6430c921cf2218c21d05ae042a1c4c4ed20ee17e41c4829e885f0e24729442b8ba605f4432400380062bd21afc00306bd059600181648853000c42f441780061c4220ac0032679104e0018be88823000c2ba440b80064c9a204c00325e1101e0018e9e87e3000c7ee43ef800615ca1f2c00322c90f8e0018c7887bf000c5de43c1800630b21dfc00319d10eee0018cec875f000c65c438780062c1a1c0c003196d0dee0018a9286d3000c3eb435b800613721acc00319910d3e0018c04869b000c5724337800630e2197c00318dd0cae0018c80864f000c64143218006321218ec00318e90c6e0018c1a862f000c667431580062f92185c00319b10bf60018cd685ef000c66d42f380062ada178c003166d0ba60018b2e85cb000c5a642e380062f12165c00318850aee0018c46856f000c62842b58006316a159c00318b90aae0018bec8533000c5ed429780062faa14ac00316d10a360018b608517000c58a427f80062df213ec003175509e60018b0884df000c577426380062b7212ac0031609093e0018a4c8497000c5d6423d80062b0a11cc00309a908d60018aa88463000c609422780062b52110c003160508760018ce6841f000c5a8420b800633aa0f6c003197507760018cf083b7000c67741cb80062fba0dfc003181d06be0018bd280fb01f43788dc0833311bc236856705d1060e04e812d254d003635186c5000200320c0c50f0c6a0b2a0b8c82b0baa42320b3c63f0845058e3d187a5027105660ac8abb01662afa0acc0af01622d72077c38710e1024e1d780ef02b2024c22690f682b311649b341478006327209ec0031751046e4978b568217000c615410780062d3a072c00301c9040e2ec859a81cb150498840e38006231a065c00318b1031e001832e8187104c559408d8006473203ac003154d01ce001931080cb1c5c0e083dd04ee0ed48a983a301ae031c17b810b138a00b202bd329004100661e081bf0031003613b83dd0042143c00640198eb21be4006c27707ba00848a4823b0186148c14f400984ee0ed48a9938912ed000e0018057001a00640048b3100ca060a006c0190012060c8b7807300ae0024006832b00ea12bc1f18c45099216842ab865a80eb01cc004832b0eee209440c80190306015c03a91190bae2b7a03ac009179101ce004800d1509015e00c800902e100667e7811b00063f3c09e800980ae00640ed8009001a0c9c42d8057003212bc16d82aa80af015c00c83f100e9015e03a8057003201cc38d800880e701cc00c873480eb00640048057001a17a46cc820280bb3ffc25d40578032015c004404380862c0202bc019271a015c03a805c80af37d402b407580ea4e3400c841481034dcc43e4057a71a01d400c800d069a017420b91ab1036204c0a8938d0032155c283805680eb0064004938d00e70064006892680a701cc0c940198032014c032c38106b5014e8b7801903e23f3c006892d13aa014c168850302060f8a029c01903e23f3c03a800d125a180c072866f0a861e1424c820b0aae172c35884cf046a014c127842e80a70034496855700ea172c35884d305fe05bc04640198032175c006931280330f6c7e7800d125a) (ReplayFast.packedGroup 6 0xb7c5ea423583f22cfa118c2170f9a32aa113c227151d085e10b8fcf194508ae0ff8146842f089c54782d9042d089e1008146844330fc4338c96842f45bc608421385921cec11d88c90d21083e0ff8aea8417160454a4207837e3dda0a0c4cd1fe9000e001814104c507ce7fa8ff71fe60fbc7e041e1891a122c80a41dd90321b2c3a9852e83ab10849d1841e83a71b1410f87670efd072e1d986b2837b485c8a38888832f16bc44f88191c62054c2aa84e306fa1214431410d81f610a4086875503fe2c341d48e31102e44a40cb8c330fe604c416d8bf6832f194c7e78cf8821b10a408681ff15f1043666980fb085216c43fe881722523f3c66a810d183e07e43a0811a821b3f3c66a842901f6334c2d887fd102e44a432981f9023503ee21481ff15be04342148c610f56312c07d8e310236205c8948fcf0402318c54289990ca6039c9458bfe821b318462f810d150a1f34631916f05b22ffa086c201085103ee0fc842881cb317c679875519a1038e1e5817b23922094413881910ae14bc19f83af06f216bc0e740c9818e032a059c0e5043a02cc193820f03ea17fc11a821d01920ad417781f1070e0ea40a881bb03ba133c1e680e3078203ec1c287f1039230a405480af075e1fec15540fb843a032415a823501c637841e040e383ba0f34267836b05de07c41c383a902a2087407182ab076a03ec139810d0392205c429834b00fa0bda086c2ab015202c415183e5075d03ee1d482ef099e07741e680e3055606ec1c283c90fe208440e48c29015237141d740e3837602bc13a8244819307d407140b389b2087407280b31b7e165c2a087510b3a032408682f305d2454424b40c9843a02cc6df85410b3a16142cb8751271a039426e82f1065e0cdc1a6831d09b6054440d88a11f8601f41f140b3816603941cf40b382ca071c101832b043a13749c680b305c60a6426d881710a63f3c03e81cb06960c52059c4dd01920eb40b2821d271a071c05980e103760ee4177836b02a20b1c0e4821310361fc4428830d0ea24e443d985bd02de34e41688285070a0f341b4890922c2236446580fb03da1b9c11840fb8c023df497d8f791eea131434240e5843a03ec1dd8477032e17543dc81d904060cac07280ca832f3f3c0ed4181879606f40f982732151034e10382d301a6123c7a4413184962ed2095c4a9032e31b207ccb590f9a2d5a004c20100110096306822a8043058c0ea400983ea07ec1378009025603ec01284b301f2008412a840b0ee616c414b813d03b6041c14585d507a648ec965938f102e0e0c185890106021e1c3c787bf07021b84098402184ee22bc10b802081f312cc06540d581f20872004c009115e035409e829705ba087206ac00907ae0fb41d288af03f600943c6878b0f0a07d409580fb09660f4437b91c501aa0d7409885c901ce04bc09e8d5f04aa0a5c0c082e9056e0b2c0be80b71f0906060a887fd0426482440b837f22520784083400982ca00941aa800903f603ec1338254825712cc07bc12b0195002601283d7076a09dc1359149025e03dc337915312f60024006842281f705941dd406b911a094c43f40258402059403583ba80430fac1eb82770042009417a406b83ea12cc11080cb01f2089c91d88172252041c0ed83d3232226640ba80e701f6074c10e823b04160d9c11383b10b6212cc06581512476206c428813d103a211412781bb07ba008414b828b00d64b2c3a887a90706410c1478301030202a41c086c30789008611d83dd04ee0ed4387802112620262137c4b308210886113820b0442099e2a181f50b620d9c25980cb027a041c185828b078e4e3a127c2270416080418b84b30f4e10a436f81c702de0ec41b383dd02a636e46dd87f707d6206c42880cb027a47e418782ed23ae0a2a125cb9d0eaa2dda113c201044507360e69256844707ec12a422184ee0ed41ee82170e1e008410587a119fe21d430e812f12f503ee10584b3200203ec0e9420b896608040b2824f04160ad462f87cd080a0aca105c24f040205940fa82270966088442083dd04960efc20982e5082a16c491d92cb102e0bb41bf912906c6197c0ba82fd2322088c105424b87ba099c12587cd229e0b740e5424b99fe1f34125426784fa0b741554221849e080411381fb0442099c67f827884cf07ec10081650f9a0e1a127c3dd0d360fb2113c4b30df2089a11ec94305f6064a113c2010821040e2da84750205085e1ee8df683a70f7415640b381660dec05b824e816702cc057826e837f06fc0d581a11d8506fe7b681a51d8106e60a8815715f106be62f81510905061686a90d908763cca03ec1f100f904ae1b7813c80fb01f497f84d3019b042c16a813c80fb07641cf80cd0702032403e80cd0656134c91d881b10a2125c1b58d5f07b21e9c095814709a601cc2ff84d52396042c21483f109ce1f842b18175248e1dcc1a0412b816248ec40e880d098a02140958d0124bd03362698073019201f46cc8185019a089c1a784c706350636933873c83171b0c4b141858bc207040e940cd89a60b4416a829700fa03241d583d909aa07640e083b50d961c5c4628217030a185c0b7801d09da0e242fc8211054608f413f80a9058d01f626980cd070e01f40c6826e819b01f40668380830b06140c540cd819a12bc1dd40cd80fa134c06680af035d)) (q (ReplayFast.packedGroup 6 0x209c12b881910ae2a8c0ca82270f2a2004297899314fa02a40d98a81009229c2099c7cd155604cc52f83d300ea12cc54b85af038e2a149c781511546095c54f894b0dbe05bc0de87f9204e1a8c24387390e7a40643218618850b07e452f41e9a38207a20fac3cb09ad077e0ce8f88820316dc08041bb82fa077a0d9c3b504ee44341eb8319126d01962b2923c801b03340fa81f104aa01d400681f500ca01d20cbc2db027900f62aa85ab02a6138c2e881bb02fa0f4c05d938f0e4e1c8441288270eea206444f88130fde08a427f81b30a6e065c31c803d050a0b2c3f48756866f0f4c215432585022f749024135867204d2190c3210649064e00d92b503250cbe2da930e864f0ad415b8cbc85ef1aa465742cd85ee0b3461842c7858e43b479d829921c10b1e19382c7050a43f2193cf4704fe3d4a192d0f122020a147ab4321864209f41468f408643439c1598f4c863b3bbc1458ee88637150c64342f19ec20a3488441d783ae2f2215cc2b922063d6c14290f2804b009444c42b9857243a41468f4285730acc17841dd85722e8a082c4bb020a077218acafb02a2069e626815315c1000e0c48f21060e000c0d38113035d069e0c29335053e1c748804003860e424c790886d0312069c04282190402000a0d3c1a71ec5093e1278a9e861f15fc2c0830e8623491c1ab9374861f48a42a3430d87c235ec06642a3854602140db406b864a01aa180d35513d50bf6392800085f7159444a4121823a04847ae423b8c1e040c11d871e846b08d477f42f785be0b645df42f59e8a09f47a842f3a1ea44141428f5c85e33d3c13e8f5a842b085413742c38bb21dc404f920685732dfc3bd8bb680df199c03741d184160b0a057c1d1015d07b6043809703da0ae479d848b1e810ae6244848d1ead07b6043809703da3b2c10fc4871d8d07b604b80871da1069e7aa848b1d9d04ce0fc8074825f200c40a8acb22c503be2b292b881c7025c15b8eca814b1d14052801e819f2a5c53e86af1561022625981f501120ed475382b907da080437481fb072603bc10f884d015204bc09983110e7a1ce43348691020e04f42038953019e042c2308d9d01c607b41af81a681c717541958255045e038a067c40704aa1c2c059810b0a5e205c8948b530c320bc4477871306b2033c44383e285e3214c3b987951be609ec0ba835f06860c8212cc56504b10836337820c812b44a446680e720e1023e0e48095011e2212174c751225604c215eccdf057a2e8a171c2e315550b9665e8c3119ea2d5458588ad19e50b7616e8b1885c70af453842dd857a2d52033c34700cd0b4e219835a859710cc8f342c988661a1211cc4330471025622f8094858f114404a42bd8cf2025215dc44f01290ade2628094856b134404a42b3889a0252156c44b01290aae22b80948547156404a429f888e025214cc44501290a3e2218094851b110404a428b887e0252144c43d01290a1621d8094850710e404a427f886e025213ec435012909e6213809484eb116404a427388aa025202ec5f700b9062e2ee818a825b424c1ef4045825a01120b3c73102cd09be23c84d882bf169c0af426b82c618b20f0d02503c23dd200ec01d072d099e0b9876c835b082424c40ff835a03fa131c4490129093e2ae80948137457404d87ae849741a424c421d80ee153a066c0cd0439091613b83b507ae0e8a042c0850129023e2d3808e847713bc30f423582423b620f5c23503d63b1211ac2350252048c9994235847606b411a423b9dd6049c7604235a6a22692118ceeb02423b5a115c14f1df101be03784bc8383260c0e081a103563bfa108c66d039d07068108ff5034a3baa049c09308e202520c2c4c3012905ae0f7888112a5059666881531615045e0c28094820b122c6c740898402059201bc0370c5e114c08b808881ef19248f640cd819a04f4385807300ea03dc7c9843081ef0b7414b40d583f601d2066c70b00e601d40b280d50775019609e82db052d00360e38115040603340e083b507aa03240a880c7038e045413b84a10ffe03dc032800d0e2e0a7c0b583a30422020c17692cb0b6209f2006c2770d8a003408287de82d709dc1da91530e2e0a7c4a28e19256a013c43a816b1dc901963658064844f030c55142218d86137c0b192f8842f3c3c1438ec884271ff40a88e88841f0cac1b580ca83d704a40918fa4830b061485e8f2f0882434a043c0870129034e23780d30129077625d8fa3090e3e920e7c46d03d6025202bc74700ad07261ff8094828f14244b340afa56a4b1a02ec8ab0d8e27ac14485b70bb2017204ac147041e084c65481c91946089c10b8cab028e02545ea81f9167e1fcc6088653115a20940ee8c92812b089c057821319520ec42d881c91946085c65581470bb2025464981f9167e073c40b91291332194c073917d182102560a3823508fe07246518283042632a42d88227042e32ac86f88ad102e304489483d70df2266439d873901ce18fc04a86dc842708ac57582171956051c11381f9167e16dc0e48ca30a822f549c68c931002205c89489990ca638040738c1118d21be410941c9844e051c1188ca903fe2bac11d84af17aa0eb405781c9102e44a412241c9839208a40a88220848b051c11d81f9167e085c6558475133202ec0739387193508ee0a38227046232a416c8c11002a) (q (ReplayFast.packedGroup 6 0x4b5430986690e7205340d1821b0832004c06c86dc84370824954414b830a04f40e981070a32002c24c81c7012e052c102821b0d26190c96a88990cd21ce43e186a3029a000412d81732552005c2a6824a84b73c1c9698f088437041c28c81d3001612640c2814b040a071c04b821b02e6096c68a8d1f0516346212dc14b027a041c28481c7012e09e41718aab1eaa348412d8403011109e639e827f029a1b2c00b824b94fa21fc1438cfc84373bfc781828b1df908160be8a5e8297041c0e3808714e1038e11b80e2819b021c065c08514e102b67998f3105163cd2036c2bd02fa0b7201cc4610e7900be14f8321005e21b49a7805103f500be01c802f051a0a6488881d306420a7c18990251d16047c09e8147033a41740fd92a9030a05ca01cc10706420a7c017910105560bc47398643023e04f40a391011f6204943978805155500be7a68f5705120bc409e802f06420a7c7a68f5705120bc41898ef11a4a047c0a38ed1019a032c01c814b0a3e4aa44368f17054214640e982871eca05cc5ef8ad10c760c24782806d0159052e08f8321053e34947a68f5705120bc40a381692609051e02892a9269e051c960402f9eae00bc190829f1e9a0a241788d25023e052c028934f028e04f4960414b83f600be190829f1e9a3d5c14482f106263bc428f92a910da3c5c0178051031a14640e98ed104963d9413c863b0612049c54b80ad00922942056c205029602dc05687b5106a086a14fc29f1e9a3d5c1458f62853f0a7c13a828d22150a7e889829f22010b065318a610152290215dc463060d0ace18e8eea85630bcc17a82b3051a43aa157c29f05163baa156c18d0292424a147d1d1040221a213fc45d084109ce3bc83391e3903fe07f81e084c74614059410184c60402099c2c702660b1c1398f3d04fa3d22139c2c7051a0acc871426384c609cc147426384fe0a2413190e484ff43bc13f90fe851f040414782bb21c10a0e1418fb902463d6a141c129024e3b4a080c10121da438c14590f68203040487e8283221d040613e82ad220d0026080800885370cbc00441c38386002214bd15f00110196032800883a30744004412f825e0022148c7cb0011096612c8008812b0254004427b85860022077c0ef001108ee11d800884d30bec004425d85d2002202ec05d0011095e40a800884ab0a44004423fa57200220d6c1ad0011082e105800883ab0754004422fa40e0022081c1030011088e11f8008844324ac00441998332002200ac0150011083e467800884131c7c0044203a0e20022100c257001100a601480088017002c00441ffa63e00220fec895001107ee43c800883f320c400441f7915600220f8d22d0011076e104800883a7158400441c78ace00220d8c5650011065e2ec8008831b16cc004418583f200220c0c5f5001105a62f9800882c316e4004415b8b6e00220a4c5b5001104f62f880088217002433885b50c56130409c41078402002200bc0171ecd03ee82b905f07de3f4206accf90ef63222066c1f70011032e0fe8008819300240ff8373043102fe3cf86df1a5a340c0dc80fa816748f40044089864e061454b407d8a62068477a4075a3120022024c1ff001100b61d9833080130024066400d86e209a412e400981aa1bd4006807504461c2c00480b301aa1be408580cb065601f408380c902f6056c0168367027a0224477877300922164415919103b5022637885230c321cf434481d3010e0d82016c0090e1602cc00680750192056c06580bf01aa1bc4376832b00fa041c0bd83b301120fb429183910ebe05840b49045065a00b414d813d02920b0420380870c09032e065813c82b70cac03e810703b61754443831681970a5c0068075059e056a064c00900fa041c195870b0166032c064818104a9035606a813c8303071c35340d5801a01d406a815b8b8e042a06ac00d00ea00247e781fb04aa06041f4870b016603541d98407065601f408384090e72056c11785b1076205ec351800103ea2094413881911ee215c67d87ad059e0cfc0a48751052e0bb44358330830300247e7870b016603541d98407065601f4083817b001a01d439c86a30e760fb475381fb0722042c34a8255045e0ec42d89047218e0abc0fa8fe5104a254447b92ad06590356195807d020e003403a80cb03f609549a081da801312cc0068075030207ec12a85b101960024085807d01aa041c328830a81ab0c340c0800d00ea07ec12a80cb2476205c06a827b03b5060600684dd0775056e07384b881ab01f408340c9801a0352063c4750bba088203ec4d3001b065c006829680e7497425c401991be0632006c13d00e601f408a800d0406006416a810a811b09f477e407d80e63f3c063807d0196032408380730e1602cc063807d01960454101832b05de1dcc04686e507560a14107817b02b6203c0d881b702ae15444af831682b705ec3cd82b102160f5c0c040c98656041c0e3815a811b031c065820f0a5602340838ef7065501f6039870b016607c406482552476076c195881710a60d2c03e830a81f303e45aa42cb86da2cea142c1ff090106ae0d581d9823a04a47e341c78baa076a0d9c64906a106160c28327155504ce155828904c63ce2086c94b021a046a054c133152e02a41428074815301d43dc81d90baa2a1c44386a71c0205ec54f8a85104a) (ReplayFast.packedGroup 6 0x32f405780bb0e5e1c9438c8f5702ce3d6205dc0af022a008465e828501b63f640b3872f0e4a048c08e8fb701763fb206dc021033632f205dc01b01c206144a29230815f008465e872f0e4a1c643959113222a108c32481ce8043044c05d8021172a041c54b80af0e7602e40cc8464815f2e5405d8113030a041c5a18a970106068c0a5849902fa01240c9823480430614010807d820e2a5a01fc7791e11008608986890d0e02ec7e78115077a01f40d3804901b600fc057811503d6057c1f483eb024a01dc472834909660d5c01480210dbe08f201fc1150362019410581eb0b06057c188803f11d5057e0e0812702bd036e03e80490226036c0d8820102de12cc4a881d081b7044c01480491f9e06fa057c1c7037d01f608980bb015e01f40d18115009200a4421407d822a044c05d814b0932068c02481930396071c770818f00fa08d2057c1130176052c0d181151f9e1e5425980db038e012405781890323076411840db9f9e044c05d814b0f2a12cc08a81a3009202bc06d81be8297068c08a804903620804421801b256a3b840c782310342062411a84b3032102ee089814b0176119c11f40bb830a02ec0e681cb8092072a0e6c029022502ee3b9873b0dc2041c0c28fcf198633145a183d30baa1efc05d89050092126440c8af304021fdc65741cb822632bc5a18fcf198a17541e98cc3037e2bcc0d8854b02a613ca07dc0fb20cd052e083814a837f330c5798caf198a2d0c19b8cb48297044c44d81bf08ce052a0dfc1bf1135052e0c2814a837f1cec0c2821a83772a5c0428eeb024e3b040c281a7809203843f98e748227041c0894041a00a402c818901f203201048134113832e069c08981ab831a00740c041a7834e1be43788097152e073c3989257005e0ae43d48b9705aa305a0d3c1970e76098c39c84b901b2007431f85911e2206142b58899043a1fcc05141a58e5e1cac82d419b998a1f34661418f83563b820c3c1c3159601d20bfcb0d02f71f34587413f99aa1f34669404d827e4db4906804d00e904960c2819480c7018c092892082f309b413a82c91196225c13a812905a5053668881c7029905ce1c783f7066105c60a783f3169105ae0988069205e3f2481383ef203d02ee1e98171017501f60d2807c82bf06fc10381df1d99031612680c482bb05740af8fad05323b2a0afc2ab05123b220aecfb31f5e0a347664159856e07240cd40db81b60baa0a5c21b04c504f60ac868a8277122c10f41378aaa057a08bc215052d036e274874304a90336066828d04ea39ba066cd210516345a065d3b71bad03161fc8f0e815b0a3412640a989c6054c11485ab02f102360bf8c7b02f62d1a036c5990b0e4d3c9ab886c80ab069c17f8157062900160548ab280070124043806d2606009400e808d031e061c02a80cd020e1c5400181cb00d1000e0c7818700aa033438a8005015a1c5415a81cb035e000c39e8149017e126c25f853e815b072c10c4087810e02b202ad09102760fec02a815d018a036a056c107019500167aa800508b609941a980ac819b0acc066901d051a408a06dcf67053503660cb84b4819b0acc15782752035023600e806d019a02340c2924b041d033620f81852495023600e806d0e2a041c15689552126127494b802526060234116853e811b0e741c7833106ea0c0c0248a85010a02fa036c107236e073a012c56b003b071c083809700da073c09e806d038e041c04b81d3031a1a4c00e808d00160ee424888670a82495c1f68025085a08441ea82b1001a0772046c01d038e01240c281d300da041c04b8499011a1a4444c8211206e0ac408b80cd01b209446ce827d0ed103660ee8bb5176e2c6456384b30ba21ef40be833516ed023604b863f0c8219140179045022e0ae43d48c6106de2ed200ec1c70d26074c0368107012e0d9c00e860d0c12234c31f8641005e023415c87a91afa071c08381d3093206142a880cd19f206ec5ab408d812e00bc24c8797206e0ae415887a901a9007606c83e9038e061409e806d020e025c0e986911132084472f82b1019a00744338137093206540ee814f03de023477d401d838e1a4c34886690e72041c04b806d042201240c2813d031a007402c80b70a9a009c00d80a2816f08242fe4059a71a1504070401d838e074c08383e9027a1a4404b806d11320334349821101b201240c2818d003a14740e68059271a150405b80e3064502de5388a7d14a22a5c0b580b7042e09f4763401d86ea025c334821101b6007413383650732426c05140db831a352429440d987d2071c349818503a601b408380970c8a3e7c9868691206e084433480cd0e721a8c565800101b2089400c81f7004e05cc24c80130346081412d40d990ce0c7c43592fd0bf902a652880a9156101b608381c7012e04f40c2814b01b2092c0e9808501b610640288173011209e40368efe81b7041c0e38097027a06140a580d9049602140248519001608cc0a6802f01da027c13f8d20813f14240c6859b01b6027a13fc0331a5908ce08381c7012e04f40c2814b01b2092c0e980850a32002c24c9377050608cc13c806d00660b7401788cd104e4664409801705460e3c1b393c284f33d540938ece8497071c39e845d0e761a8c0a680010346086c1fa842084371be400940d98296061428c800b038e041c04b86930c86)))) (q (q (ReplayFast.packedGroup 6 0x41c0298fcf009a00b40068009032e1c2c024873b076a1ce401480730d46148c13181b108c2126425a84b901461644009802700ee470402e842f053a0e4c0318a7100fa019c1b28043029e077482f40678f2a4c2425281310505018e0838fcf0e1607bc01080430f2a4c24252810d02a9010e08384990e9e0d943a8814f00b2030c06a91fb0085017608381b10932118403083b51f9e1c2c00c8293094a34cc3ca83e9033e053c02c80c303ba020c03840599e12415c82a80631f15014e016804d0e761a443628738809b00243788053009a1cea029c1070de2182400484b90d0e462c0098425003a034a026c107032e19ac25a84b901461644009821d2552009403c402d801a00b401cc6f1016e1ce2016c107001a002401c8475008a0c0409782090dda01340168a70809b0524361845d263900b60fe801d008a065c23a81490092058c09c81030e8a1d34026802d026201a41418027032100e601c800d0012014c08380b3031a012407081a30042004c11b895702b9014e083806680730034004801d00b21bb401c81cf020e003400e80590dda00e402480090056014c344816302720174033ca7d14e20b3c540405d820e007402480e1001a00240cb80eb0346004c258802302d205b452c87450b360a0c3a6802d0219014e08380e100a60214071802080a7041c54b805314f9016639d802b0e71014e083802f03da1abc539403988ba107436e80388057065c8ff863f260204e2006c0090056014c083815b03ee045c21681970442007402e804903f2002c1dc83ed001a01640b784f50e860f5409e80691f0209047608f751ee23dcc094833a80a7041c0158197044200740fb86150c121bc4024800b07720fb43b783910652028a015c197044200740fb8053005618543048613064a056c04d86a30f3e002c1dc83e90002476c3b7402b83ee056c0cb81f900160ee41f486a30d6a00aa029c1f702b6065c37686f103f2002c1dc83e90d4600ae27a8001014900260838e4d012e02e425c890b0de208bc23e869d032e1dc481d8b2d08c6119c00e855100a602b47e791f500fe012470c82a70e7a031c0048499004200ac25283d50dbe4994138816b06ce02740be811b00cd02760f981b70372015440888191cce2b7a015c10709321e54015814f018a054c02180fa805705c404e4009820e065c02481f7022e002c1dc842d00120a043c080a50ffe0fa4015813d00d207747c040c7820e2a5c551800503ee045c1dc8009050208643ff82c5028100160838004818b2be460f8b4519aa22b466940b9820e393411f4053820e47d404b80ef00a502b60d88df2813b3fd40938f6c80a301441f340998132094c12f907881333c641248f2a81273d7477f833d1e49023647a80f480df21b485f80c7260900de0058498806701bc5f0400d811a003401b80330cda1cc405c86f901be37c4121801107aa041c02483ed076a0ee413d81a3019d0236006803700661ce431f807301b21fcc0688f1080e3065400e849904560db41658c7719162b9c19b8c88808b0524022883d0d464c14035c027040501160fe801d006e0824022806b24a601c407b871508b60314056828b06723c52035c20300cb052402f404584060524022805f804e4c12022c1fd00be082423a925300e2011449a812f07d221aa022c03703fa0824929807108c601ac081840d032e4c040a48065040611d423f81ef018a1cbc11c889323c20114378861904d613bc13988b7048e04d2022c03703de1cbc083804480e3080c0a4917901e2073a02fc2090406007401b805f24a637b401580f7030d017e01b8149260a070c07884611bd901162328aaa80674d7c0198f0d04da421a01bc20301720822019c25f04c23cd2013c09d020e01240c2803301c2060c06e83451cea069c1da801504ee01440278945132e01140138071012605a445792790132191c0468593073a4ee4294802d017e032c18280ed00be06746d58da304da04a401b40ed9b2606940d7408d818209dc1da808c813303040b1808d813234da038c033022501160b381ce806706140248107006608240468071008a48c4382811c811b082401984a3039e1cc408a869280f311ac099403388ea065c25a8185020e012411181c300a2048c918807900ee01c438b8119038607f4949803308c219a496a4033823e070c0fc8149032e1cf404690370df608340768295033a36e40198dae811b014491b808d11da080403292de811b06141ca839b0b2a153c1b282fd011a375468281791b99046608380490446070c0288123032e040c04f81190e9240dc80181150e79027e0288049020e082c04f856b0a7a051c39e92df206e48da08cc103030a041c02482230386014409180230292046403284f08247030438b860f048a0514081411d87ae061408383b501ae475435f92b70c1d04560cb811303fe11d4230883b04ad044e0c28049020e065c0708e75034e00544a2863f02ce448c36a40bb82b61e9c0148065165630d456b8c1f007a309a057c01312ad01f603e80af0176012408a8021197a066c0898fd923d238644de40bb817604540578021197a044c1da819b206e0f6c1f681851686048c0d6811d02fa0d5c0d24123830a06c42a1820b036238449ba411d830a049409581a48227008465e80db85be2f7a05dc0af022a025a057c07d0042) (q (ReplayFast.packedGroup 6 0x41c05e407982b2003a03bc00501f101ce083898a80e30014193800e80df08dc007406d800a022a035c005074d01a6002810880cf001491b4063820e1262030c2bf001d004e083801280bb041c6a8405b820e0242011c1070045016608388ea80af041c04b40558162003a029c4cb001d01460028cde809f0014668404d800a2d52021c00518bd01060028b0a807b0b84007403b800a32f201cc00f020e00140ed916f19e630c473380e9079e205c894865f03ea0c6c24c4037812a227201ac00f002a00cc1708b6a80670b640074031800a2d546688b0b002233d2007c107007606140248041008600c452f81f900161a8c3a88033154609641008005020e00d4044893d152e00ec54f80370392054c173889d11462294894888f104246444cc8493016a05dc01c800e8067041c01d83d3006a2a5c2d7938f007a00ca021c10714a101060028107099200ee083803b156500fe0cb81aa80730014083803880770014083916f150200e653882d7155500de083824e806b041c0228a7080672a144338a9e806300140838aab0f9a2ac200cc197020e012423a814912b2183c060810309d6082430f877d0836035c0408018805b001471e402b88d20402014c1b108d100960d89246802b12bc00a4021800a1a4a00fc10700f5007617f801d00aa1b7c0b7801f01ca0b845da401f99e601f42659026803b0bfc36f816f003a007c0a88021004a01f405886a91efe041c5cd8e19103d009617f82f701c900861d582ff10ba03943e68cd522de06a200fcaf9003b041c010801f003a02ac24c854302f62c2a00ec07d003a0086083875502ae0bfc36f816f037a01f405886a91efe38649988083175d007e00f8ae7037a01f43548c86803f16a43aa8157075611ec1b582ef00fa47e400ec6a91615005e07f810480230cdc01e4001820e1b6c35180e10aa201ec0088cbd16162fc42d78801103a206c44788a105a230c48b7819719ea1e7400081b1038e337c66880a909c617441fe8137002d00060838cbd0f3e02242498495039211cc66880010a16002a008c6db003a00441b383b91d4e0b3200ec10700f61b6c07085510362071c06d84cb05be2b445f38be30b5e02a4271822907fa206c45080178aa2054c280875104de05bc27d4011820e01ec04480db010a154416f8ad10b5e084c0eb81530e56023a006c107003a003423f80110076000468a8d1f00b61c8c20b401188ea065c25b8011002e4c040324011809211d40cb84b7003a034c00882090e0a18540e78149020e061401184f1241a166c05f839d000e05ca00bc011002e007400f81cf081a0be41048475032e12dc0b1823b000a1c2200fc1cf08ea065c25b806508ea065c10486fb081a4afc0a486a3000209ac81b401d8022005c0fe846100d601d200dc197004e12da00bc56b03f90046006801104d2005c0008d150d460a2c0e1806d1a3d005e13482090292065c08181810f46033400c866900de1a4a008c01b03fa11d40cb84b7021e004427585950b2606c41078019002e16542c98209032e027a00cc1b10031006e27584ed003606c400c810709da13ac00d81b1029211d41048197096e01443be820f0c3e0614009401b841211d40cb84b70292034c03c86690c86014400d400d801a07f200dc139260212aa006cd1b1a32040c0068475029214fc0a18475032e22dc25b400d88ea065c25b80270019006623a8257039e062c349400d83fa346c68c810308ea01140a4877d001a14ac29e84eb1cae3d1c0858f25012600ca006c1071dfe07f40a4877d08ea129c68d8d190206065c2b5840f096e3d1c11d800d030a008a006c1071a323fbc2788f5d0e8a14cc01b4005800a0a4400287f3000a1be439d80050df212e40838005003203440058873001a0ccc1b386f90e721ad41dc87a70c7e04440d380c107ae0124073801d0aa205a400d86910272045c0e281b1003e0dd402b884902ea00840648aa3036a203c40891291032233452a4021800a1be40068049003a05bc01082a90e1600943dd8029010607bc0938ed48053041c034813d1f010096300836911662372010c01d0132041c034813d1ef9006e083800d032e001437c87390c7e006406884b50b220ccc1b3800b0222069c02480e7003a154445c86150d0e19ac9688025014e05d400d808501c606dc0dd880f080244a416d8b1303c62e6200dc10714fa041c52881e7153d006600286f90e7200e4015400d800a1be41314009961a054c6694005830a065c0168005029211d4365931d096a1cf437892d508c207f2002c107005a003400481970e16013401486ed0dea0124030805300ba00c4031802509321a24230801b006a05a400281a30042004c25888e50086006413580830966053c0ee805920bd00d60838049034e013c13d401b820e01740298009001a00b4026804900521bd40188063004a118424c801d0dd20a840d388430036064c1218035058229c40be803f094a032436f894b008100fe0838795044e00fa01ac1070932064401a806909661e540a781dd02423f42031c107003a06c409692570d220ae432289bd0042210c00d877f048609744a582b703dd0176083802d0e7a1b14029801d00521bd4024800d0012073c0a684250436068c0024053832e06040c6802d0012014c08380af047d014e096807880874d2409d850c8053) (ReplayFast.packedGroup 4 0xfc1018087000e003c0398081001207e403e4009802601c401f81e10372002457c8c4b00aa0a5c7d48fb70d5224e2004c03f0372072403c90f115be1aa414b8008802700fc01d804f00f20102007c071007e00bc79d800f00760724027400f8e3a00847aa4007800a06c40438071007e0aec43b886d005e3bac7aa871d0105000e00281b100061e7c1c783a1000e0124032802700e201f46ab82a500dd000e00281690362012402f8071010e000c0fc8005036200fc0c2802700b6004c01181fb1d9605b40ea934700f9000e00180e7000a06c48b787ed0092009c0fc9153003201dc00f806b00e2021c030806d1f6d000e00281b10042000a002c03f03fa00ac05980ef041607440ad8161230a009403e801d005211bc03d81b306a2003c306805922d6001400b9144803b07f401580b302b601f4105802503a203bc8c28161007e059c013800500b2003c8b5802d002f03bc01380b3230a0744187894d096601fc0258047003a010a007c02b01de074402c81fd004e02cc0ad807d03ca46140b0803f001e019c0428013061e014c4ab81f1051e005a02cd16f0a860162015c02103fa00fc0698307005500760298016801f01740344005800a00740074001801e00140004085800a0b940074083800a0592040c10703d101fe00289ba80f7))) (q (ReplayFast.packedGroup 3 0xc00281db007e06140ad8049006202cc0fc8001002a15ac01980ba800b012400281850006018c01f8031000e05fc00180630aaa01dc2e9800900221dcc67c80fd0762221c631808d19161d4407984ac800f00fc09f40058006018c01f903722de1dcc0c28007000a01f40228b19173a00260be85d30e4e0ddc05040058006018c8b790370ee6001c0028009007a2c62004c00300c600fc2e9817d0066307c61983b10141001e01f8ad715f20edc55c4005808200e40264003800a00fc001800708ea002400d8074801303dc0d880870019001e00281b1000600fc7908021000a06c402b81ce8007012400280030362) (q (ReplayFast.packedGroup 1 0x1c5a2838b1645001e0018005000201140058751007e2e7401b80f48007000402280031745000600281f902b6012400180b30002001c01a8050800f) (ReplayFast.packedGroup 0 0x1240008045158e000c0028001095e002c3a88185007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37550 : (runProg 6 (evenMask 217) (s37550,get4 s37550 0) p37550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h84 h88 h96 h99 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z7207 u104 104),(R u1 Z3 1)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z4664 u60 60) u124 124),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1733,Z5520,Z1733,Z1733⟩,⟨(R u49 Z2495 49),Z6386,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u12 Z146 12),Z3651,(R Z7513 u99 99),(R u12 Z146 12)⟩,⟨Z1091,(R (R Z4823 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1925,(R (R Z5699 u60 60) u124 124),Z1925,Z1925⟩,⟨(R Z2652 u60 60),(R Z6602 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 Z335 103),Z3880,(R (R Z7771 u99 99) u104 104),(R u103 Z335 103)⟩,⟨Z1316,(R (R Z5180 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2159,Z5962,Z2159,Z2159⟩,⟨(R u103 Z2830 103),Z6772,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z531,(R Z4280 u84 84),Z531,Z531⟩,⟨(R u29 Z1476 29),(R Z5373 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R Z6134 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3025,Z6915,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,(R Z7265 u104 104),(R u65 Z27 65)⟩,⟨Z929,Z4708,Z929,Z929⟩,⟨Z1761,Z5570,Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6430,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R Z7537 u99 99),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z4890,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z5782,Z1968,Z1968⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R u24 Z363 24),Z3994,Z7846,(R u24 Z363 24)⟩,⟨Z1349,Z5218,Z1349,Z1349⟩,⟨Z2182,Z6008,Z2182,Z2182⟩,⟨(R u24 Z2853 24),Z6808,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4358 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1497 93),(R Z5404 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),Z6194,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6963 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7316,(R u1 Z44 1)⟩,⟨(R Z984 u84 84),Z4751,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,Z5618,Z1825,Z1825⟩,⟨(R u113 Z2550 113),Z6514,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3763,(R Z7580 u104 104),Z277⟩,⟨Z1193,(R Z5081 u84 84),Z1193,Z1193⟩,⟨Z2041,Z5813,Z2041,Z2041⟩,⟨Z2771,Z6714,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4039 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5279,Z1383,Z1383⟩,⟨Z2221,Z6046,Z2221,Z2221⟩,⟨(R u49 Z2901 49),Z6843,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4416,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z5433,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),Z6242,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3255,Z7037,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,Z7377,(R u1 Z91 1)⟩,⟨(R u24 Z1002 24),Z4782,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1858,(R (R Z5650 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6560,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z297,Z3824,(R (R Z7733 u99 99) u104 104),Z297⟩,⟨(R u24 Z1220 24),Z5125,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2083,(R (R Z5860 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2787,Z6741,Z2787,Z2787⟩⟩,⟨⟨Z495,(R (R Z4180 u60 60) u124 124),Z495,Z495⟩,⟨Z1408,(R Z5322 u84 84),Z1408,Z1408⟩,⟨Z2269,Z6080,Z2269,Z2269⟩,⟨Z2989,Z6864,Z2989,Z2989⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4579 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),Z5479,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z6286,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,Z7092,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3386,Z7216,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4679,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R (R Z5529 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2506 113),Z6406,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z164,Z3671,Z7517,Z164⟩,⟨(R u24 Z1108 24),Z4859,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1937,(R (R Z5705 u60 60) u124 124),Z1937,Z1937⟩,⟨Z2666,(R Z6610 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u103 Z342 103),Z3887,(R Z7777 u99 99),(R u103 Z342 103)⟩,⟨Z1327,Z5186,Z1327,Z1327⟩,⟨Z2164,Z5976,Z2164,Z2164⟩,⟨Z2835,Z6777,Z2835,Z2835⟩⟩,⟨⟨Z555,(R (R (R Z4304 u60 60) u84 84) u124 124),Z555,Z555⟩,⟨(R u93 Z1485 93),(R Z5378 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6146,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,Z6925,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,Z7273,(R u65 Z31 65)⟩,⟨(R Z933 u84 84),Z4716,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1786 u39 39),Z5577,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,Z6438,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3718,(R Z7542 u104 104),Z247⟩,⟨Z1148,Z4896,Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R (R Z5786 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2748,Z6664,Z2748,Z2748⟩⟩,⟨⟨(R u24 Z372 24),Z4011,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1354,Z5231,Z1354,Z1354⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨(R u64 Z2857 64),Z6812,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4367,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1506 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),(R Z6202 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3169 64),(R Z6993 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,Z7322,(R u65 Z64 65)⟩,⟨(R u24 Z990 24),Z4758,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1829,Z5634,Z1829,Z1829⟩,⟨(R u113 Z2554 113),(R Z6534 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3794,(R Z7599 u99 99),Z285⟩,⟨(R Z1197 u88 88),Z5088,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2045,Z5838,Z2045,Z2045⟩,⟨Z2775,(R Z6722 u99 99),Z2775,Z2775⟩⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,⟨Z1389,(R (R Z5300 u60 60) u124 124),Z1389,Z1389⟩,⟨(R Z2237 u99 99),Z6058,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2933 113),(R Z6849 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4458 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R Z6258 u99 99),Z2382,Z2382⟩,⟨(R Z3261 u128 128),Z7050,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z7390,(R u1 Z101 1)⟩,⟨(R u24 Z1006 24),(R Z4787 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5669 u60 60) u124 124),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2602 113),(R (R Z6572 u99 99) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3848,(R Z7738 u99 99),Z308⟩,⟨(R (R u24 Z1226 24) u32 32),Z5148,(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨(R u109 Z2115 109),Z5864,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2812 u39 39),(R Z6755 u99 99),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z505,Z4215,Z505,Z505⟩,⟨Z1415,(R Z5335 u84 84),Z1415,Z1415⟩,⟨(R (R Z2291 u76 76) u124 124),Z6088,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),Z6887,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4588,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5499,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩,⟨Z3326,(R Z7145 u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R Z7240 u104 104),(R u65 Z19 65)⟩,⟨Z883,Z4688,Z883,Z883⟩,⟨Z1752,(R (R Z5548 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u113 Z2510 113),(R Z6414 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3679,Z7525,(R Z189 u76 76)⟩,⟨Z1127,Z4870,Z1127,Z1127⟩,⟨Z1946,Z5757,Z1946,Z1946⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6620 u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3958,(R Z7798 u104 104),(R u103 Z346 103)⟩,⟨Z1335,(R Z5198 u84 84),Z1335,Z1335⟩,⟨Z2172,Z5990,Z2172,Z2172⟩,⟨(R u24 Z2844 24),(R Z6798 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z559 u76 76),Z4332,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5383 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3046 u124 124),Z6949,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7284,(R u1 Z36 1)⟩,⟨Z953,(R (R Z4723 u60 60) u124 124),Z953,Z953⟩,⟨(R Z1791 u39 39),(R (R Z5581 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6494,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3724,Z7548,Z262⟩,⟨Z1160,(R (R Z4901 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u103 Z2019 103),Z5800,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2757,Z6678,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z384 80),Z4023,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1358,(R (R Z5244 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2199,Z6024,Z2199,Z2199⟩,⟨Z2867,(R Z6830 u99 99),Z2867,Z2867⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4399,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1510 29),(R Z5413 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),Z6212,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3206 u128 128),(R Z7004 u99 99),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7346,(R u65 Z68 65)⟩,⟨(R u24 Z994 24),(R (R Z4765 u60 60) u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6542,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3800,Z7625,Z289⟩,⟨(R u24 Z1204 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2049,(R (R Z5847 u60 60) u124 124),Z2049,Z2049⟩,⟨Z2779,Z6726,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z471 12),Z4135,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1393,Z5305,Z1393,Z1393⟩,⟨Z2242,(R Z6066 u99 99),Z2242,Z2242⟩,⟨Z2946,(R Z6854 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4504 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1568 29),Z5467,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z6266,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3272 64),Z7066,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z7493 u104 104),(R u65 Z115 65)⟩,⟨Z1013,(R (R (R Z4796 u60 60) u84 84) u124 124),Z1013,Z1013⟩,⟨(R Z1870 u104 104),(R (R Z5677 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2614 113),(R Z6582 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3861,(R Z7743 u104 104),(R Z324 u39 39)⟩,⟨(R u93 Z1281 93),Z5161,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z5868,Z2133,Z2133⟩,⟨(R u103 Z2819 103),Z6759,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z509 u76 76),Z4247,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z5343 u84 84),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2298 45),Z6096,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2998 u124 124),Z6904,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4607,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5503 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),(R Z6366 u99 99),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3337,Z7178,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,Z7254,(R u65 Z23 65)⟩,⟨Z907,(R (R Z4698 u60 60) u124 124),Z907,Z907⟩,⟨Z1756,Z5558,Z1756,Z1756⟩,⟨(R u113 Z2514 113),Z6422,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3696,(R (R Z7531 u99 99) u104 104),Z194⟩,⟨Z1139,Z4875,Z1139,Z1139⟩,⟨Z1950,Z5775,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6636,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z3988 u84 84),(R Z7810 u104 104),(R u24 Z356 24)⟩,⟨Z1344,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1344,Z1344⟩,⟨Z2176,(R Z5998 u104 104),Z2176,Z2176⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6802,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4348,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5389 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3050 u124 124),Z6953,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R Z7311 u99 99),(R u1 Z40 1)⟩,⟨Z979,(R (R Z4727 u60 60) u124 124),Z979,Z979⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R Z6504 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z269,Z3756,Z7555,Z269⟩,⟨Z1187,(R (R Z5070 u60 60) u124 124),Z1187,Z1187⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5809,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2764,Z6694,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z4035,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5254,Z1368,Z1368⟩,⟨Z2212,Z6035,Z2212,Z2212⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6839 u99 99),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4411 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5417 u84 84),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2359 109),Z6222,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3211,(R Z7013 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3578,(R Z7370 u104 104),Z87⟩,⟨Z998,Z4774,Z998,Z998⟩,⟨Z1837,(R (R Z5644 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6552,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3818,(R (R Z7697 u99 99) u104 104),Z293⟩,⟨(R u24 Z1211 24),Z5114,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R Z2053 u39 39),(R (R Z5854 u60 60) u124 124),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2783,Z6732,Z2783,Z2783⟩⟩,⟨⟨Z477,Z4156,Z477,Z477⟩,⟨Z1400,(R (R Z5311 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u12 Z2251 12),Z6074,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2970 u60 60),(R Z6859 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z724,Z4563,Z724,Z724⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5475,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6274,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 (R (R Z3289 u32 32) u60 60) 64),(R Z7086 u99 99),(R u64 (R (R Z3289 u32 32) u60 60) 64),(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,Z7497,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4804,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5693,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2647,(R Z6590 u99 99),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z330 103),Z3875,Z7749,(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,(R (R Z5872 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u103 Z2823 103),Z6768,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4256 u84 84),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1469 29),(R Z5353 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z6118,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3015,Z6911,Z3015,Z3015⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4615,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5507 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z6378,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,Z7202,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7209,(R u1 Z4 1)⟩,⟨(R u80 (R Z825 u76 76) 80),Z4667,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1734,Z5523,Z1734,Z1734⟩,⟨(R u49 Z2498 49),Z6390,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u12 Z158 12),Z3652,(R Z7514 u104 104),(R u12 Z158 12)⟩,⟨Z1095,Z4831,Z1095,Z1095⟩,⟨Z1928,Z5700,Z1928,Z1928⟩,⟨(R Z2653 u60 60),(R Z6604 u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3881,(R (R Z7773 u99 99) u104 104),(R u103 Z336 103)⟩,⟨Z1321,Z5183,Z1321,Z1321⟩,⟨Z2160,Z5964,Z2160,Z2160⟩,⟨Z2831,Z6773,Z2831,Z2831⟩⟩,⟨⟨Z550,(R Z4288 u84 84),Z550,Z550⟩,⟨(R u29 Z1477 29),(R Z5375 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z6136 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z6918,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,(R Z7266 u104 104),(R u65 Z28 65)⟩,⟨(R Z930 u84 84),(R (R Z4711 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,Z5571,Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,(R Z7539 u104 104),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R (R Z4891 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,(R (R Z5783 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨(R u24 Z365 24),Z3996,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1350,(R (R Z5219 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2183,Z6010,Z2183,Z2183⟩,⟨(R u64 Z2854 64),(R Z6809 u99 99),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4359 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2332 45),Z6196,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6982,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3514,Z7317,(R u1 Z45 1)⟩,⟨(R Z985 u84 84),(R Z4752 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1826,Z5620,Z1826,Z1826⟩,⟨(R u113 Z2551 113),Z6516,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z3765,Z7582,Z281⟩,⟨Z1194,(R Z5083 u84 84),Z1194,Z1194⟩,⟨Z2042,(R (R Z5814 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2772,Z6715,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4040 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,(R (R Z5282 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2222,Z6048,Z2222,Z2222⟩,⟨(R u113 Z2921 113),Z6845,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4418,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z6250,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3258 u128 128),Z7039,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,Z7378,(R u1 Z92 1)⟩,⟨Z1003,Z4783,Z1003,Z1003⟩,⟨Z1859,(R (R Z5651 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z6562,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3825,(R Z7734 u99 99),Z298⟩,⟨(R (R u24 Z1222 24) u32 32),Z5126,(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨(R u45 Z2084 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2809,Z6751,Z2809,Z2809⟩⟩,⟨⟨Z502,Z4183,Z502,Z502⟩,⟨Z1409,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1409,Z1409⟩,⟨Z2270,Z6082,Z2270,Z2270⟩,⟨Z2990,Z6869,Z2990,Z2990⟩⟩,⟨⟨Z750,(R (R Z4580 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1593 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6288,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3320,Z7093,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,Z7224,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4683 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z5531,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6408,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z174,Z3672,(R Z7522 u99 99),Z174⟩,⟨(R u24 Z1111 24),Z4862,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1940,(R (R Z5706 u60 60) u124 124),Z1940,Z1940⟩,⟨(R Z2675 u124 124),(R Z6612 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z343,Z3889,(R Z7782 u99 99),Z343⟩,⟨Z1328,(R (R Z5187 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2165,Z5978,Z2165,Z2165⟩,⟨Z2840,Z6793,Z2840,Z2840⟩⟩,⟨⟨Z556,(R Z4308 u84 84),Z556,Z556⟩,⟨(R u93 Z1486 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z6148,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z6930,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7275,(R u65 Z32 65)⟩,⟨Z934,Z4719,Z934,Z934⟩,⟨(R Z1787 u39 39),(R (R Z5578 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z6440,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3719,(R Z7543 u104 104),Z255⟩,⟨(R u24 Z1154 24),(R (R Z4898 u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1974 u104 104),(R (R Z5787 u60 60) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2749,Z6666,Z2749,Z2749⟩⟩,⟨⟨(R Z375 u16 16),Z4012,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1355,(R (R Z5232 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6814,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4368,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),(R Z5410 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),(R Z6204 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3171 64),Z6994,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3547,(R Z7323 u99 99),(R u65 Z65 65)⟩,⟨Z991,Z4761,Z991,Z991⟩,⟨Z1830,(R (R Z5635 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2555 113),(R Z6536 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3795,(R Z7606 u104 104),Z286⟩,⟨(R Z1198 u88 88),Z5089,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2046,Z5839,Z2046,Z2046⟩,⟨Z2776,(R Z6723 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z460 12),Z4123,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1390,Z5302,Z1390,Z1390⟩,⟨(R Z2239 u99 99),Z6060,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2934 113),(R Z6850 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4459 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1565 29),Z5442,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R Z6260 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3263,Z7054,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,Z7490,(R u1 Z102 1)⟩,⟨(R u24 Z1007 24),(R Z4790 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5673,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2603 113),(R Z6574 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z3854,(R Z7739 u99 99),Z321⟩,⟨(R (R u24 Z1227 24) u32 32),(R (R Z5154 u60 60) u124 124),(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨(R u109 Z2121 109),Z5865,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,(R Z6756 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z506 u76 76),Z4216,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1416 12),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6090,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),(R Z6893 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z767,Z4593,Z767,Z767⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5500 u60 60) u124 124),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u64 Z2449 64),Z6360,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3327,(R Z7146 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R Z7248 u99 99),(R u65 Z20 65)⟩,⟨Z894,Z4691,Z894,Z894⟩,⟨Z1753,Z5554,Z1753,Z1753⟩,⟨(R u113 Z2511 113),(R Z6416 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3689,Z7527,(R (R Z191 u76 76) u84 84)⟩,⟨Z1128,Z4871,Z1128,Z1128⟩,⟨Z1947,(R (R Z5758 u60 60) u124 124),Z1947,Z1947⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6624 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z347,Z3979,(R Z7803 u104 104),Z347⟩,⟨Z1336,(R Z5199 u84 84),Z1336,Z1336⟩,⟨Z2173,Z5992,Z2173,Z2173⟩,⟨(R u64 Z2845 64),Z6799,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4334,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5386 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6172,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u124 124),(R Z6950 u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z7285,(R u1 Z37 1)⟩,⟨Z959,(R (R Z4724 u60 60) u124 124),Z959,Z959⟩,⟨Z1818,(R (R Z5584 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2527 49),Z6496,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3733,Z7550,Z263⟩,⟨Z1167,(R (R Z4902 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2023 103),Z5801,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2760,Z6680,Z2760,Z2760⟩⟩,⟨⟨(R u80 Z390 80),Z4027,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1359,Z5248,Z1359,Z1359⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6831 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4406,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5414 u84 84),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2356 109),Z6214,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3207 u128 128),(R Z7009 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7355,(R u65 Z69 65)⟩,⟨(R u24 Z995 24),(R Z4768 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨Z2574,Z6546,Z2574,Z2574⟩⟩,⟨⟨Z290,Z3811,(R Z7688 u99 99),Z290⟩,⟨(R u24 Z1205 24),Z5106,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2050,(R (R Z5850 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2780,Z6728,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z472 12),Z4151,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1394,Z5306,Z1394,Z1394⟩,⟨Z2243,(R Z6068 u99 99),Z2243,Z2243⟩,⟨Z2952,(R Z6856 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z709 80),Z4553,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1569 29),Z5468,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z6267,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3278 64),Z7082,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7494,(R u65 Z116 65)⟩,⟨Z1042,(R Z4797 u84 84),Z1042,Z1042⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z6584 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3866,(R Z7745 u104 104),(R Z325 u39 39)⟩,⟨(R u93 Z1286 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R (R Z5869 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2820,Z6761,Z2820,Z2820⟩⟩,⟨⟨(R Z511 u76 76),Z4248,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u96 Z1440 96),(R Z5345 u84 84),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2299 45),Z6106,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z6906,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z807 80),Z4608,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5504,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),(R Z6368 u99 99),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3351,(R Z7179 u99 99),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R (R Z7257 u99 99) u104 104),(R u65 Z24 65)⟩,⟨Z908,(R (R Z4699 u60 60) u124 124),Z908,Z908⟩,⟨Z1757,Z5567,Z1757,Z1757⟩,⟨(R u113 Z2515 113),Z6424,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3706,(R Z7532 u99 99),(R u1 Z195 1)⟩,⟨Z1140,Z4883,Z1140,Z1140⟩,⟨Z1956,(R (R Z5776 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6640,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z357,Z3990,Z7825,Z357⟩,⟨Z1345,Z5209,Z1345,Z1345⟩,⟨Z2177,(R Z6000 u104 104),Z2177,Z2177⟩,⟨(R u24 Z2850 24),Z6803,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z564,Z4354,Z564,Z564⟩,⟨(R u93 Z1494 93),(R Z5399 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6955,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R Z7312 u104 104),(R u1 Z41 1)⟩,⟨Z980,(R (R Z4728 u60 60) u124 124),Z980,Z980⟩,⟨Z1822,(R (R Z5595 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6508,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z3758,Z7559,Z270⟩,⟨Z1190,(R Z5073 u84 84),Z1190,Z1190⟩,⟨(R (R u103 Z2027 103) u104 104),Z5810,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2768,Z6696,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z5255 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2215,Z6036,Z2215,Z2215⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6840 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4412 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z5422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z6224,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3216 64),Z7017,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z88,Z3581,(R Z7371 u104 104),Z88⟩,⟨Z999,Z4775,Z999,Z999⟩,⟨Z1838,Z5645,Z1838,Z1838⟩,⟨(R u49 Z2578 49),Z6554,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z294,Z3821,(R Z7706 u104 104),Z294⟩,⟨(R u24 Z1213 24),Z5118,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2054 u39 39),Z5855,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2784,Z6734,Z2784,Z2784⟩⟩,⟨⟨Z478,Z4163,Z478,Z478⟩,⟨Z1402,(R Z5317 u84 84),Z1402,Z1402⟩,⟨(R u12 Z2255 12),Z6075,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2978,(R Z6860 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z745 u16 16),Z4565,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5476,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2411 109),Z6276,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 (R (R Z3290 u32 32) u60 60) 64),(R Z7087 u104 104),(R u64 (R (R Z3290 u32 32) u60 60) 64),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,Z7498,(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4809,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5694,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2649 u60 60),(R Z6592 u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z332,Z3876,Z7761,Z332⟩,⟨(R u93 Z1299 93),Z5176,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z5954,Z2156,Z2156⟩,⟨(R u103 Z2827 103),Z6769,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4273 u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1470 29),(R Z5354 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z6126,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z6912,Z3018,Z3018⟩⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z4616,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),Z6380,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,Z7212,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4668,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5527,Z1735,Z1735⟩,⟨(R u49 Z2499 49),Z6392,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3653,Z7515,(R u12 Z159 12)⟩,⟨(R u24 Z1096 24),(R (R Z4835 u60 60) u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1931,Z5701,Z1931,Z1931⟩,⟨(R Z2654 u60 60),(R Z6606 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z340,Z3882,(R (R Z7774 u99 99) u104 104),Z340⟩,⟨Z1322,(R (R Z5184 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2161,Z5966,Z2161,Z2161⟩,⟨(R u103 Z2832 103),Z6774,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z551,(R Z4300 u84 84),Z551,Z551⟩,⟨(R u29 Z1483 29),(R Z5376 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),(R Z6138 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,Z6921,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R Z7267 u104 104),(R u65 Z29 65)⟩,⟨(R Z931 u84 84),(R (R Z4712 u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,Z5573,Z1763,Z1763⟩,⟨(R u113 Z2520 113),Z6434,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3715,(R Z7540 u104 104),(R u65 Z239 65)⟩,⟨Z1146,Z4894,Z1146,Z1146⟩,⟨(R Z1971 u104 104),Z5784,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2736,Z6660,Z2736,Z2736⟩⟩,⟨⟨Z366,Z3999,Z366,Z366⟩,⟨Z1352,Z5229,Z1352,Z1352⟩,⟨Z2184,Z6012,Z2184,Z2184⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z6810 u104 104),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4360 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1500,(R Z5407 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2333 45),(R Z6198 u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6984 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,Z7318,(R u65 Z62 65)⟩,⟨(R Z986 u84 84),Z4754,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,(R (R Z5622 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2552 113),Z6518,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z3767,Z7583,Z282⟩,⟨(R Z1195 u88 88),(R Z5084 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2043,(R (R Z5815 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2773,Z6720,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),Z4043,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1385,(R (R Z5295 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨(R u113 Z2927 113),Z6846,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4419,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z5438,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6254,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3259 u128 128),Z7042,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,Z7381,(R u1 Z99 1)⟩,⟨Z1004,(R Z4784 u84 84),Z1004,Z1004⟩,⟨Z1860,Z5652,Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6564,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z299,Z3830,(R Z7735 u99 99),Z299⟩,⟨(R (R u24 Z1223 24) u32 32),Z5133,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨Z2107,Z5862,Z2107,Z2107⟩,⟨(R Z2810 u39 39),Z6753,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z503,Z4184,Z503,Z503⟩,⟨Z1412,(R Z5328 u84 84),Z1412,Z1412⟩,⟨Z2273,Z6084,Z2273,Z2273⟩,⟨Z2991,Z6875,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z755 80),Z4583,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),Z5494,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6350,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3395,Z7238,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4684 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5544,Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z6410,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z180,Z3674,(R Z7523 u104 104),Z180⟩,⟨Z1114,Z4864,Z1114,Z1114⟩,⟨Z1943,Z5707,Z1943,Z1943⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6616 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3890,(R Z7789 u99 99),(R u103 Z344 103)⟩,⟨Z1330,(R (R Z5190 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2166,Z5980,Z2166,Z2166⟩,⟨Z2841,Z6795,Z2841,Z2841⟩⟩,⟨⟨Z557,Z4318,Z557,Z557⟩,⟨(R u93 Z1487 93),(R Z5380 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6150,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z6946,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7276,(R u65 Z34 65)⟩,⟨Z936,Z4720,Z936,Z936⟩,⟨(R Z1788 u39 39),Z5579,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6442,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3721,(R Z7544 u104 104),Z256⟩,⟨(R u24 Z1155 24),Z4899,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,Z5788,Z1975,Z1975⟩,⟨Z2750,Z6668,Z2750,Z2750⟩⟩,⟨⟨Z380,Z4015,Z380,Z380⟩,⟨Z1356,Z5233,Z1356,Z1356⟩,⟨Z2197,Z6020,Z2197,Z2197⟩,⟨(R u24 Z2859 24),Z6815,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u12 Z581 12),Z4384,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1508 29),(R Z5411 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z6206,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R (R Z7001 u99 99) u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7330,(R u65 Z66 65)⟩,⟨Z992,Z4763,Z992,Z992⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R u113 Z2556 113),(R Z6538 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z3797,Z7612,Z287⟩,⟨(R Z1199 u88 88),Z5093,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2047,(R (R Z5840 u60 60) u124 124),Z2047,Z2047⟩,⟨Z2777,Z6724,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z462 12),Z4130,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1391,Z5303,Z1391,Z1391⟩,⟨(R Z2240 u99 99),Z6062,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2939 113),(R Z6851 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4460 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),(R Z6262 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3266 64),(R Z7060 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z7491,(R u1 Z103 1)⟩,⟨(R u24 Z1008 24),(R Z4793 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5674,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u113 Z2605 113),(R Z6578 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3855,(R Z7741 u104 104),(R Z322 u39 39)⟩,⟨Z1254,Z5158,Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2816 103),Z6757,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4243 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1421 12),(R Z5338 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6092,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6901,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z776,Z4595,Z776,Z776⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5501,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u64 Z2452 64),Z6362,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3328,(R Z7147 u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R Z7249 u104 104),(R u65 Z21 65)⟩,⟨Z904,Z4694,Z904,Z904⟩,⟨Z1754,(R (R Z5556 u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R Z6418 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3690,Z7528,(R (R Z192 u76 76) u84 84)⟩,⟨Z1131,Z4872,Z1131,Z1131⟩,⟨Z1948,Z5760,Z1948,Z1948⟩,⟨(R (R Z2680 u84 84) u124 124),Z6632,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z353,Z3980,(R Z7804 u104 104),Z353⟩,⟨Z1337,(R Z5203 u84 84),Z1337,Z1337⟩,⟨Z2174,(R Z5994 u99 99),Z2174,Z2174⟩,⟨Z2846,Z6800,Z2846,Z2846⟩⟩,⟨⟨(R Z561 u76 76),Z4335,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1491 93),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6178,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3048 u124 124),(R Z6951 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,Z7307,(R u1 Z38 1)⟩,⟨Z960,(R (R Z4725 u60 60) u124 124),Z960,Z960⟩,⟨Z1819,(R (R Z5585 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R Z6498 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z265,Z3735,Z7553,Z265⟩,⟨Z1174,Z4903,Z1174,Z1174⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z5804 u60 60) u124 124),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2762,Z6682,Z2762,Z2762⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4028,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1360,Z5249,Z1360,Z1360⟩,⟨Z2210,Z6032,Z2210,Z2210⟩,⟨(R (R Z2888 u88 88) u128 128),Z6833,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4407,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2357 109),Z6216,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3208 u128 128),(R Z7010 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,Z7360,(R u65 Z70 65)⟩,⟨(R u24 Z996 24),Z4769,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1835,(R (R Z5640 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2575,Z6548,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3813,(R Z7689 u104 104),Z291⟩,⟨(R u24 Z1207 24),Z5110,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2051 u39 39),(R (R Z5851 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2781,Z6729,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z473 12),Z4152,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1395,(R (R Z5307 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u12 Z2246 12),(R Z6070 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2965,(R Z6857 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z710 80),Z4555,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R (R Z5470 u60 60) u124 124),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2398 45),Z6270,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R (R Z3286 u32 32) u60 60) 64),Z7084,(R u64 (R (R Z3286 u32 32) u60 60) 64),(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7495,(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4799,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5688,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2626 u99 99),(R Z6586 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z328,Z3868,(R Z7746 u104 104),Z328⟩,⟨(R u93 Z1287 93),Z5173,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,(R (R Z5870 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u103 Z2821 103),Z6762,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z512,Z4251,Z512,Z512⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5347 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2300 45),Z6114,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3011,(R Z6909 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R (R Z4611 u60 60) u124 124),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6370 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3352,(R Z7180 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R Z7259 u99 99),(R u65 Z25 65)⟩,⟨Z926,(R (R Z4700 u60 60) u124 124),Z926,Z926⟩,⟨Z1759,Z5568,Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3707,(R Z7533 u99 99),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z4885,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1957,(R (R Z5780 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6644,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3991,Z7835,(R u24 Z359 24)⟩,⟨Z1347,Z5215,Z1347,Z1347⟩,⟨Z2178,Z6002,Z2178,Z2178⟩,⟨(R u64 Z2851 64),Z6804,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4355,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z6190,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6956,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,Z7313,(R u1 Z42 1)⟩,⟨Z981,Z4731,Z981,Z981⟩,⟨Z1823,Z5608,Z1823,Z1823⟩,⟨(R u49 Z2532 49),Z6510,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,Z3759,Z7562,Z275⟩,⟨Z1191,(R Z5075 u84 84),Z1191,Z1191⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z5811 u60 60) u124 124),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2769,Z6704,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4037 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨Z2218,Z6038,Z2218,Z2218⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6841,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4414,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z5426,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z6228,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3218 64),Z7020,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,(R Z7372 u104 104),(R u1 Z89 1)⟩,⟨(R u24 Z1000 24),Z4778,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1840,Z5646,Z1840,Z1840⟩,⟨(R u49 Z2579 49),Z6556,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z295,Z3822,(R Z7707 u104 104),Z295⟩,⟨(R u24 Z1214 24),Z5122,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2055 u39 39),Z5856,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2785,Z6735,Z2785,Z2785⟩⟩,⟨⟨Z491,Z4175,Z491,Z491⟩,⟨Z1406,(R Z5318 u84 84),Z1406,Z1406⟩,⟨(R u12 Z2257 12),Z6076,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2979,(R Z6861 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R Z746 u16 16),Z4575,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z5477,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6278,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3317,Z7088,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3647,Z7499,(R Z139 u99 99)⟩,⟨(R u93 Z1082 93),(R (R Z4810 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5695 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2650 u60 60),(R Z6594 u99 99),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3878,(R (R Z7769 u99 99) u104 104),(R u103 Z333 103)⟩,⟨Z1304,Z5177,Z1304,Z1304⟩,⟨Z2157,Z5956,Z2157,Z2157⟩,⟨Z2828,(R Z6770 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z519 12),(R Z4276 u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1472 29),(R Z5358 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6130,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3020 u60 60),Z6913,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 Z818 80),Z4619,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1712,Z5517,Z1712,Z1712⟩,⟨(R u49 Z2493 49),Z6382,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3372,Z7205,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,Z7213,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4671,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5528,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6394,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3656,Z7516,(R u12 Z161 12)⟩,⟨(R u24 Z1107 24),(R (R Z4846 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1936,(R (R Z5702 u60 60) u124 124),Z1936,Z1936⟩,⟨Z2660,(R Z6608 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z341 103),Z3885,(R Z7776 u99 99),(R u103 Z341 103)⟩,⟨Z1323,Z5185,Z1323,Z1323⟩,⟨Z2162,Z5974,Z2162,Z2162⟩,⟨(R u103 Z2833 103),Z6775,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z554,(R (R (R Z4302 u60 60) u84 84) u124 124),Z554,Z554⟩,⟨(R u93 Z1484 93),(R Z5377 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z6140 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R Z6924 u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R Z7269 u104 104),(R u65 Z30 65)⟩,⟨(R Z932 u84 84),Z4715,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1774,(R (R Z5574 u60 60) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6436,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3716,(R Z7541 u104 104),Z244⟩,⟨(R Z1147 u88 88),(R (R Z4895 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1972 u104 104),Z5785,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2742,Z6662,Z2742,Z2742⟩⟩,⟨⟨(R u24 Z369 24),Z4003,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1353,Z5230,Z1353,Z1353⟩,⟨Z2185,Z6014,Z2185,Z2185⟩,⟨(R u24 Z2856 24),Z6811,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u12 Z575 12),Z4364,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1505 29),(R Z5408 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z6200 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,Z6987,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,Z7321,(R u65 Z63 65)⟩,⟨Z988,Z4755,Z988,Z988⟩,⟨Z1828,Z5633,Z1828,Z1828⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3793,Z7584,Z283⟩,⟨(R Z1196 u88 88),(R (R (R Z5085 u60 60) u84 84) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,Z5816,Z2044,Z2044⟩,⟨Z2774,Z6721,Z2774,Z2774⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1388,Z5299,Z1388,Z1388⟩,⟨(R Z2236 u99 99),Z6052,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2928 113),(R (R Z6848 u99 99) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,Z4435,Z671,Z671⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨Z2381,Z6256,Z2381,Z2381⟩,⟨(R Z3260 u128 128),(R Z7045 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7386,(R u1 Z100 1)⟩,⟨Z1005,(R Z4785 u84 84),Z1005,Z1005⟩,⟨Z1864,Z5666,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R (R Z6570 u99 99) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3843,(R Z7736 u99 99),Z300⟩,⟨(R u24 Z1224 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u109 Z2110 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2811 u39 39),Z6754,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z504,Z4187,Z504,Z504⟩,⟨Z1413,(R Z5330 u84 84),Z1413,Z1413⟩,⟨Z2279,Z6086,Z2279,Z2279⟩,⟨Z2992,Z6876,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z757 80),Z4587,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z6352,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3325,(R (R Z7137 u99 99) u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R Z7239 u99 99),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4687,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,Z5546,Z1751,Z1751⟩,⟨(R u113 Z2509 113),Z6412,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3675,Z7524,(R (R Z188 u76 76) u84 84)⟩,⟨Z1120,(R (R Z4865 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1945,Z5754,Z1945,Z1945⟩,⟨(R Z2677 u84 84),(R Z6618 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u103 Z345 103),Z3892,(R Z7797 u104 104),(R u103 Z345 103)⟩,⟨Z1333,(R (R Z5191 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2171,Z5988,Z2171,Z2171⟩,⟨Z2843,(R Z6797 u99 99),Z2843,Z2843⟩⟩,⟨⟨Z558,Z4331,Z558,Z558⟩,⟨(R u93 Z1488 93),(R Z5381 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,Z6948,Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7280,Z35⟩,⟨Z941,(R (R Z4722 u60 60) u124 124),Z941,Z941⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6444,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3722,Z7546,Z261⟩,⟨(R u24 Z1158 24),Z4900,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1976 u104 104),(R (R Z5799 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z381 80),Z4016,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1357,Z5242,Z1357,Z1357⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6829,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4396,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1509 29),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z6210,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3205 u128 128),(R Z7002 u99 99),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R Z7345 u104 104),(R u65 Z67 65)⟩,⟨Z993,Z4764,Z993,Z993⟩,⟨Z1832,Z5637,Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R Z6540 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z288,Z3799,Z7620,Z288⟩,⟨(R u24 Z1202 24),Z5098,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2048,(R (R Z5844 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2778,Z6725,Z2778,Z2778⟩⟩,⟨⟨Z466,Z4132,Z466,Z466⟩,⟨Z1392,(R (R Z5304 u60 60) u124 124),Z1392,Z1392⟩,⟨(R Z2241 u99 99),Z6064,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2942,(R Z6853 u99 99),Z2942,Z2942⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4503 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),Z5464,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R Z6264 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3267 64),Z7064,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z7492 u99 99),(R u1 Z104 1)⟩,⟨Z1009,(R Z4795 u84 84),Z1009,Z1009⟩,⟨(R (R Z1869 u99 99) u104 104),Z5675,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2612 113),(R Z6580 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3856,(R Z7742 u104 104),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),Z5160,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,Z6758,Z2817,Z2817⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4244 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5342 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6094,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2996 u124 124),Z6903,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z805 80),Z4605,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z6364,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3333,Z7165,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,Z7250,(R u65 Z22 65)⟩,⟨Z906,Z4696,Z906,Z906⟩,⟨Z1755,Z5557,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R Z6420 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3691,Z7529,(R (R Z193 u76 76) u84 84)⟩,⟨Z1138,(R (R Z4873 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1949,(R (R Z5771 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u49 Z2682 49),Z6634,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z3983,(R Z7808 u104 104),Z354⟩,⟨Z1342,(R Z5204 u84 84),Z1342,Z1342⟩,⟨Z2175,(R Z5996 u99 99),Z2175,Z2175⟩,⟨(R u24 Z2847 24),Z6801,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z562 u76 76),Z4336,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5388 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z6180,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3049 u124 124),Z6952,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,Z7310,(R u1 Z39 1)⟩,⟨Z962,(R (R Z4726 u60 60) u124 124),Z962,Z962⟩,⟨Z1820,Z5586,Z1820,Z1820⟩,⟨(R u49 Z2529 49),(R Z6500 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z267,Z3741,Z7554,Z267⟩,⟨Z1186,Z5068,Z1186,Z1186⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z5808 u60 60) u124 124),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2763,Z6684,Z2763,Z2763⟩⟩,⟨⟨Z406,Z4034,Z406,Z406⟩,⟨Z1364,Z5253,Z1364,Z1364⟩,⟨Z2211,Z6034,Z2211,Z2211⟩,⟨(R (R Z2889 u88 88) u104 104),Z6834,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4410 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u96 (R u93 Z1529 93) 96),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2358 109),Z6218,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3209,(R Z7011 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R Z7368 u99 99),(R u65 Z71 65)⟩,⟨Z997,Z4772,Z997,Z997⟩,⟨Z1836,Z5643,Z1836,Z1836⟩,⟨(R u49 Z2576 49),Z6550,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3816,Z7692,Z292⟩,⟨(R u24 Z1208 24),(R (R Z5112 u60 60) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2052 u39 39),Z5853,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2782,Z6731,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z475 12),Z4155,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1396,(R (R Z5310 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u12 Z2249 12),(R Z6072 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2968 u60 60),(R Z6858 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z722,Z4556,Z722,Z722⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5474,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u109 Z2409 109),Z6272,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R Z3288 u32 32) 64),Z7085,(R u64 (R Z3288 u32 32) 64),(R u64 (R Z3288 u32 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,Z7496,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4803,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R (R Z5690 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,(R Z6588 u99 99),Z2628,Z2628⟩⟩,⟨⟨Z329,Z3874,Z7748,Z329⟩,⟨(R u93 Z1292 93),Z5174,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z5871,Z2151,Z2151⟩,⟨Z2822,Z6766,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z513 12),(R Z4254 u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6116,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3012,Z6910,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4612 u60 60) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5506 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6372 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,Z7182,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7262 u99 99),(R u65 Z26 65)⟩,⟨Z927,Z4704,Z927,Z927⟩,⟨Z1760,(R (R Z5569 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u113 Z2517 113),Z6428,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R Z7534 u99 99),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),(R (R Z4886 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z5781,Z1967,Z1967⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z360,Z3992,Z7844,Z360⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨Z2181,Z6006,Z2181,Z2181⟩,⟨Z2852,Z6807,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z568 12),Z4356,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1496 93),(R Z5401 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z6192,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6957,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,Z7314,(R u1 Z43 1)⟩,⟨(R Z983 u84 84),Z4732,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,(R (R Z5614 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2549 113),Z6512,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3760,Z7578,Z276⟩,⟨Z1192,(R Z5079 u84 84),Z1192,Z1192⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5812,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2770,Z6713,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4038 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5274 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2219,Z6040,Z2219,Z2219⟩,⟨(R u49 Z2895 49),Z6842,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4415,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),Z6238,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3237,Z7029,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R Z7375 u104 104),(R u1 Z90 1)⟩,⟨(R u24 Z1001 24),(R (R Z4781 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1844,(R (R Z5647 u60 60) u124 124),Z1844,Z1844⟩,⟨(R u49 Z2587 49),Z6558,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z296,Z3823,Z7725,Z296⟩,⟨(R u24 Z1217 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2056,(R (R Z5857 u60 60) u124 124),Z2056,Z2056⟩,⟨Z2786,(R Z6740 u104 104),Z2786,Z2786⟩⟩,⟨⟨Z492,(R (R Z4179 u60 60) u124 124),Z492,Z492⟩,⟨Z1407,(R Z5321 u84 84),Z1407,Z1407⟩,⟨(R u12 Z2260 12),Z6078,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2982,Z6863,Z2982,Z2982⟩⟩,⟨⟨(R Z747 u16 16),Z4576,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z6282,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,Z7089,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7512,Z141⟩,⟨(R u93 Z1083 93),Z4822,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5698,Z1924,Z1924⟩,⟨Z2651,(R Z6596 u99 99),Z2651,Z2651⟩⟩,⟨⟨Z334,Z3879,(R (R Z7770 u99 99) u104 104),Z334⟩,⟨Z1307,Z5179,Z1307,Z1307⟩,⟨Z2158,Z5958,Z2158,Z2158⟩,⟨(R u103 Z2829 103),(R Z6771 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4277 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6132,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3023 u60 60),Z6914,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R (R Z4663 u60 60) u124 124),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1723,(R (R Z5518 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2494 49),Z6384,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3373,(R Z7206 u99 99),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37550 ok37550)
