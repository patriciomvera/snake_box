import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s22269 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 86871887822876) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 8855301942174068244526) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309215443) (lf 7674521155976508391444) (lf 16309215443) (lf 16309215443)) (lf 16577798329)) (node (node (lf 900803497552822404) (lf 6715389548831227346974) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702322573461) (lf 8855337975369133785142) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564368537) (lf 129755526299716) (lf 14564368537) (lf 14564368537)) (lf 3178821)) (node (node (lf 86321931657349) (lf 9371900839435329765406) (lf 86321931657349) (lf 86321931657349)) (node (lf 12684992669) (lf 139651667968076) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 129753513033766) (lf 6778560549) (lf 6778560549)) (lf 112163272884264)) (node (node (lf 828746454143238280) (lf 7527055302971760164908) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57730333745221) (lf 7674728314962298044424) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452463) (lf 134154915053656) (lf 140203773452463) (lf 140203773452463)) (lf 6715389545532692463640))) (node (node (node (lf 1597587) (lf 7527046286976412385308) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 8855392014166615818286) (lf 12684992677) (lf 12684992677)) (node (lf 9003002018649834406036) (lf 108861583835156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089087)) (node (node (lf 10537246853) (lf 7822203200455068467230) (lf 10537246853) (lf 10537246853)) (node (lf 65424767508519) (lf 9372026953419035902006) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101304989) (lf 129757942218856) (lf 15101304989) (lf 15101304989)) (lf 3408225)) (node (node (lf 1237015) (lf 900815587817930792) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 8855401042256591503444) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 9002983986652628320312) (lf 6912794663) (lf 6912794663)) (lf 918839882200645667)) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769540) (lf 8707836055084459556872) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175194349) (lf 9371729699350954491928))) (node (node (node (lf 11074117765) (lf 9371765730346996776988) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 8265006135112823734324) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 107762206408726) (lf 122609976533143) (lf 122609976533143)) (lf 3326217)) (node (node (lf 11745353871) (lf 7527091324072197799966) (lf 11745353871) (lf 11745353871)) (node (lf 35737953558581) (lf 139650862661696) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556769360) (lf 101166076067876) (lf 193520556769360) (lf 193520556769360)) (lf 3228021)) (node (node (lf 100615985488007) (lf 900825483422728232) (lf 100615985488007) (lf 100615985488007)) (node (lf 125908377247941) (lf 91268592222216) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 8560262135479863541828) (lf 15638257865) (lf 15638257865)) (lf 17047249022)) (node (node (lf 88255274414891845003001860) (lf 8855355984270085161004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082829) (lf 1146892) (lf 114912724082829) (lf 114912724082829)) (lf 7852679253) (lf 8855301930079440338968))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (node (lf 16308953267) (lf 8855392017465150701620) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332377) (lf 107763280150566) (lf 53332287332377) (lf 53332287332377)) (lf 3309861)) (node (node (lf 14161191059) (lf 7896107270340352737310) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 117661166649416) (lf 12953526455) (lf 12953526455)) (node (lf 1990887) (lf 134151425392676) (lf 1990887) (lf 1990887)) (lf 3383707)) (node (node (lf 48929945329673) (lf 1008918473160097832) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466154191170060422) (lf 90169080578056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016382146554406048989228) (lf 127556637229126) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 7526983234382605828120)) (node (node (lf 127005875364007) (lf 8264952088618760306734) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756680) (lf 8781713105571002810380) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16577880247) (lf 139648178307096)))) (node (node (node (node (lf 1106053) (lf 9371657643955939688476) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 8265042160611307880494) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610181) (lf 118757188632596) (lf 64327403610181) (lf 64327403610181)) (lf 15638143161)) (node (node (lf 11476787339) (lf 94568603549726) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 7896125297933001785398) (lf 103915996881045) (lf 103915996881045)) (node (lf 8265118743802991411352) (lf 118760544075846) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3162439)) (node (node (lf 117108257235077) (lf 8855446048566051340318) (lf 117108257235077) (lf 117108257235077)) (node (lf 532511) (lf 8855446073854818779212) (lf 532511) (lf 532511)) (node (lf 15638241445) (lf 7969876246530466807864) (lf 15638241445) (lf 15638241445)) (lf 139651063988264)) (node (node (lf 972878684850667656) (lf 9371729710346070769708) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 48933703852041) (lf 8781532959386884407304) (lf 48933703852041) (lf 48933703852041)) (node (lf 1144046262788374702) (lf 130857722298476) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 7895981166252251250712))) (node (node (node (lf 2483101701) (lf 7527055294175667142684) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 9372026949020989390894) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761367) (lf 9003074038853966594068) (lf 1761367) (lf 1761367)) (lf 17114710238)) (node (node (lf 13758603405) (lf 9371729702649489375262) (lf 13758603405) (lf 13758603405)) (node (lf 135802102669491) (lf 8265042170506912530496) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008927826794610844) (lf 1933420) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3539297)) (node (node (lf 84023517546404981246148614) (lf 900818886352863272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1630403) (lf 9372026969911710318676) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 129754720993336) (lf 15638257831) (lf 15638257831)) (lf 13691805772)) (node (node (lf 14899470486) (lf 8855301941074556616748) (lf 14899470486) (lf 14899470486)) (node (lf 8560262142083443769480) (lf 8781713103371979554824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057856721) (lf 8855247886883911794712))) (node (node (node (lf 13221798021) (lf 8265006121918684200988) (lf 13221798021) (lf 13221798021)) (node (lf 1581231) (lf 7822320306140008218676) (lf 1581231) (lf 1581231)) (node (lf 9076798002144061571222) (lf 114359276273686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408153)) (node (node (lf 1171597) (lf 9371765731446508404766) (lf 1171597) (lf 1171597)) (node (lf 35737953558553) (lf 9371900858127027437632) (lf 35737953558553) (lf 35737953558553)) (node (lf 1013431976714764496) (lf 107763145932836) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3252619)) (node (node (lf 7895918115861830975622) (lf 963875879145439272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412634141899923931268) (lf 114358336749576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 127556503011396) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 1080987066810892384)) (node (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132676) (lf 8707691942095406694412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443662549) (lf 7896107267041817853976))) (node (node (node (lf 11208417415) (lf 774706000279437342) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 9372026952319524274228) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441764553) (lf 130853024677926) (lf 119311441764553) (lf 119311441764553)) (lf 3457325)) (node (node (lf 1220629) (lf 7822338308443889827870) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 7896161336625625464904) (lf 12416622745) (lf 12416622745)) (node (lf 1925315) (lf 101166210285606) (lf 1925315) (lf 1925315)) (lf 1080971123154092056)) (node (node (lf 10330573011789929414664) (lf 14362001448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 48933166964805) (lf 8560036922513145774088) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080994218402152652) (lf 8560262142076933308496) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 8855148807692109463576)) (node (node (lf 1035923583015338118) (lf 7527091332868290822190) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206733) (lf 127552879132686) (lf 15101206733) (lf 15101206733)) (lf 16577781975) (lf 9371909843336049639448)))) (node (node (node (node (lf 1597573) (lf 900805692213231644) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 8855355985369596788782) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544182333624451366932) (lf 8707601874500905631764) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1108019664322756792)) (node (node (lf 42334217805837) (lf 8855211861385427648542) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 117659958689846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 1622086) (lf 1810643) (lf 1810643)) (lf 3244369)) (node (node (lf 117110136348821) (lf 864785690750451752) (lf 117110136348821) (lf 117110136348821)) (node (lf 1040439) (lf 131955623329876) (lf 1040439) (lf 1040439)) (node (lf 16443547845) (lf 8560181064089500958776) (lf 16443547845) (lf 16443547845)) (lf 13087637548)) (node (node (lf 19059154956) (lf 8855247897879028072492) (lf 19059154956) (lf 19059154956)) (node (lf 119311039013063) (lf 8560181037701221892104) (lf 119311039013063) (lf 119311039013063)) (lf 62129856946281) (lf 7084333434206809341976))) (node (node (node (lf 4630618117) (lf 8855220867485170778140) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 100067638165556) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104419557713788950) (lf 129752439291926) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3350935)) (node (node (lf 112711552966797) (lf 7527082316872943042590) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968418967) (lf 7896125303430559924288) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587351) (lf 6789149506826970382372) (lf 17114587351) (lf 17114587351)) (lf 3309929)) (node (node (lf 87421443301511) (lf 1008905279020367912) (lf 87421443301511) (lf 87421443301511)) (node (lf 46734412161093) (lf 81372987424776) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 7969885260326791331908) (lf 16577781959) (lf 16577781959)) (lf 1080976071694614604)) (node (node (lf 319523) (lf 7822320301741961707564) (lf 319523) (lf 319523)) (node (lf 1053954476615417994) (lf 78074720927756) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1990771) (lf 100065759117336))) (node (node (node (lf 4764803079) (lf 7822320292945868685340) (lf 4764803079) (lf 4764803079)) (node (lf 16174817453) (lf 7896125296833490157620) (lf 16174817453) (lf 16174817453)) (node (lf 1777753) (lf 101166076067876) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 1712271) (lf 7822284265248361283614) (lf 1712271) (lf 1712271)) (node (lf 31339638497305) (lf 8855446067257749012544) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709823844560) (lf 8560262117887677497380) (lf 123709823844560) (lf 123709823844560)) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 918844280247222312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12027736542807803314182) (lf 130851011411976) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040943787) (lf 7969930297422576746566) (lf 16040943787) (lf 16040943787)) (lf 7526974227183351070744)) (node (node (lf 1026919682161262724) (lf 9371900847131911159852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707854107422429315212) (lf 8707745985290935238668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443416757) (lf 7822338305145354944536))) (node (node (node (lf 40134926082057) (lf 900806791724859422) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387172460663054372) (lf 7822284278442500816950) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 15101272279) (lf 118759604551736) (lf 15101272279) (lf 15101272279)) (lf 3178809)) (node (node (lf 46732801155093) (lf 116558836432926) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548459) (lf 8855401035659521736776) (lf 1548459) (lf 1548459)) (node (lf 1876069) (lf 108862791794726) (lf 1876069) (lf 1876069)) (lf 13087506460)) (node (node (lf 84122774184073) (lf 1080980466318344232) (lf 84122774184073) (lf 84122774184073)) (node (lf 57729796874311) (lf 7231952413996934955016) (lf 57729796874311) (lf 57729796874311)) (node (lf 1067481769849749676) (lf 8781713142954398154832) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 819738698689347608)) (node (node (lf 22542605918217) (lf 8264961095818015064110) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948553) (lf 8707601871202370748430) (lf 16174948553) (lf 16174948553)) (lf 140204310421687) (lf 711654505716105244)))) (node (node (node (node (lf 1597575) (lf 1144000075715117084) (lf 1597575) (lf 1597575)) (node (lf 1351139264859242508) (lf 123156980039726) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 119311307415701) (lf 7674728321559367811092) (lf 119311307415701) (lf 119311307415701)) (lf 25502318700)) (node (node (lf 13758472331) (lf 7084333437505344225310) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 8855392018564662329398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 1704016) (lf 1728715) (lf 1728715)) (lf 3359063)) (node (node (lf 7822230220957885309074) (lf 963864884028997672) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1581121) (lf 131956428636256) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 8707800052675719594040) (lf 7986864231) (lf 7986864231)) (lf 1080971124496269356)) (node (node (lf 120956816359564) (lf 100067101294636) (lf 120956816359564) (lf 120956816359564)) (node (lf 119310502109321) (lf 7969930263337716285448) (lf 119310502109321) (lf 119310502109321)) (lf 13577312605488510992464) (lf 7822203197156533583896))) (node (node (node (lf 10000343173) (lf 7379517370382741323804) (lf 10000343173) (lf 10000343173)) (node (lf 16040452263) (lf 7527136372163099492404) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 101165136543766) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 10671480971) (lf 8855247890182446678046) (lf 10671480971) (lf 10671480971)) (node (lf 1107986675685277846) (lf 116561118134336) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 193520556769360) (lf 91270471270436) (lf 193520556769360) (lf 193520556769360)) (lf 3408241)) (node (node (lf 118207768879239) (lf 918834384642424872) (lf 118207768879239) (lf 118207768879239)) (node (lf 117111747322053) (lf 8559955857719852957704) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 108864805060676) (lf 62129453998121) (lf 62129453998121)) (lf 15033983072)) (node (node (lf 1466531) (lf 9371846803936382615596) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 114358605185036) (lf 44535388872717) (lf 44535388872717)) (lf 16577880275) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 116558702215196) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 129753378816036) (lf 53332287348809) (lf 53332287348809)) (lf 3359007)) (node (node (lf 1712265) (lf 9371810767442782191646) (lf 1712265) (lf 1712265)) (node (lf 106115288719541) (lf 8265060189303468556360) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990885) (lf 127554355527716) (lf 1990885) (lf 1990885)) (lf 3441021)) (node (node (lf 31337759301641) (lf 1144024264971190312) (lf 31337759301641) (lf 31337759301641)) (node (lf 127008023044231) (lf 7969732104954111623176) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584194637) (lf 8560262136579375169606) (lf 7584194637) (lf 7584194637)) (lf 6641539518842936737816)) (node (node (lf 88859811084653856798556166) (lf 7084360467899201519662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 7969930265536739541004) (lf 62127843418185) (lf 62127843418185)) (lf 65427854778423) (lf 116558433779736))) (node (node (node (lf 10268778629) (lf 1008893184392364062) (lf 10268778629) (lf 10268778629)) (node (lf 101716973740197) (lf 7527172402059630149686) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493385) (lf 108864805060676) (lf 123709622493385) (lf 123709622493385)) (lf 3408193)) (node (node (lf 117108257235091) (lf 139648580960286) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 116561923440716) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 118758396592166) (lf 7852630117) (lf 7852630117)) (lf 94568939094056)) (node (node (lf 119307280507017) (lf 1144037459110920232) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729259986953) (lf 8707691939896383438856) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203907735787) (lf 8707908156658962727000) (lf 140203907735787) (lf 140203907735787)) (lf 1008889885857480728)) (node (node (lf 57727112241161) (lf 105564793733166) (lf 57727112241161) (lf 57727112241161)) (node (lf 7718232147) (lf 8707836058382994440206) (lf 7718232147) (lf 7718232147)) (lf 9372058511608756486326) (lf 6715326497336932417564))))) (node (node (node (node (node (lf 90119) (lf 7822131141761518780444) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 9371810776238875213870) (lf 11745468587) (lf 11745468587)) (node (lf 14430134419) (lf 90169885884436) (lf 14430134419) (lf 14430134419)) (lf 16577667257)) (node (node (lf 1006739467) (lf 7084324430306089467934) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 9371846809433940754486) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272265) (lf 130855037943876) (lf 15101272265) (lf 15101272265)) (lf 3227973)) (node (node (lf 99516339658901) (lf 8265105202209998159902) (lf 99516339658901) (lf 99516339658901)) (node (lf 864795044384964764) (lf 8855392030659290234956) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906709733) (lf 130853024677926) (lf 15906709733) (lf 15906709733)) (lf 1335336)) (node (node (lf 972861642219094152) (lf 95669054717996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933166948361) (lf 7969876220142187741192) (lf 48933166948361) (lf 48933166948361)) (node (lf 1144046262788374758) (lf 8781713156148537688168) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 7527046284777389129752))) (node (node (node (lf 7158066364012550996100) (lf 94568469331996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 9371900848231422787630) (lf 11611185293) (lf 11611185293)) (node (lf 9002984002601856041108) (lf 8560226080294565445652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204243271902)) (node (node (lf 11610988677) (lf 7895990176750040891422) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 109964048269376) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804045) (lf 130857453863016) (lf 14832804045) (lf 14832804045)) (lf 3440993)) (node (node (lf 30238650343447) (lf 11677319208) (lf 30238650343447) (lf 30238650343447)) (node (lf 565315) (lf 9371909876321398472788) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 118759604551736) (lf 16040927463) (lf 16040927463)) (lf 12886237248)) (node (node (lf 157232243326990) (lf 7822284272944942678060) (lf 157232243326990) (lf 157232243326990)) (node (lf 7969930299079227113608) (lf 118756383326216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192074449) (lf 7379508360984463310872))) (node (node (node (lf 13221601413) (lf 7527136358968959959068) (lf 13221601413) (lf 13221601413)) (node (lf 1071952929991475342) (lf 8855301945472603127860) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116066455) (lf 7674737329858134196246) (lf 135804116066455) (lf 135804116066455)) (lf 3244301)) (node (node (lf 96217938911371) (lf 7822239229252087496734) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772813353) (lf 7896161332227578953792) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025179345) (lf 7305793448880598712356) (lf 123710025179345) (lf 123710025179345)) (lf 3277173)) (node (node (lf 118208171532423) (lf 918839882200645672) (lf 118208171532423) (lf 118208171532423)) (node (lf 117111747289221) (lf 101164197019656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 8707836088069808390212) (lf 16175145189) (lf 16175145189)) (lf 1008922877850550356)) (node (node (lf 88255274414894044026257412) (lf 9371864818334892130348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130305886871749) (lf 8707601870102859120652) (lf 130305886871749) (lf 130305886871749)) (lf 7852679221) (lf 9371810764144247308312))) (node (node (node (lf 10134610055) (lf 8855392004271011168284) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 8855401024664405458996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972287513) (lf 114360350015526) (lf 48933972287513) (lf 48933972287513)) (lf 3326245)) (node (node (lf 12013723795) (lf 8855337962174994251806) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 123158724870216) (lf 12416639129) (lf 12416639129)) (node (lf 1892547) (lf 7674674288259443916838) (lf 1892547) (lf 1892547)) (lf 918841536568459288)) (node (node (lf 48932092846101) (lf 1080976068271767592) (lf 48932092846101) (lf 48932092846101)) (node (lf 1035945575395639430) (lf 6789149491433807593480) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873101) (lf 129755660517446) (lf 132507057873101) (lf 132507057873101)) (lf 86871619387416)) (node (node (lf 127005875298439) (lf 9371756733043346669614) (lf 127005875298439) (lf 127005875298439)) (node (lf 12396716473473078755400) (lf 129751768203276) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 17114783975) (lf 8855392002071987912728)))) (node (node (node (node (lf 1138821) (lf 783712100156768284) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 9371846805035894243374) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 127553281785876) (lf 48933972254741) (lf 48933972254741)) (lf 135256306680024)) (node (node (lf 13624270987) (lf 7822194193255813709854) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460773) (lf 8855355989767643299894) (lf 134702859460773) (lf 134702859460773)) (node (lf 680011) (lf 127556637229126) (lf 680011) (lf 680011)) (lf 3227975)) (node (node (lf 117110136316053) (lf 9371954882630858309662) (lf 117110136316053) (lf 117110136316053)) (node (lf 1040449) (lf 9372026965513663807564) (lf 1040449) (lf 1040449)) (node (lf 16443613413) (lf 8560172056890246201400) (lf 16443613413) (lf 16443613413)) (lf 918828892922937388)) (node (node (lf 972878684850651272) (lf 7084360466799689891884) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 57729796874249) (lf 107761266884616) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144046262788341934) (lf 134156257230956) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 8855211858086892765208))) (node (node (node (lf 4630585349) (lf 95667980976156) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7084369478396991160372) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106488855) (lf 129752305074196) (lf 48934106488855) (lf 48934106488855)) (lf 140204243271902)) (node (node (lf 13758734477) (lf 6715425577628246376478) (lf 13758734477) (lf 13758734477)) (node (lf 101717107859607) (lf 8855337980866691924032) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321431) (lf 1949806) (lf 15101321431) (lf 15101321431)) (lf 3162467)) (node (node (lf 87421443301523) (lf 918833285130780712) (lf 87421443301523) (lf 87421443301523)) (node (lf 1663171) (lf 76974940848136) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 130854232637496) (lf 16577847527) (lf 16577847527)) (lf 954875284275494988)) (node (node (lf 14899470478) (lf 9371810775139363586092) (lf 14899470478) (lf 14899470478)) (node (lf 8560262142083443753096) (lf 129751499767816) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175177961) (lf 7084369463003828371480))) (node (node (node (lf 7231862348606289805445) (lf 8855301932278463594524) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174817455) (lf 8855337974269622157364) (lf 16174817455) (lf 16174817455)) (node (lf 9076770979996205891734) (lf 118757322850326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424537)) (node (node (lf 14026924173) (lf 7379562407478526738462) (lf 14026924173) (lf 14026924173)) (node (lf 31339772715033) (lf 8265105220901695832128) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709958095064) (lf 7969885242734605287460) (lf 123709958095064) (lf 123709958095064)) (lf 3342711)) (node (node (lf 7896026205551489900690) (lf 1008911876090232872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8412670170696942895236) (lf 118756383326216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 129755526299716) (lf 7449976939) (lf 7449976939)) (lf 1080987068958376032)) (node (node (lf 810742502000967812) (lf 131952938975276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8117504253868195217548) (lf 9002839847275296391180) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662517) (lf 8855337958876459368472))) (node (node (node (lf 13355901063) (lf 783713199668396062) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 7379562420672666271798) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384981) (lf 1359910) (lf 14564384981) (lf 14564384981)) (lf 3424565)) (node (node (lf 15944596496389) (lf 7896125284738862252062) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526425) (lf 8265096218100487585864) (lf 12953526425) (lf 12953526425)) (node (lf 1925283) (lf 7969876236634862157862) (lf 1925283) (lf 1925283)) (lf 107212853018652)) (node (node (lf 10330573028832560988180) (lf 15033172008) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 57729259987013) (lf 8707610875103090622472) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080994218402152620) (lf 8707836094666878156880) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 9371657641756916432920)) (node (node (lf 1035927981061849222) (lf 100067235512366) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174948557) (lf 129751902421006) (lf 16174948557) (lf 16174948557)) (lf 16577781943) (lf 8855446045267516456984)))) (node (node (node (node (lf 1138823) (lf 10469310492) (lf 1138823) (lf 1138823)) (node (lf 164929764360204) (lf 9371864819434403758126) (lf 164929764360204) (lf 164929764360204)) (node (lf 12544308436063486623764) (lf 91269397528596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 135255501242552)) (node (node (lf 9887797121270128132100) (lf 9371720695450234617886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 123157516910646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 127557308317776) (lf 1810635) (lf 1810635)) (lf 3391829)) (node (node (lf 117110136283269) (lf 900814488306286632) (lf 117110136283269) (lf 117110136283269)) (node (lf 385055) (lf 139652204838996) (lf 385055) (lf 385055)) (node (lf 16443547813) (lf 8707755016679445807160) (lf 16443547813) (lf 16443547813)) (lf 1008900885470511148)) (node (node (lf 156132597465100) (lf 7084369473998944649260) (lf 156132597465100) (lf 156132597465100)) (node (lf 128107132035271) (lf 8707754990291166740488) (lf 128107132035271) (lf 128107132035271)) (lf 62129856946257) (lf 7379481339386699038744))) (node (node (node (lf 4630683653) (lf 9371729701549977747484) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 8264961099116549947444) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 130851950936086) (lf 119311441748167) (lf 119311441748167)) (lf 3416479)) (node (node (lf 7527046286980775231620) (lf 98966650126366) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 8265060184905422045248) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967038111) (lf 7969741127546529169444) (lf 14967038111) (lf 14967038111)) (lf 3342697)) (node (node (lf 100615985504407) (lf 1080962874132037672) (lf 100615985504407) (lf 100615985504407)) (node (lf 97926681079912863791333380) (lf 7231790284410349322248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8560181070686570725444) (lf 16577781927) (lf 16577781927)) (lf 1080976073842098252)) (node (node (lf 1351843) (lf 7896107278036934131756) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 5534689831825006821388) (lf 1679437) (lf 1679437)) (lf 7986913395) (lf 8264961083723387158552))) (node (node (node (lf 1543626759) (lf 8855337961075482624028) (lf 1543626759) (lf 1543626759)) (node (lf 1974445) (lf 8265060178308352278580) (lf 1974445) (lf 1974445)) (node (lf 53332287348821) (lf 107763145932836) (lf 53332287348821) (lf 53332287348821)) (lf 3473693)) (node (node (lf 1155209) (lf 7896071241543333707806) (lf 1155209) (lf 1155209)) (node (lf 35737953443865) (lf 9371954901322555981888) (lf 35737953443865) (lf 35737953443865)) (node (lf 106994141370981130044981282) (lf 8707836070477622345764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375485)) (node (node (lf 1253401) (lf 13422362664) (lf 1253401) (lf 1253401)) (node (lf 12027736550504384708614) (lf 1114120) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1071986469458493610) (lf 8560226107782356140102) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85772107743256)) (node (node (lf 8412526040113556504708) (lf 8855446056262632734764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898083468) (lf 107761535320076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1103514964915290292) (lf 7896125281440327368728))) (node (node (node (lf 9740205152082650513412) (lf 918821190502776862) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1387172460663054356) (lf 8265006136212335362102) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 123709622509721) (lf 127555697705016) (lf 123709622509721) (lf 123709622509721)) (lf 3211577)) (node (node (lf 46732801187861) (lf 117658348077086) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 9371909869724328706120) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 114360350015526) (lf 7852597349) (lf 7852597349)) (lf 1080971123422527516)) (node (node (lf 101715094462613) (lf 1080981565829988392) (lf 101715094462613) (lf 101715094462613)) (node (lf 44535120453641) (lf 7305739390291907379208) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994217999302828) (lf 129756331606096) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 900803493189976088)) (node (node (lf 57727112241189) (lf 8855256906177794457646) (lf 57727112241189) (lf 57727112241189)) (node (lf 16175079633) (lf 90169483231246) (lf 16175079633) (lf 16175079633)) (lf 140204310323415) (lf 6346391615862070296604)))) (node (node (node (node (lf 1204363) (lf 6420241642551826022428) (lf 1204363) (lf 1204363)) (node (lf 11611234469) (lf 131953073193006) (lf 11611234469) (lf 11611234469)) (node (lf 134704470204565) (lf 8560172037099036901396) (lf 134704470204565) (lf 134704470204565)) (lf 3113076)) (node (node (lf 95118293049483) (lf 7379481342685233922078) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 9371900852629469298742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122060556353738) (lf 127557845188696) (lf 122060556353738) (lf 122060556353738)) (lf 3359067)) (node (node (lf 7822230218758660702340) (lf 1008900880973791272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 21475369016) (lf 139653010145376) (lf 21475369016) (lf 21475369016)) (node (lf 7449927751) (lf 9002947957855609290808) (lf 7449927751) (lf 7449927751)) (lf 11678277678)) (node (node (lf 120958896808084) (lf 9371765739143089799212) (lf 120958896808084) (lf 120958896808084)) (node (lf 128106595131529) (lf 8560226073697495678984) (lf 128106595131529) (lf 128106595131529)) (lf 1657386792662171728) (lf 7895990173451506008088))) (node (node (node (lf 11074084997) (lf 7527091322972686172188) (lf 11074084997) (lf 11074084997)) (node (lf 16040452239) (lf 105565196386356) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 7305793441184017317910) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 11745222795) (lf 9371756724247253647390) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685179542) (lf 117660629778496) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 193520556769360) (lf 7305739405685070168100) (lf 193520556769360) (lf 193520556769360)) (lf 3457393)) (node (node (lf 118209782161559) (lf 12214255656) (lf 118209782161559) (lf 118209782161559)) (node (lf 125907840344261) (lf 81372987424776) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 7969930296323065118788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 16107462768)) (node (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 127552744914956) (lf 59928820162573) (lf 59928820162573)) (lf 16577880243) (lf 7822284261949826400280))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 130852890460196) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 114358739894408) (lf 7527172388865490616350) (lf 114358739894408) (lf 114358739894408)) (node (lf 101717107974297) (lf 8855355999663247949896) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876163) (lf 8781713118765142343716) (lf 1876163) (lf 1876163)) (lf 3473789)) (node (node (lf 48929945346057) (lf 13690830888) (lf 48929945346057) (lf 48929945346057)) (node (lf 1035945575462789314) (lf 8560027915313891016712) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584194605) (lf 8707836089169320017990) (lf 7584194605) (lf 7584194605)) (lf 6715326495137909162008)) (node (node (lf 88859811120682653817520134) (lf 7527082325669036064814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192781) (lf 8707800028486463782924) (lf 62128917192781) (lf 62128917192781)) (lf 13798700558169410289718) (lf 117657945423896))) (node (node (node (lf 13490004101) (lf 1080950779504033822) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740181) (lf 109963377180726) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272277) (lf 114362363281476) (lf 15101272277) (lf 15101272277)) (lf 3473729)) (node (node (lf 99516339626131) (lf 7896161313535881281566) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559197) (lf 117661435084876) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 8707908129171172032550) (lf 7315693637) (lf 7315693637)) (lf 107213926793256)) (node (node (lf 119309428007063) (lf 1144046255204073512) (lf 119309428007063) (lf 119309428007063)) (node (lf 48933703852101) (lf 9002839845076273135624) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735783) (lf 8781713147352444665944) (lf 140203907735783) (lf 140203907735783)) (lf 1080947480969150488)) (node (node (lf 31338833158153) (lf 7822284274044454305838) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150867) (lf 129751902421006) (lf 14430150867) (lf 14430150867)) (lf 16577896681) (lf 7084261378811794538524))))) (node (node (node (node (node (lf 548875) (lf 7895918118056491204636) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 109962840309806) (lf 11611234443) (lf 11611234443)) (node (lf 8929188018558074372242) (lf 101165002326036) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443580633)) (node (node (lf 9597722763) (lf 7379472335485979164702) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 112162400469046) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272217) (lf 1605700) (lf 15101272217) (lf 15101272217)) (lf 3293509)) (node (node (lf 117108525703317) (lf 8855401012569777553438) (lf 117108525703317) (lf 117108525703317)) (node (lf 532535) (lf 9371900864724097204300) (lf 532535) (lf 532535)) (node (lf 16443580645) (lf 134151559610406) (lf 16443580645) (lf 16443580645)) (lf 1597480)) (node (node (lf 972878684850667668) (lf 7895990184446622285868) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57729259970569) (lf 8560172030501967134728) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372026984762366017710) (lf 129757942218856) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 94568200896536))) (node (node (node (lf 872488965) (lf 6715398554930970476572) (lf 872488965) (lf 872488965)) (node (lf 15906218149) (lf 8855401021365870575662) (lf 15906218149) (lf 15906218149)) (node (lf 9003002017000365523092) (lf 114359142055956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114775790)) (node (node (lf 13758472325) (lf 8264925058224903012382) (lf 13758472325) (lf 13758472325)) (node (lf 11437512781245968597014) (lf 7822320312737077985344) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14832803997) (lf 1900648) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 47830836387863) (lf 1008901980485435432) (lf 47830836387863) (lf 47830836387863)) (node (lf 581699) (lf 8855446078252865290324) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 8707908139066776682552) (lf 16577798375) (lf 16577798375)) (lf 13087801408)) (node (node (lf 10671538318) (lf 7896071249239915102252) (lf 10671538318) (lf 10671538318)) (node (lf 8560226109437932765320) (lf 8707908112678497615880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175194345) (lf 7527082313574408159256))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 12953444525) (lf 9371810779537410097204) (lf 12953444525) (lf 12953444525)) (node (lf 9076798002144061571270) (lf 8560181045397803286550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244303)) (node (node (lf 96217938911367) (lf 8264961087021922041886) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772813337) (lf 8265096213702441074752) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890961617) (lf 7969876235535350530084) (lf 123709890961617) (lf 123709890961617)) (lf 3309941)) (node (node (lf 118209782210711) (lf 12885426216) (lf 118209782210711) (lf 118209782210711)) (node (lf 8412670172896167502018) (lf 107761266884616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241481) (lf 118760409858116) (lf 15638241481) (lf 15638241481)) (lf 1080980471888609364)) (node (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724033677) (lf 90169349013516) (lf 114912724033677) (lf 114912724033677)) (lf 7852433461) (lf 109961363914776))) (node (node (node (lf 11208351879) (lf 8855446047466539712540) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 8855446060660679245876) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 127554489745446) (lf 53332287234073) (lf 53332287234073)) (lf 3162407)) (node (node (lf 14161207443) (lf 9371846796239801221150) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 131954818023496) (lf 106115288703129) (lf 106115288703129)) (node (lf 1892515) (lf 8560118003799113007142) (lf 1892515) (lf 1892515)) (lf 13087473688)) (node (node (lf 48932092846089) (lf 1144026463994478632) (lf 48932092846089) (lf 48932092846089)) (node (lf 1646665) (lf 7674593206973476683784) (lf 1646665) (lf 1646665)) (node (lf 132507057823949) (lf 130855172161606) (lf 132507057823949) (lf 132507057823949)) (lf 7895918115857467949080)) (node (node (lf 819750800901554310) (lf 7084369475098456277038) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432137) (lf 130851279847436) (lf 14027432137) (lf 14027432137)) (lf 17114783959) (lf 9371900836136794882072)))) (node (node (node (node (lf 1204357) (lf 810733698323644444) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 129752305074196) (lf 64327135043605) (lf 64327135043605)) (lf 135256306679992)) (node (node (lf 909820592747806859) (lf 7895981169550786134046) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702859460757) (lf 9371864823832450269238) (lf 134702859460757) (lf 134702859460757)) (node (lf 23220338762) (lf 129755660517446) (lf 23220338762) (lf 23220338762)) (lf 3457357)) (node (node (lf 99516339626117) (lf 9372026940224896368670) (lf 99516339626117) (lf 99516339626117)) (node (lf 450607) (lf 117661971955796) (lf 450607) (lf 450607)) (node (lf 15906676933) (lf 9002893914660080746552) (lf 15906676933) (lf 15906676933)) (lf 918841537910636588)) (node (node (lf 1286173) (lf 7527082324569524437036) (lf 1286173) (lf 1286173)) (node (lf 57730333745161) (lf 7674737322161552801800) (lf 57730333745161) (lf 57730333745161)) (lf 1144045712696983726) (lf 9371720692151699734552))) (node (node (node (lf 1409392645) (lf 7895990175650529263644) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 7379517383576880857140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426780905495) (lf 101165136543766) (lf 65426780905495) (lf 65426780905495)) (lf 3187075)) (node (node (lf 95118293049477) (lf 7084360459103108497438) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 9371846814931498893376) (lf 135802102669479) (lf 135802102669479)) (node (lf 17114603743) (lf 1998964) (lf 17114603743) (lf 17114603743)) (lf 3195235)) (node (node (lf 100615582834835) (lf 12080021544) (lf 100615582834835) (lf 100615582834835)) (node (lf 1728707) (lf 8707493781512778776584) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 134152767569976) (lf 16040911047) (lf 16040911047)) (lf 1008918477656555596)) (node (node (lf 122056462221454) (lf 7527172396562072010796) (lf 122056462221454) (lf 122056462221454)) (node (lf 15772262603) (lf 130851011411976) (lf 15772262603) (lf 15772262603)) (lf 16175145169) (lf 7379517368183718068248))) (node (node (node (lf 1006706695) (lf 9371810766343270563868) (lf 1006706695) (lf 1006706695)) (node (lf 1974447) (lf 9371846808334429126708) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061472918) (lf 129752439291926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375389)) (node (node (lf 1171593) (lf 7527136360068471586846) (lf 1171593) (lf 1171593)) (node (lf 35737953542185) (lf 8855401031261475225664) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709958095056) (lf 9002902910864219226148) (lf 123709958095056) (lf 123709958095056)) (lf 3449251)) (node (node (lf 7896026202252887867526) (lf 1080969471201902632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8412670172895966150788) (lf 127552476479496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 130855037943876) (lf 16040960235) (lf 16040960235)) (lf 6420169582758764707864)) (node (node (lf 1026919682631049378) (lf 139649520484396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8707800064226900869260) (lf 101164465455116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547861) (lf 9371846792941266337816))) (node (node (node (lf 13356032135) (lf 819741997224230942) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 7527136373262611120182) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764505) (lf 107764488110136) (lf 119311441764505) (lf 119311441764505)) (lf 3522869)) (node (node (lf 29139004497941) (lf 8855355976573503766558) (lf 29139004497941) (lf 29139004497941)) (node (lf 864792845495992472) (lf 8855392028460266979400) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990851) (lf 107763280150566) (lf 1990851) (lf 1990851)) (lf 878296495806578716)) (node (node (lf 10330573028832560988168) (lf 16107044904) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 40136939708425) (lf 9002758780282980319240) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855504637150434525356) (lf 118761215164496) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 783709901133512728)) (node (node (lf 8486322024707295297670) (lf 7822239238048180518958) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353737) (lf 130851414065166) (lf 132506252353737) (lf 132506252353737)) (lf 16577650871) (lf 9371954879332323426328)))) (node (node (node (node (lf 1204359) (lf 954848888546983964) (lf 1204359) (lf 1204359)) (node (lf 164933992292388) (lf 116559910174766) (lf 164933992292388) (lf 164933992292388)) (node (lf 119311307530389) (lf 8707691946493453205524) (lf 119311307530389) (lf 119311307530389)) (lf 134155989614776)) (node (node (lf 10537246859) (lf 6641611579735509680158) (lf 10537246859) (lf 10537246859)) (node (lf 9002857885867424759956) (lf 131953610063926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827027) (lf 129756331606096) (lf 1827027) (lf 1827027)) (lf 3424597)) (node (node (lf 6641530511650192507012) (lf 918828887084204072) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1040431) (lf 131955757547606) (lf 1040431) (lf 1040431)) (node (lf 15369543845) (lf 9002902921859335503928) (lf 15369543845) (lf 15369543845)) (lf 1008913530458210348)) (node (node (lf 103914386137229) (lf 7379517379178834346028) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595147913) (lf 9002902895471056437256) (lf 128106595147913) (lf 128106595147913)) (lf 62129856913489) (lf 7527055291976643887128))) (node (node (node (lf 4630814725) (lf 7379508363183486566428) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 8855256909476329340980) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415315) (lf 1228822) (lf 135804250415315) (lf 135804250415315)) (lf 3482023)) (node (node (lf 1171471) (lf 7822230222052832739358) (lf 1171471) (lf 1171471)) (node (lf 828762948696850582) (lf 8855355995265201438784) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 17114587295) (lf 8560036937906308562980) (lf 17114587295) (lf 17114587295)) (lf 3342701)) (node (node (lf 118208171548823) (lf 864791188308672552) (lf 118208171548823) (lf 118208171548823)) (node (lf 97926681115941660810297348) (lf 7305577260705321746440) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 8707755023276515573828) (lf 15503777959) (lf 15503777959)) (lf 14228676692)) (node (node (lf 1368227) (lf 8265042159511796252716) (lf 1368227) (lf 1368227)) (node (lf 44535388921925) (lf 107761535320076) (lf 44535388921925) (lf 44535388921925)) (lf 16577896691) (lf 8855256894083166552088))) (node (node (node (lf 2617368583) (lf 7896125283639350624284) (lf 2617368583) (lf 2617368583)) (node (lf 1974465) (lf 8855355988668131672116) (lf 1974465) (lf 1974465)) (node (lf 48934106603593) (lf 114360215797796) (lf 48934106603593) (lf 48934106603593)) (lf 3490077)) (node (node (lf 14026907785) (lf 8265006123018195828766) (lf 14026907785) (lf 14026907785)) (node (lf 11511025036863824265240) (lf 9372026958916594040896) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892581) (lf 118758262374436) (lf 1892581) (lf 1892581)) (lf 3391869)) (node (node (lf 13745439023113) (lf 954873077803057192) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023060679) (lf 6125057697579801018376) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 9002947965552190685254) (lf 1941613) (lf 1941613)) (lf 8855139800492854706200)) (node (node (lf 30239724216359) (lf 9371954890327439704108) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 8707754992490189996044) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 8855355973274968883224))) (node (node (node (lf 79791760605869319544422404) (lf 954849988058611742) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1387172460461588500) (lf 8855301946572114755638) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564384969) (lf 129754720993336) (lf 14564384969) (lf 14564384969)) (lf 3277113)) (node (node (lf 86321931657363) (lf 123155906297886) (lf 86321931657363) (lf 86321931657363)) (node (lf 12617924778) (lf 8855446071655795523656) (lf 12617924778) (lf 12617924778)) (node (lf 7047258181) (lf 8560262118987189125158) (lf 7047258181) (lf 7047258181)) (lf 10940039198)) (node (node (lf 119307280507029) (lf 1144031961552699432) (lf 119307280507029) (lf 119307280507029)) (node (lf 57730333745223) (lf 7674674271766769500168) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 130855843250256) (lf 1957999) (lf 1957999)) (lf 918817891967893528)) (node (node (lf 31338833174537) (lf 9371765740242601426990) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069898653896) (lf 101164599672846) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 140204310323383) (lf 6420178592157042720796)))) (node (node (node (node (lf 1335435) (lf 6715389547731715719196) (lf 1335435) (lf 1335435)) (node (lf 11611234445) (lf 139649654702126) (lf 11611234445) (lf 11611234445)) (node (lf 9003002018649834406084) (lf 7674737328758622568468) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3113068)) (node (node (lf 112710479093899) (lf 7527055295275178770462) (lf 112710479093899) (lf 112710479093899)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 129756868477016) (lf 15101305045) (lf 15101305045)) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 1080958476085461032) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559225) (lf 139654083887216) (lf 12953559225) (lf 12953559225)) (node (lf 7449927719) (lf 114361557975096) (lf 7449927719) (lf 7449927719)) (lf 13087653934)) (node (node (lf 120958896808076) (lf 7379562415175108132908) (lf 120958896808076) (lf 120958896808076)) (node (lf 128107668971721) (lf 114358336749576) (lf 128107668971721) (lf 128107668971721)) (lf 1657386792662138960) (lf 8264925054926368129048))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 7822284277342989189172) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 7674728322658879438870) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 10671480967) (lf 7084369466302363254814) (lf 10671480967) (lf 10671480967)) (node (lf 1107986125593821334) (lf 123158187999296) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 23623114840) (lf 8560118002699601379364) (lf 23623114840) (lf 23623114840)) (lf 3482023)) (node (node (lf 100615985488019) (lf 1008906378532012072) (lf 100615985488019) (lf 100615985488019)) (node (lf 112713432342661) (lf 82472499068936) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 8560226106682844512324) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 16107724912)) (node (node (lf 29140078370853) (lf 7822338316140471222316) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551661581) (lf 129751768203276) (lf 59928551661581) (lf 59928551661581)) (lf 1108019665060905138) (lf 7896071238244798824472))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 131953475846196) (lf 16308936883) (lf 16308936883)) (node (lf 48934106505241) (lf 1343524) (lf 48934106505241) (lf 48934106505241)) (lf 3195173)) (node (node (lf 10134659219) (lf 109961766567966) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 9371864833728054919240) (lf 12416639157) (lf 12416639157)) (node (lf 1876131) (lf 129753378816036) (lf 1876131) (lf 1876131)) (lf 3506557)) (node (node (lf 48932092846103) (lf 954875276826345512) (lf 48932092846103) (lf 48932092846103)) (node (lf 963880284776317062) (lf 8707601867903835865096) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129722466349) (lf 118760544075846) (lf 62129722466349) (lf 62129722466349)) (lf 7084261376612771282968)) (node (node (lf 88859811120685952352403462) (lf 98967723868206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192777) (lf 118756651761676) (lf 62128917192777) (lf 62128917192777)) (lf 17114783987) (lf 123155503644696))) (node (node (node (lf 110511187370117) (lf 1144001175226744862) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517816152213) (lf 7896107283534492270646) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368585) (lf 118760409858116) (lf 14564368585) (lf 14564368585)) (lf 3522881)) (node (node (lf 117108525670547) (lf 8265096195010743402526) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058221) (lf 123158993305676) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 127554489745446) (lf 7852564549) (lf 7852564549)) (lf 107214061027368)) (node (node (lf 101715094446217) (lf 7084333445201925619756) (lf 101715094446217) (lf 101715094446217)) (node (lf 57729796874309) (lf 101164197019656) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735727) (lf 129756868477016) (lf 140203907735727) (lf 140203907735727)) (lf 1143997876691861528)) (node (node (lf 57728185999397) (lf 7896071250339426730030) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309199059) (lf 82473304375316) (lf 16309199059) (lf 16309199059)) (lf 16577896665) (lf 7379409283991684235292))))) (node (node (node (node (node (lf 286739) (lf 8855148809891132719132) (lf 286739) (lf 286739)) (node (lf 15772000427) (lf 7896107279136445759534) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 107762072190996) (lf 1744981) (lf 1744981)) (lf 16443580601)) (node (node (lf 13624254603) (lf 7527046288075924013086) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 7822338321638029361206) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564270233) (lf 114362497499206) (lf 14564270233) (lf 14564270233)) (lf 3342661)) (node (node (lf 99516071190661) (lf 9371909846634584522782) (lf 99516071190661) (lf 99516071190661)) (node (lf 532527) (lf 9371909871923351961676) (lf 532527) (lf 532527)) (node (lf 15638241477) (lf 7305793459875714990136) (lf 15638241477) (lf 15638241477)) (lf 116561319460904)) (node (node (lf 7969822186296669536392) (lf 8855220876281263800364) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57730333810761) (lf 8707745983091911983112) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317913796782) (lf 130857453863016) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 7822194189957278826520))) (node (node (node (lf 1409359877) (lf 7084333436405832597532) (lf 1409359877) (lf 1409359877)) (node (lf 12684992653) (lf 9371954891426951331886) (lf 12684992653) (lf 12684992653)) (node (lf 9003002018649834291348) (lf 118757188632596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114775774)) (node (node (lf 11611119757) (lf 8855220868584682405918) (lf 11611119757) (lf 11611119757)) (node (lf 101717107957927) (lf 7896107289032050409536) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 130857722298476) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 47832447000599) (lf 1080959575597105192) (lf 47832447000599) (lf 47832447000599)) (node (lf 1614019) (lf 9371954912317672259668) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 9003074058645175894072) (lf 15638257863) (lf 15638257863)) (lf 13423370312)) (node (node (lf 122056462221454) (lf 8265006130714777223212) (lf 122056462221454) (lf 122056462221454)) (node (lf 8560262138234951729288) (lf 127552476479496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194321) (lf 98966247473176))) (node (node (node (lf 13221666949) (lf 7896071240443822080028) (lf 13221666949) (lf 13221666949)) (node (lf 1433773) (lf 109963242962996) (lf 1433773) (lf 1433773)) (node (lf 8191327264458147414166) (lf 8560226081394077073430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326231)) (node (node (lf 783713206178758790) (lf 8855256897381701435422) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737953558569) (lf 8855392024062220468288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1013431976714764496) (lf 8707745998485074772004) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211639)) (node (node (lf 6715326495144419672198) (lf 954868679756480552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7822338331541218279556) (lf 108860778528776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145161) (lf 8707908145663846449220) (lf 16175145161) (lf 16175145161)) (lf 1008923977362178134)) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306960629957) (lf 91268860657676) (lf 130306960629957) (lf 130306960629957)) (lf 13724904574675183108148) (lf 7822320290746845429784))) (node (node (node (lf 13355835527) (lf 9372026939125384740892) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 9371954894725486215220) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709622509781) (lf 129753513033766) (lf 123709622509781) (lf 123709622509781)) (lf 3440941)) (node (node (lf 945853788350218387) (lf 112160789856286) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526453) (lf 139651399532616) (lf 12953526453) (lf 12953526453)) (node (lf 1990891) (lf 8707691956389057855526) (lf 1990891) (lf 1990891)) (lf 1008913529116033048)) (node (node (lf 10330428896601853558792) (lf 14227767336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535120453701) (lf 7969741112153366380552) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497500845) (lf 134153707094086) (lf 130307497500845) (lf 130307497500845)) (lf 8264852997332330070040)) (node (node (lf 1035927981531652258) (lf 7379517380278345973806) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 132506252353741) (lf 114358739402766) (lf 132506252353741) (lf 132506252353741)) (lf 17114783927) (lf 8855401009271242670104)))) (node (node (node (node (lf 1335429) (lf 864776894657396764) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 7896125293534955274286) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 1212436) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 135256306548920)) (node (node (lf 1155085) (lf 8264916051025648255006) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 116560447045686) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 130855172161606) (lf 1827037) (lf 1827037)) (lf 3178833)) (node (node (lf 117108525670533) (lf 810742494416699432) (lf 117108525670533) (lf 117108525670533)) (node (lf 450591) (lf 123159530176596) (lf 450591) (lf 450591)) (node (lf 15906676901) (lf 107764488110136) (lf 15906676901) (lf 15906676901)) (lf 11544059948)) (node (node (lf 19059154964) (lf 98967589650476) (lf 19059154964) (lf 19059154964)) (node (lf 128106595147973) (lf 7969885227341442498568) (lf 128106595147973) (lf 128106595147973)) (lf 1974385) (lf 6715398552731947221016))) (node (node (node (lf 2483134469) (lf 8264925057125391384604) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 7527091336166825705524) (lf 1433647) (lf 1433647)) (node (lf 12617969311018801217558) (lf 127553416003606) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3318163)) (node (node (lf 112710479093893) (lf 7379508364282998194206) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 112163071557696) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321375) (lf 2015350) (lf 15101321375) (lf 15101321375)) (lf 3211625)) (node (node (lf 118207768879251) (lf 954862082686615592) (lf 118207768879251) (lf 118207768879251)) (node (lf 1613893) (lf 8707502788712033533960) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 7674737355146901635140) (lf 16040911015) (lf 16040911015)) (lf 1008918479804039244)) (node (node (lf 303139) (lf 109962706092076) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 134149546344456) (lf 13758980235) (lf 13758980235)) (lf 1085498367919587536) (lf 7527091320773662916632))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (node (lf 1581229) (lf 112162266251316) (lf 1581229) (lf 1581229)) (node (lf 9076798001593970114710) (lf 91270471270436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773)) (node (node (lf 14026924169) (lf 105563719991326) (lf 14026924169) (lf 14026924169)) (node (lf 35737953542169) (lf 9371909865326282195008) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709958062288) (lf 108862657576996) (lf 123709958062288) (lf 123709958062288)) (lf 3187075)) (node (node (lf 7896026205551489900678) (lf 1144019866924613672) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1630279) (lf 129751499767816) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 134153572876356) (lf 16040943819) (lf 16040943819)) (lf 7379400274593406222360)) (node (node (lf 1026915284114751620) (lf 8855392013067104190508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 7969876222341210996748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443547829) (lf 112160387203096))) (node (node (node (lf 1122313) (lf 864777994169024542) (lf 1122313) (lf 1122313)) (node (lf 1387139475112755220) (lf 105565330604086) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 123709622509769) (lf 108863999754296) (lf 123709622509769) (lf 123709622509769)) (lf 3359031)) (node (node (lf 46731190542357) (lf 9371864810638310735902) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548467) (lf 9371900862525073948744) (lf 1548467) (lf 1548467)) (node (lf 8929278100447367282850) (lf 9002902911963730853926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 900827138327379996)) (node (node (lf 10330573028832560971784) (lf 17046683688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 48933703852103) (lf 91268592222216) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080994218401956012) (lf 127557308317776) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 810731499300388888)) (node (node (lf 31338833174565) (lf 7896026214343152943150) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101206729) (lf 1163278) (lf 15101206729) (lf 15101206729)) (lf 140204310421719) (lf 9372026936926361485336)))) (node (node (node (node (lf 1335431) (lf 1008892084880736284) (lf 1335431) (lf 1335431)) (node (lf 164933992292364) (lf 117659421818926) (lf 164933992292364) (lf 164933992292364)) (node (lf 121510599237781) (lf 7305793440084505690132) (lf 121510599237781) (lf 121510599237781)) (lf 25502318700)) (node (node (lf 11610988683) (lf 6715398556030482104350) (lf 11610988683) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 139650191573046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827019) (lf 130855843250256) (lf 1827019) (lf 1827019)) (lf 3539285)) (node (node (lf 7822122132367603810436) (lf 954857684640038952) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1040415) (lf 139652339056726) (lf 1040415) (lf 1040415)) (node (lf 7047274567) (lf 108863999754296) (lf 7047274567) (lf 7047274567)) (lf 1080958479508570156)) (node (node (lf 103364630315148) (lf 7527091331768779194412) (lf 103364630315148) (lf 103364630315148)) (node (lf 128107132035269) (lf 108860778528776) (lf 128107132035269) (lf 128107132035269)) (lf 62129722695761) (lf 95667712540696))) (node (node (node (lf 9463472261) (lf 7084369465202851627036) (lf 9463472261) (lf 9463472261)) (node (lf 11745419407) (lf 9371765743541136310324) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748119) (lf 90170020102166) (lf 119311441748119) (lf 119311441748119)) (lf 3514795)) (node (node (lf 1215997189164187654) (lf 7896017198347805163550) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1107986675685277862) (lf 9371864829330008408128) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1843297) (lf 8707610890496253411364) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 100615582834823) (lf 900819985864507432) (lf 100615582834823) (lf 100615582834823)) (node (lf 97926681115943859833552900) (lf 7674512142180183867400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 8781541999571487998020) (lf 1908841) (lf 1908841)) (lf 14362894422)) (node (node (lf 1400995) (lf 8855337969871575646252) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 108861046964236) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515) (lf 7527136356769936703512))) (node (node (node (lf 4764852231) (lf 8855355975473992138780) (lf 4764852231) (lf 4764852231)) (node (lf 131954281660588) (lf 9371864822732938641460) (lf 131954281660588) (lf 131954281660588)) (node (lf 48934106603545) (lf 127554355527716) (lf 48934106603545) (lf 48934106603545)) (lf 3522845)) (node (node (lf 1712269) (lf 8855301933377975222302) (lf 1712269) (lf 1712269)) (node (lf 11511056563710483300376) (lf 112163608428616) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1925349) (lf 8707908128071660404772) (lf 1925349) (lf 1925349)) (lf 3416479)) (node (node (lf 31337759301653) (lf 1080973869248479272) (lf 31337759301653) (lf 31337759301653)) (node (lf 118210990497927) (lf 6789140484234552836104) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584194667) (lf 114362497499206) (lf 7584194667) (lf 7584194667)) (lf 6420178589958019465240)) (node (node (lf 56628540153895) (lf 9372026947921477763116) (lf 56628540153895) (lf 56628540153895)) (node (lf 53331750395977) (lf 108861046964236) (lf 53331750395977) (lf 53331750395977)) (lf 65428660084791) (lf 9371864807339775852568))) (node (node (node (lf 10268778631) (lf 963857187447570462) (lf 10268778631) (lf 10268778631)) (node (lf 11363716797751741415444) (lf 9371810780636921724982) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14564384921) (lf 1507384) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 99516071190675) (lf 131951999451166) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953559221) (lf 9372026963314640552008) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 8707836071577133973542) (lf 7047258149) (lf 7047258149)) (lf 13087522846)) (node (node (lf 101715094462601) (lf 1080987063388209192) (lf 101715094462601) (lf 101715094462601)) (node (lf 48933166964745) (lf 8560117987306438590472) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 134154378182736) (lf 69826572574767) (lf 69826572574767)) (lf 10200875032)) (node (node (lf 57728185999399) (lf 7527136368864564609070) (lf 57728185999399) (lf 57728185999399)) (node (lf 5839167571) (lf 107761669537806) (lf 5839167571) (lf 5839167571)) (lf 140204310192311) (lf 6641539521041959993372)))) (node (node (node (node (lf 1597579) (lf 7379472334386467536924) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 7896161322331974303790) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117540287063797563540) (lf 8560181044298291658772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 25502318700)) (node (node (lf 112711552835723) (lf 95668115193886) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 9371954895824997842998) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305037) (lf 1769560) (lf 15101305037) (lf 15101305037)) (lf 3375457)) (node (node (lf 7822230220957885309060) (lf 864786790262095912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953551032) (lf 8265105231896812109908) (lf 12953551032) (lf 12953551032)) (node (lf 7986798631) (lf 8707836081472738623544) (lf 7986798631) (lf 7986798631)) (lf 13087719478)) (node (node (lf 990895282651824268) (lf 7527136367765052981292) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 128107132035209) (lf 8560262102494514708488) (lf 128107132035209) (lf 128107132035209)) (lf 1657386792527921232) (lf 8855220865286147522584))) (node (node (node (lf 10000375941) (lf 7822239228152575868956) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 7896071253637961613364) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 8560172038198548529174) (lf 135804250415255) (lf 135804250415255)) (lf 3293449)) (node (node (lf 11745222791) (lf 7379517371482252951582) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 131954281152576) (lf 1515577) (lf 1515577)) (node (lf 23623114832) (lf 8707691955289546227748) (lf 23623114832) (lf 23623114832)) (lf 3178869)) (node (node (lf 118208171532435) (lf 1080963973643681832) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111478853765) (lf 90169080578056) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 114362363281476) (lf 16175145191) (lf 16175145191)) (lf 17046986878)) (node (node (lf 88255274378863047984037892) (lf 8265060173910305767468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124497688531337228) (lf 130851279847436) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2007157) (lf 8265006119719660945432))) (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 139650057355316) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 101166210285606) (lf 53332287332425) (lf 53332287332425)) (lf 3260709)) (node (node (lf 12013707411) (lf 7822320294045380313118) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 116561655005256) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 130852890460196) (lf 1925351) (lf 1925351)) (lf 3539325)) (node (node (lf 31337759285257) (lf 963882476215304232) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035937878814244998) (lf 9002749773083725561864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 8707908146763358076998) (lf 7315497005) (lf 7315497005)) (lf 7379409281792660979736)) (node (node (lf 100617059360903) (lf 7896017207143898185774) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513262256791060552) (lf 8707908114877520871436) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16577880279) (lf 131951596797976))) (node (node (node (lf 13490135177) (lf 6641602572536254922782) (lf 13490135177) (lf 13490135177)) (node (lf 134702322573477) (lf 8265042165009354391606) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307448473) (lf 127556503011396) (lf 119311307448473) (lf 119311307448473)) (lf 3547567)) (node (node (lf 117110136283283) (lf 8855392005370522796062) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058205) (lf 131955086458956) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 8781713119864653971494) (lf 7852564517) (lf 7852564517)) (lf 98966985670696)) (node (node (lf 119309428007049) (lf 7379481350381815316524) (lf 119309428007049) (lf 119309428007049)) (node (lf 44535120437257) (lf 7305793433487435923464) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773485231) (lf 130856380121176) (lf 140203773485231) (lf 140203773485231)) (lf 6420241640352802766872)) (node (node (lf 57727112224777) (lf 8265006131814288850990) (lf 57727112224777) (lf 57727112224777)) (node (lf 14295916691) (lf 7231799298206673846292) (lf 14295916691) (lf 14295916691)) (lf 16577798361) (lf 7526983236581629083676))))))
set_option maxRecDepth 524288 in
private def p22269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d46ef4337864e0f12150c5230ce1013e02782a0838706bc0e141c1835e07020eec323066d06c60d881dc83b306c40ec4325864a0d4a32bc67f0cad19de35386a48c8319dc320468d8d7a1a32335c6cd0cd51236370848c8cdf1b8433746918d921a42246c69b0919392e296835a8d0b015c3424e47894238aa71ac4671c8d38161948e4a85370ca414d46cf836638d2072c32d01c9016e02d86ce9c070cac7014dff864e38121aec06b06b937f61938dfe9bef01a46fb420d8a5237f20dbc1b70419079e0da81e687630cac1d841d38366074a0e8c1b303a107360d981cc839f06cc0e74347864e0d1a1a6c32706990d86194836084c706e41314405865a10120e5c1b303950d261938348868b0c9c1a242b380d20aca221c5310885379e0348e52846f019411b4dcb80da372a6edc3271bcd0f161e283489b9b0bcc15b41e98046138c0f446d78256008a368c0b900451b2e14082f48d8f0184359c52d1bc11ab62a685688d270a9c17a4399807a0e647264647896218aa159c1b50566376a2edc1b5055a14cc0f3443b8a6210ea207c40f0d4214ee36b86928a3301b46e6433586460cd20edc1b103b50d4628b835083db01a40da82b303d9134e32086b30a75105620a849a88870ca4035844306c10d7e2938129865201841af40078a32152c2ed86c70d961b4433b86ad0c8e134c00381288ce316942a442a182be09ac150451f89fa10342e342a183ea0a84338851e9cbb006c0634e5b895a133205bc0b70d09396627385869b930ca4293839506bd1a2e0da8dc8884f17b415d442388461244213434b864e0d2a322c351016f02dc322868a9caf12940cc4e2589ae161a142c499092e111213dc28504f60bd228fc1b10a3d08de11b8df28d0b146c1a845dd8bba13ba317c62f0d09147e28f8e249bd315342c3417382e637a272ac20b05e9394e2948df683d706d40f54e51896a06a2727c227043a0bd26eec4970791113619184fd08120cd2225c44b092a1132358c04703011aae0368ddc8d3b0fec224463f864e1aaa03ac53d00a21ac403a869d0c7d39360bc805d0101392e298806106c119163648644828f003400481469c9300240a4435b86520d6a14dc06706bd0a5e14d82ef052d391e24e84ab099137260368dc89c8b04d425984489c8704142528420887710ec1ad4c71891e189a0b0c14f180a0584638414f82be0594604414b829e00540a54e418bce189271fce3f1c82315c0fd8c729c8307fc1008c509c7f2d345a181fd167d38f60d98041039538ee06e811487db0fb471cc483099d15ce24e8479099115be2b984d70add38de36d86698d7a19a229ec5170a7938d628a81d29c6712bc0d542a985520bd2718c0dd0291161626a84d70b091ace33b86b29c5f14346de4e2d81ba046a6d4cda9093507b629981ec89a30c9c24e849f0699133e268848f099d38ae25784c89c530ff42de4e27836e0814011468980a21a22712c2a103b5388e00b84ee8d9f14841a846c38a5e161a1a8c32506a106fe01481be8d6f197c32ec6b70d8518ee12c82f48b1706d429784ee886f162c31d40e581ca10dc20241bf835e0dcc0f8804f037e18f6039865d0da218f2347ce190d1d1a26192835100e61a24367863a9c43103c70fc6d90d2b1b3434a4e1d864e0e6401e834a8dab06bc6df81c28c671b543198e1b8d4212f2199c3230665386636786889c2f03bc6034e15835e06fa338c2d50ccb199436786709c27037408b4e11896a18a2707c4a306720f2a706c4b10bee189a705c5dd0c4d38262af861c9c0f12b4314459b88be12e208fc5590b35046608c800d023d381602383469c07153c1d8436380d60d8a700c5dd0c4e12542de464b8d9a192a1b1c329088614c41b14dff8a0e0d126fec5090a9137ee0da81e89bef06d46fb4df9836a14d40f44df7855607aa6fac5a70b1137ce0da852903d137c625183ce9bdf17443084ded84b20ada6f5c047023519ce1c886729bd303740a646758d6e19d20f2c1b503c90d76194835c8d8b0fec24d438f871e198a317c62f0d89379e28a80490691379634e868487231b4432e435d887a0e441ae46638a4e3782318c6310cc5378e194835c9bc30ca41af4ddd865237726efc1ed0a5e14cc3154ddd8a6a0d7a6edc53303d5376606e81469baf0c046c6410f821e03f40114dd581f204240114d8d894a36326e9c4a3083d374619483629b9f371425f4dcd865214d41b14dcb836a14d40f646438d92190a336c49f079518e631c866c9b9314d40f546998dc21a626e3c64f0d41371632c86a09b87129c6e0c2fb033936fe342869d0cc102c625380b09b7b15342b54dbb8cd61b3436c4db9837a292a6dbc4e109ce160a6dac4d509ae160a6d9c6370db91aee36a855b0c661ae42cf46358c6a1aea6d8c2bd05e6090a6d7c1b703720bd26d6c6650d9e1a026d5c6790c9f1b5c3274da981ca06a26d3c32b065a126a6d2c3f70861363e6c7859e9b4703a42df84209b43156c10b4d9f8ab618726cec2590407080c17e82f49b37196433c4d9985fe040c0cd49e7860e0c144f34d978216062a6cac13303511aae288834a8b171b3c33245898b12137c2c5467d8c7219f2316c62d0d56134a6c9c0dd004536461fd84208b37166c30e8d8f8d72196636b86d48cab1b8432c40b181620c040ce46378c6e19526c6c1050335) (ReplayFast.packedGroup 6 0x140401a83329c2b00d42808e149c4700647114333866636fc70a44f589ea0cca6e7cdcf0c3908ae020822a9eeb16847ba462f818e036a28fc62f0a3d3dd629782391bd13d962d585291ec908ae287822b039d19ce2d585030ce53dce1ee8a049ee314ac2c34f6f8a92137e26f856a8c7b140401a863d1c293db603482ab03c93dae048882a9ed3002406346918d220cca6fcc06d1bf119ee10a86690cf53d9e2968de89ecb140c2a44e1f85c604ec2f682b889a703c470f43df8a060f7c2a441d3808a074a028c05109a5191602b86449c77011c71d439d873a15227b1c4df0ae13d862d48548850f144c1434f5f8daa0cca4c8c55913210446088810505d90a1e14381cc9ebb02440c845638ac615942774f5b8a9e126a743c1131d0d0a3e09f81430045074e14781d29eb30c9c19583c89eaf12cc0a281a89eab0eac1d185271ba13d4e09981a49ea312cc09a81a69e9f12cc09a81a89e9b05040d24f4b9b8e12f27a4cdc7097d3d1e057819e9e6711b47994f459a7a2e6c1b68d529e87011c77f4e1f8b8a187c70f8f40886b10d424d4f4187ee115c2094f3f82060a5a245cb5d19ae07e465b41d38a26074a1dac48b076a104279ec5e50962189a79dc1051cad3c6617f8f189e7314443054f379dc6382279ac57d0c513cce082841e9e6302a40cc4f2f890a3bd2796c53303cd3cae1758f1a85cb0bdc172831e9e53157404882169e1f3c3c36c4f2787d2133a78cc103032d3bb60748eec8b733b3c2e286570dbe3c62070c0e10b721012792c2f7063d3c8e03481e49e43143c0e64f1f8bce189a78ec2fb1db9064e78c8db303250f9e1f386a69d8312747604f1b85f60c7a6e1c0a91b853c662af861e8ccf19ac3334f178b8a36ea78ac57d1c813c4e24284ce9e2311ec77a4f0f8d2a104a786c1df05693c2e2e2861a9e1315dc08f4f078602029c0cb80f502023af424980770046389c066808c9cff0fa473f40978146025c0114f0584b20a52781c497079d3c061e58eff8a1a0d2a77ec4ad099536ee6dd861a9df714441a44ef98a5e079a779c3011de51a5e1ff80e684ef1a5c31c82769def195c34b4ef587e6133a779c4a11d793bc6175831e9ddf155430e4eed8b7e0a52775c0a7032d3ba626783bf87e60efa239c4ab08e6132a773ce63079d3b9608582949dc71b7433b84b89b6f14ac6db4ee18ab6367c76fce3704293b76170831e9db714c41ad43bf849e0efa76cc0ed031d36ee6dd82729daf0fec20e4ed5895a3b2a769c11103350efe1df8ed185ee0b9c18f4ec59c7e25b2596c4ab08e2132a346c4a11cd50efe59683bf0d193b062558ec48d1b2a541888b1c877f272c1f483ef07aa12b47648ae515fe217c7608a5d0abe0efc7658b10877f0cc4767868d077d3b3e04880f303253b2e23d8eca9d9b03047194ecb893a132a764c4a11d8f0bec06b819c9d8b119c2654ebf9b6a3a8a346c68d0ca53af6053819c8c93193c3244bc9808a072a596c0d71b82093c06c83e91d7a217c75f80d7049e03641f482e1063e0bdc2b7896d1d86272c57f80910abe2cb45e181fb17913b0e28481cc9b8312846e04ec193962bfc048885e9d7f3b0475c8ebe9d830bec75fc56f13962bfc42f80910abe2f7a75ec2e1063e0bec2b7896d13962bfc42f80910abe2f241008b2c9d7707340e584d5001237ea75cc4a103393ade0358de29d6b0b7c18f4eb38d26090a758c5091ca700ec0e74395872a394a21bce9504d210da226c0351d2a36fc2264d9380c6364a72ec0631cba0542757c4b303513ab625686269d57019c3594335881a0cd2120c065048139662708e589d53168c2a44ea78082073a752c51303993a8e29185489d33145474c4ea1896606aa0e8c00903a116de2db82629d3f010c1a344418882374274ec51500920d3228bc0871c05134e28b8379005213dc2694e9b8aa206da74cc0490695134e2698072887310e4219849a872f10646ff43378a0e0e5c19b463f808e18fa19bc043066d0e3e036838e9d2b09a474a4e9780d6198a1c9c501066507662938392804b147401281d89d2b13fc0e04e938b5a0e5c2a44e91875a154a339c5270a9110de33982d483b308c4039843703b10e4e1c9829a9d1f086c17a4391806a0dac1c881c09d1b096415c4e8b81560f32744c12f01cd1abe02e8177010114f628481ce87230e44357853c899312542644e878ba2108a742c51503a10e7e1cf8dc98b5a1522368c515039d19fe01d81ca87a701846e443cd879a124c1e9441781ba1b447184241848219fa20ac41708293a0e2998dfa9d030984714468f85ee0a4a20dc41b06990f7e26f856880b7016c34783de9cff127c2634db79b6e17e273ec64f031d39ee178819c9cf314b46e84e77896a06aa73ac49f079139ce07f80e6866b13f419a48bf917e23840918a7c917f049c09288be9ce300f428383489cdf0f3c736c497099939ae17d819a9cd3096c0734e6784be039a732c41f09320f2a731c4970991398602f869a8d231a44341463f883618fa72fc0611bc5394e03083c49bbf12d40d64ccb875e02321f0c68f07c116d630a85b50c251b8628683488d9b025401146c989420bfc0ce46bd89420662353c4ad093e1332352c49508411a6e11c867f8a5e37ea338c67119960d9c662467186f60dbc66145358a6a0d821e2c52706c101d61bc807486a7)) (q (ReplayFast.packedGroup 6 0x3c8482fce3d079941762408dd50315416e4bb82d10fd50aee09b81df0575416671e8bc9032d199e333826e9207296c4e481bd12d50976481825c9d2712947494a33894a067249ec2b105e924c6519893d12620b044a54e4f815a04040cb45bb9fba3cf40a642b1856216ea0b9cf7f05f60c7c25a81a9055e3fcc73b8e110b760bd40448e4f032e3cf40b9505784c60bd22ddc0e30b76098a057c4a7020202ba772c5d11dc94156259869ca0a706f462e40af815e06624f8c9e1058227c2828c3b715b53d060788f40a09f0b14139504d8cb23e62584c56f195226fe5848559137d2c2658489d2a0970c3c49e5049859e3eac76c490392061f72816d02d031d411e1d68f70a08b00341a350438686012a81bc5e5206d410617c8edca07f0b141374f7d831e186c0748f7ca07b40a46d98f0aa0772c6c50c8577163140e612f82b8a06f11ac34e5035860a0c2c54f5033824a05aa818cf530ef1402617782b89efb16fc6c843fda012194211fc3ff07fa098a044c23f011101967a9813300ca3df2714c2610b9238a26e6c2331b993cce79984991c1d40be3278659031e09ac30d45cd8b9a17242c0502d84da186a815c5a51c2140a6079818ea04f03cc78b50259e5a3be43154e8580923a12519d02514660b34539502585860b1c52050238b9a13ba5b4cb6903213ffe7ff8c72a043125c1e545818afe160280fc1411bbd40760048116a0370a540228292a0330d0c0898dd2a02f128c1e884990849405617f90148a27121c1d5403b8a2600ec148501582063a9c78c5013892a06b2808c2391c812c262af8b08813b082404e8cca9edf140c7b74903824e048c481500f88d20fec799c3391ba53c360a08f0c8a17142c2b545138522144c0e745cf84b2173c2e58f32a01b0fec23484a306721072805c141027a008a74dc4a31b211b1625186c48113022474d4f47894e0bfc7a350098c9605aa396c72d0e5e008a753c5131d4e0a42289c2910a260a52803c2930376085230fc5590c3d401601c81169b2311ac6c85003896606b21e4c4a3079105a6328864b02d13fd6259814503592da632b8ff480cb019415c4b6386260c544854b5596c62d540fe8b68a0033fdc74182b89fdb3fb45a18c5f03f231ca7f8c18b030211dc0a846498a463fc20b7c64902dd3ffe0f98c5e880304dc78640758802177c2e580749ffb37dc7d681a49ff711dc2254ff986d62e327fbc25905693f9e0478fe69feb1b7c30f4ff38352018c0d54ff18a4a18aa7eacfd516dd019629980649fdf101424d4b41968207ec0fa8c4e96832d0459fc1ef167d3fb67f681f703ea2d327f6cc6504022d0213ec27d05e93fae6748b6f03f632e27f4c1fd189d3f9e31b81909fcb09642f382b69fc701740a64fe19df23cb43124fdf80be07aa7eec5e71efd3f6e2048d0e9b4b115c6d24fd98bda051415c4fd7877618726e5cf2d1b960794034844a9fab2d840f98ba68d6f1adc2e34fd38bee18aa7e8c58919553f3e2e8810b052d17ae17e85eb05210f1e7088579078d0d4e25a835282f705ec0d44fcd892212641e841b983723ec211dc4b51c2208ec0d54fcb9b660642781c48f1e0501960328dfa840f081c17a4fc985fa071c2e782928daf04c436b4fc78baa3dfa7e2c1c71f87173c14b4fc182561a5a721c46d07f6390a7decfbd031d03162a285cf0c21030e06280c29f7f07140838296989333cc624829f1a393d1e0868f469f7b36cc30d4fbb842e3ee633486529f3712d46ca4e0181f60434011458b84b2151c7008e410bce3e6c3098e0d0af215ec7bf82b70572121c711858b004205227dbc48f033d3ed614b86d10845389618388a5861222921a9c35300ca39da6d4c4d51c492a7629787b380d237ea3a5c2f305e20a4a061c0c30045147e0d48da9029909763d98a9d024a231203ac25d0b7900ce28f8032804f009c0af820100e91c561498295008a073a389c7130e2a13ba3a4c7490e9613ba4dfc55b137d380612e85cb1c01191e2f286469f6738fc4b54fb184b6008a7cdc5cf0c1917d625183391f3610722f8c5f50be13ebe184830511890106020853c9d1f0c1c7474fad80ca07aa7d5cdab06353a3e18289f0853317ac14c427985fa09e47474fa9803605327d3c55919513e967bf8f711c213e8e13c82f49f4312d431545818b0213ba2f8c5f109dd3e3e2528f8e9f2b11f47ca4f9f8c3603a42df84229f3b19a410b4e7185fe39c27cdc49907913e662ac861c9f2f042c2114f958672108a7c9c2d306353cce277850103c20ada769c55b195117ae179822c8bc309f411645018bc217ac277439185fe066a05bc057016d01562808390804b01540124e9387f63cca1c9c5071d2501460ff8050866b00d41c9403380660cd2220c52d08813af61808ebc9ce31294769443b865210ea140c2fb1b19037e14080de8837144420d46d180921b421cdc39b1ce114d603685348d9f01243674f9187b612fa7c7c19b033a02140874eed8c9e19640c78eed0c353e36077818e9f17029c78c4f8981523cea7c3c5e705713e162be8e109f0712bc2664f8188a636927bfc4b50c4d3df609982b48bbb129c0ce45b78afa18921e3c4b51c22189c2bd85dc87870f0c1e3849a89ef00a427b807481bf037c2db441b808e106a7bdc39b06bd3de602e80dd02e205327b3c5a11ecd3dde03180c68667) (q (ReplayFast.packedGroup 6 0x17ec2ff868f1de2093c6c589cf15da19d4592845908ca2c843f185e51e9e2ca418b88fe9b173bc4127824912c6427c6b5cadb0abe26da68fc3d507920dec8284cd3a1322e2a663caf70bca2bc2661c38306ee341c0fd8cc2946728cc5b081ef16f928ce7f58b8b0a6a0da45cb468f8eea25fc28385030a86151426e84db0c0217ec2ff868f01b2331c51984cf16491a3e3ba897f05ae141c28185430a12151426e84db0c0217ec2ff8cc714662bb43f184651a460b2c1688a9914c209643474a33884600e4040801501a63c9408a82fb1465331e06c8077049e033406983cd139e108c6ea8499011a0bc418f44998932124c20e49cf939e157c581477592fe0b5c28385030a8614242a286010bf617fc3ba495d92ba362a48cc7d50f1602443aa4775849e1dd479289192112372c68f8d6b0f96334c663838316b9372e52587a900e2372c5d14d6b9a3e06f43c54d1f9b960b4468f49199e4a092412780d9099e2464694905b1ad60b443ea878b0f9606f41eb8c549ad7295452587a907ae11946b5505ba0b6299248cc07721291dd63ba8919211306241598ed79dae2d745bc81ef16d53b5e76b81fb03ea32da76bccbf03e2339a3bac9630cea1dd46828ed701b2372a76bc3cd01a6372e5a7816518e934163f187eb08be1f2a4bfc2d70a0e140c2848601212e25fc8448919175526ce06983cc92ff425c76b82d70a0e140c284854509e218042fd85ff0ab625fa4d8c03503de26c46828661081237940ee49b1838607bc1348d04932b421c67881ef1a2d25fe1d9824f0cea258c4e4824912fe0f7484f80d9213925fe4bf89b108a626ca4bfc97f0bda372c4ca81d518d54286251841c8dab00d420482690da9427e84f8383213333240fd8d0ea12f426484b509f97162d845be836903de2e5c6fc8b6ea133156c2ac9098a13b315469f8d77213600d420486d58daa077284dcc551aee09a468e5099849e26ea84bc5031951425674190939a5233740f78d00a11333740fd8d28a03b14d42f6868a9daf0b5c28486010bfe3b5c778cd2319aa07ec5d14ed799aa348c0f78cf900be092474147758eea309e5d1891981a603641e6487399aa07ec691477599a607ec68f42d78a0e140c2a185090a8a18042fd85ff0eea0b5c33ac3e92119113600a901c85af17fc2fd86010a8a14242a185030a0e1dd418c84f110e60b5c226855b0cea246422f824f1225246618c844d0ab619d41278913122e11642518ed712310b5e1d98d451b020b5c4af4675849e246a16bc4071a8a17142068d2319aa0ecc18c80350382197c33086751bca0cd416b8153184e36fc5d18039010200546e181169b7f0db40ac8d5d0886312a439c5ff0bf618042a285090a86140c283877512ae25dc439896312e236042e28f251265258e251841d09320f2406b83d092bf33546c08d23006a3a54495cdbf03b921ce22f845912e242244b94775925621cc4ab89770eea119422c877b12e63d3c2f2887b062e25ea3bac8730eea35f42af824f123921ce3ba85591afa156418c844d9b1634a466e8d4b04d200d422683691d2a358c32f84430cea31340ae82d68eeb25444b0896308ca11643ba895f1e9e1794439831712c9258e4b18d7d0ab6093c48a495d9afa10246a5492ba126422c84a82e5212e24ac4b1895d0b8a362c2ad891505f23bc284bcf1321160b9484b8971125e15646948cdd04d2362a84bc33121220efa84ac9571f4e2542849d09312ae25442ac8d7d1a9634a466e844d1b15424e845895b21263e9c4b8509386623514231877b212315646a5508f8ef625c422e849d083a0fec4b9508b893a422a25dcdc70975423624f8ddd098d422e20e8495099542262518ed6a10f333c1b48cc88a4f149c1ad50859e16171478741d183ce079426a81d0a107072c0e6800909aa07aa7f2c2dd1fc9162e16e858a89ef07fc27b4fc181f23f02220c06b088142060148c54882f018c20b507f8f9a11643f449f586160c1c18289f4a0fb41ac658907b97060df45cf5079838a2d6a7e7c2e91f9d41de0098009016507a60da81e899eb03dc67a4e319b663822688c0691c612dce5b8836b16e5342e685836d1a210a6614c8346a0db41ac5c1906d173d41d624c849308412f6e2af8bda8207040c0c55073877a2ee2739c48707510cee1d28327067613ba1ffc3ff1ce541c61c28d3aa0df3a6411183cca0d741ac6a0836d1ab141b61b58b8ea0d70de41c28d3099eb100c67a50699bb60d146ff8511052d419e282850905252b0e83387bb08b62b0a833c46108a61ef214cc04905313ffe174818a9f470bfc0dc8295052606cc70040519692324c643805118a93d8e18789349d1302940114e7384b639ca729c313123d143e2878e5299eb096c7444ce589aa3d8a668cfff18a132f66338ca103e6316265acfa1088606a2659c64f1eb932c66a88d6906f22e625b3c50d06892d6e083804a85070a0c7d14b5596b632c45b381f303fe2d52658cb5b040207dc5aa4b6796ae07e46584b5b96b62d9c0f781fb16a92d9e67281f116ed2d6e65e8cb503ea2d6a5acccd116b207cc0ff8b6696b32d640fc8cb299a333445cf81f119e90a6617e8043008e0a62832c2ff1f6336bc7d882f49b37366c18d45dd815217727d4c0131f51418e2528ebca0470054004811c8b931724811490b86160c2448550618da2) (ReplayFast.packedGroup 6 0x424c1b4805f03d6358c2f68394866b25fc0eb43339682314462f81f116850b5e2a2835e858f3324670840919a9075e29a82d70a0e140c284854509e218042fd85250bfe14dc2ce8aa30ee6075c4948653058e28b20ebc7730c02151428485030a0e0b5c29a8aa306660c2c0eb4333926e0b046878d29198215642ad833283af1dcc29a85250bf618042a285090a06141c16b8aa309e20b346878d2d1a52330419185c30ab2155c0d783350d023864316868519d2075c2908429127d1a167d6868b1e5a2fd468b82390d0a34aa290c1f10a422df41ca8d168ee714d42ff85250bf618042a285090a06141c16b85370b3a2a8c2f38a470ee625641668d231a5226cc2ac8aef12c62b723b9c54505ae0c2c551459d95460994278859d0ca61dcc3f182d30f5a179c18587cc8fc724dc2f3830b12b11dce16382c90ee5194e6878d29198215642ad80351ebd167614b80e91e7e3f3c182859d0ca61f8c2ad895d103e20e412c8fc892bb063c32786a106162b7c439893f927e17b42f38af2927f29f42f28a8290e7114c25e47e38c3a257436e88510c6e063a329ca7f15d609644ae8fc90ab626d22cec59d0bda29ea2cec7e30bce12b441c86290aea063c32986570c6a1b7c2ce8f9907aa423453c47e389b217e412c8fc9061626e4577855b12b914d616b85430a8a1f8c29a895715560b1c54085e70ef70c2c57b45358a0e32143f186010a1217ec2a285070ef621cc29a837b06d20e0c204893f172a2d7c51981ef0bda1a2c5b6493f927e017c0308cef03de333249fc66301b235523bac49f165914d63ba85fb0c0214242ff85250a8a1f8c439893f0bda096414985351aba3bc44afc36701b235b249fccd51de207bc7ef8cf890e7150c4b647b59aba110c3458c4b053e33e23bdc7750a0e150c28485fb0bfe1dec1bd836907061ed44b88fcf10e51ed62ff86010a8a14242a1850705ae1dd43f18a35058e24fc54c8fcf0f6924fe2fd86010a8a14243ba85ed04b20a4c29a8d5701b22e5a3bdc5ff0c02151428485430a0e0b5c3ba87e3146a1dec7e78971058e2a642f3830b16511dee2ff85fb0c02151428485430a06141c16b87750fc628d4278877b0f6a17b412c8fc9127e0b4c3c58bcb1afa084477880d317b924fe48e8d7d0abe257a3bdc2c705921dea3dac93f05a61ed251ac94d158e3f3c74387c100e20b2c53a85ed159a11745d1808100ba017c7fb47e392fe17ec30085070bfe15142a182d71a462aac3f18aed13673f6c696497f8c02151428385ff164921ce3bd908f08ca25da3f1c5ff0a0e1dd474386010a123f3c2a285431a46343c43983050fc524ce6d5818e8fc71f8c54085ed15e121ce1b483831a2e2df403080808fc70c2c3f185e7150211743da47e395ee11743f747758a860b5c3ba8a4312661f8c1638a350bce0c2c53447e38bfe17ec28387e30932150c2a28775149618042818d231a1e0dec1c18d291a3a29945be80d514aa214e25183d08fc7150c3ba893305ae290c2ff86010a8a1424281850714c2214c3f18fdb1a451f8e5308a4b058e28d42f68a6308aa35144398c270fc5214e2a185450eea292c49982d7148617fc2fd8853058e28d42f68bcd14c5214e2a185450eea25fc52547758bfe17ec30085450a12150c281850705ae1dd44ab8aab059a214c57685c51a59214e1668d2d09320b346918ad116ca347c429830b198d214e21180e91366116c3e5810510a63d240c74b65859a34a24d9d08b15e91dd62ff85fb0c02150c281850705ae1dd45b28cc31366180428485070bfe1514568852516e217fc2a182d7058609a453a85ed17952b466878269199126ce4d982c314ea17b45668d8108b2422c56849b38932348c4d98d0d156a0e0c25183c916f603541e84cc38bfe18042a2850716ca0b34592cd230a4a2c925b2c5ff0a0e18042a2854305ae14944a68b651a0a24fc1608cc29a0b17fc30085450a0e14942f68bcb04d2330e6918b25964a343a5e5c5070a123354664908707060e545b04b658a860b5c4a6897f058224fc2f3830b12f525fe28386010bf62d923bac5ff0bf618042a1850705ae1dd44a689710b8a25fc49f82c116cb34342ff86011a460da41c18b6492ff17b45e689728eeb17fc2fd86010a8a150c28382d70a4a25fc5e58ac70b8a1dd41618a750bda2b345e6c4551b011dd66918369070634540948774979717fc2fd86010a86141c16b854512fe14941668b719a462c961b4838316492d962fd86010a8a149468a812916f52c965be81291a2d25fe4bf8ac7059a343a532c3bd16fa347406a8bcc9367349c6908d0d06f60e0c1de8d1b16f603545e5497f8b8a35146868455059a0b0c56685ed14e91f8e530833114a914d617784430a6a0ad23bacb7108122dea347c49d083919d60f78b6485af0b5c28385030a8614242a286010a4a17fc4bf87750d1e101c33a87e31dd226cc53284631a0929966918cd503de33e402f89d3849237ea4d9c24f01b201dc12480d31d060f344df845f1a4633540f78cf88fc717fc30085450a12150c281850705ae25fc3ba868f0cea036412789b70abe26cc56d46759de2093c33a8ee9137e117c6b54675849e3bc42038dc30cea1f8c57a89d308c634140c48f250886299466181bd16c11f8e22f88531e4a40f4525468f8eea25fc16b85070a06150c28485450c02)))) (q (q (ReplayFast.packedGroup 6 0x101c1fe86a106be121c25e81170e5e1b9c7c680ef0cae1b7c30e85551d161c4c2ad81dd006a073c601435f89060cb61ea8329064e0e842a3840d07aa110c1af832d071f127c1e4432d831a0084008832d022e13a426d83270ad20e3c39987450dd2102c70b438f831a0084008832d022e0c9c21e86570dbe3e6439586e301de301c1c78c08887b064404784fb1f1a10f437144fb887a1caa1afc3d509d2138c26d8021003200442768327003e1d24373835f0ad21cb4205909086bf13a427184db09da0c9c1af87431f1a195c36f861d1b3e1554745871288870f54193832900fe0e8a21ec40b064e10f41ddc3bb190110f61938bb4881b0f54193832907461034350864f0cb210ac21c81910c3a023c2aa83cd0e563e3403f86e28873193c32c8fd7032110361ea832706520e84206873506be151c21bc72907b61cf2215c64f0cb23e7c0c7440d897a0f5419383290746118403f86e488170ee41db8392881336cc30e43fd8c9e19640c7840d0c350cb6193832d093a0ff420f85bf01d23ef21fec327065a1a3a1f1c4c3098a369a1e4c32b064e3d641e58555072b023c1c9cfcb0c390e3e204840b1f790d861938c8486bf0cac193832d094610741e483cb0b7e15540478b6886a333dc6bd8bf904621c7219bc0f101da205219ac92f101a03bc3b7432587b62b5a191c48108450b5e1eb83dd15fd0b5616e8dee858f25542e28928853f2b9c2bb8ae4853b148c75440058b8e1afc360862d0c860014049426b81ba05d40a6420b887a3ada101c5e9088907761db84fb0d220f8a02bc05706a1076e262843883b30f6c2ac8dce83af0bec0cb403384d600ca0e1cfd503fe07e462741af81de0ff47c641658ab6373a0acc1d70a4a15220a7c0ef031e371c439405f895e06a2017c2fd0406081c2c3402980be05645cb400f86ca01842fd85250bfe152401480110012003c0178047007a053c80e8dfb03d6057428085a90b46082c748855320ea37f20a7c5ff00da00a40178047007a17ec30080490012149402c8393029e0a5c1b2815d069e110c1b081870bda1dbc3b8909b0f6a0e245d7826916c105760ae81651aba0dcc6b6416586ee0e246ab415d97462e741b78b96829f053c5d18163167501667f581f5167d00be01480090a4a0d942ff802f1bc206bc6ab8d3906f63572017c0610a4a0d946e4402980c214941b285490bfe00bc01485ad00b1056669c83831ab9016602c8b8b17460dec5ce405980b20e241c18d3e80b335141bf8d6c805317fc29285fb00c201b401781c306ca15241a58349094601645d18d811aba0e3c2218cf9189607d40ac829f0b5605741ea81dd03b23354014843680b30d9403085ff0a4a01b401781c300b20e240b2815d80c20d2c1a484a30a4a152403686010bf60e4c2d58d571aee0774221838f03b23124679908118aa07d421b405980c20d2c1a484a30a4a152403685fb175e2e5c1c7844316de2cf40ae8059053e0e4c33985a503ba2eb40ec851d16c209a40f782d50cca076a0e1c3650a92017c1a481c306de0ddc1c98b9c83872e8c1b983eb1ad9017e02f8ba306da351202fc36906ee2e2a017c5ff005e017c64f8369190906be0d78d4506ce35b20d7c34f06de06ba094c0a90799017e292836502523242017c0610a4a0d942a4834b0692128c0e180d307d6094c01785ab03b900be2fd8d6700c214942a4834907d60d2c193806d1d620a7401781ef00be33c2017c26909fe2f5c01784a3080e3a5432f865d0b8e16c41638fcf0102005c7118563075a0f3a163c6ff121e158c1088d62853b3dec66741c383860a741b7833719310a762ff8c9e83870d940308349076614942a4858f00da17ec2ff829d1b022f7415085ab1afe35f42a584f9058e158435a8631038633541298eb0838700bc13481c2858f083c1088eb119a90a761b2836f00c20d24292854907d6326202fc05f049a3a0a0eec0610a4a0f3c76d8663075a177c71141d984461b42020c223008101b63008c7680c3141c0eb802b00c201b40ec80d9035d07661bd81b186de34e20d7cd3f06d2355a036c52500561514094406180560b5c03085ff1ab901862ff850703ae00ac4af8d448057141c2ff806d1a8a17fc0368ba30bfe18042a281d700da348c03085090bf600ac1b68cd51b7e360421b829d0f6901b603081d70a6a141c28185090a8a13c430085fb00da2eac1c18d4a80db01b41bb83831a1e059469c8d4f1992110c0148c41086e0a7414f868b19d901b62ad855916c22ebc5c584091c2a00d4495406183ae141c28485450c0214942ff833500c2334c778838306d228cc5b085ed03de3fac5cb806d03d501862ff85fb0a06141c0308d4506460cd429a850909e2149466a8d811afa06bc0f7803504d215642ab855b19f2070c7308fdf0cb619846bf85ed1bca0e540ee8d5d0b82146c3164061866a14d4283850909e218042fd852506be156c0308d4f19922b440f78ced046e034c73082b31fbe2fdc5e98d4d188217b4029802f072a070c69c865b0856146c70c832480c314d41af855b0ab20cd40eb85070a12151427886010bf614942ff837b06d2427429085ed1fbe26544d88cb90886018406a81d90d660b1c5e28bf3186e016466f8031053e08c428e81dd1b5a06c2290c36909e20e545e586d51acd0d7e0eb85070a06142430085251a96) (q (ReplayFast.packedGroup 6 0xcdc19a40539586014a000c64500021a220d8c00d1c91046e16b832515b5033e1d983d7064a2b92029cac51596115c3df403585b63a32012c0c11ea500862598660803f12b43114007800e0a8c1858740800f1c94127800680330b646f6400784aa00d40298739000e1bcc37680cf07aa0592008c2d91d19001e12a8dc3085a0a8c27484db0ad606c400380cf00420064008801f01b2092406b81cf004a07a40eb8ed705ce046a0d8c0cf094a3b1a08bc4fd18b901665df8c5b0422329a003c2a3000d009638483150df9001e00c80210022007c12481e9019e036426d81cf05d6001c75a8f2b05de0adc329805900da2d52003c0cf01b2095406b80190042004400f824903d2045c17580d109b6073c27184ed000e06c40128f4f0bf218341ce860e804b008400c80251fe106c627484db0ad600440e78dc3085a3b5c382402589d2136c2b58011039e0084193811d0ca612044b1842d2125001e00384e909b613b42b585d30902196c0d8842d17f636246808be31dae00945d5411785d6004426d81cf1e320ccc32940cf822e0cac067411789d2136c12a856d022e197215acb9d03e233ca08bc0530e72095421b40558c661872029c02109da014c17382e104c60c7412485c680a70c8408b84850906014c250849f093a13a427184db00420064008801f056a0c7c17c8571039e3b3412a81e90a9210b45aa8054856b0c8424184e309b60ad412a8548856b0c842428471004200640a4843d000e381c27184ed0c1a17e418f82ef13a60ad221ec117093a136c2768f250ba50ff61b8838b16fd045e1fe83f30b060c8401080191f06133425586f10dee121423d811702921b942d885df0e690ff619083fd0986369a1fec3210906160c27184db087a15241fe411786420084008848508f6045a2c1c2fb1dba170a194c3f701e2421202ac011003e02cc26d81cf06520c9c38086eb0e0e1bec2dc809117be2f445e1805517a9001e2c1800704aa0c2c392466597660ee45ff465f9716197c5cb4661818206aa003c583000e1d022a9c3b9076e2ef2195c32b064e154a27bc4f718b9197e1b58ba68cbb10b464a465b86560c9c4294653806a1baa318cc7b20e632522c1c4e909c60a8c2c14553894e154a1fec3fd06520c9c316cc7b190e0dac64945df81de2ff22e3c4e9003e0bd412781b68b8713a401084ed003e0bec124831f049e0b9c2e0c1b720ad12ee25d90288547001c15184e909c6110e73b84431c210a8e00384e909c61bdc18785c10b0e0a8a2e0c6f704920c24392459d86f22e021f1c5ff1efd0a8e720871e82df3e34077816e800f16741518327190a1c9c1f180068b3b3cf401080190b823c7c0a6859d03521bda2cec3090b3917062ce84b506121bda2d8c737024a1b922d4ccb30d41168e6e38f8c8b3b095439245698ba212047cb4561a0523bdc20945358a6a342c5bb455381520f2a284c2f70a11152e2538f308a6f09647c3453596e60de41c28d068a430db45a6451d80fe062a284c25905b20a52281c25905b20ad2003c3291922001c1b58ca489fb2d4c0f88c6a89f7169c70844798d4219647854475859a0c6a221c0c10b0d10f601a86ee8873174c30a442d885a1ccc2af8718885b15642ad870c8643133c1f7872703630c8406c81b086a3128426541b186a206c4194836906f6321a0d8c329064e0d440d88c7a86a30c84194832706a210b46988d5901b20df46a843518022136c1a881cf06ca138c129854886a30ca46448321064e0d44216c0d908590d461b284e309b615241a882530e210d461b284db09c6152419080d9064200641938439049a033406985a50b5637cc21e821106a110f65ec8367179d10e619483270ce23152216c42d1a760dac6b4442d86e20d9c6a0442b8c023dfa206d06b06ee0e341c18d32881712c424d436186d20dd45c2432186420d841bb8369064e2d12204c38117210d86190836106520c9c1c18c7886c30ca45a3432186520c9c63e8c8906da2d2a151c329064e151c243807f074d033e01a86f080a700640088080806b014c193832918f200d4204800718fe0de45a280d918f5014e01a805306d610240038ca480a70ca46484007865232441b0836509c6136c190801900220db41b48c99193e2d4c00786050c1232bc6568c7709fa16cc14e8f61010239346558ca9019e054c61a8bef00a60a8c216800688130f8c01a43fd86520c9c1fe8c7906e231fa1fec36706fa322a1f1c329064e32141b38c90879303bc60443a1870a3fe21c7c37b06d22e321afc409031d06367188f5c806b063439c803506be0f8c64c435f8e4e0cb61f784ce831b00d425f832d031a0d8419386a10c9e19641fe818f0322186c30e80e9011e16fc2aa90170e690cb61b0832d0d42193c32c8191077a1872196c035097d063601a84bf06c21c9c19386a107fa1cac23e842a806b1c9c1968035031a114423a8483090e11f43a386e70e860fdc0eecf8d01de194434a8410831b0cb4228818d0872386a0c6c32d08a2386c1ea83270c9e064404786590c3a15541e6832d071e3e3424386e2806b1c9c196840b07aa00d40ee818d06be1a8432c861d064e193c0c8808f0aaa0f341c7c47d0e550d7e22884bc83bb0cb41ea8479071e1caa0c6c7430e5e128c1e4403588161c9c196845107aa063427484e309b6008400884ed064e) (ReplayFast.packedGroup 6 0xfa47154711875a031a387ce771d561c42382c0b9021e152a381c21100460d0c20f46f986b6378c37bc4d500120d2237ac5c51c41111e72284470bd20a6a2face510a3e3ea470143c187820d1a2f7c2591fb10e5619c85ef0b7e17d424c8555072a383a35bc4af09421332357c07f03051a2617b863a855b0ab411c862a8d0b1a146a4836d1ac11a161c283791a7117be2518fbd0c3603a436e8fe71cc916f678586dd0cee1bea2d8cc6d18e60dac63744f385ae39ec04643bb87761ce2013c4f3004d163625784370351160625087008ad71c64357456381a61496104808c8a030b0c78b44fd89fa14043a780f30f8d140607680f110a113f641a87a301de29221cfc52500c20e7a0e0c26d0d6e070200bc0170e3d13be00b85bc89db005c34244eb802e1a22274c0170b61139600b85ee810b005c04242d7802e0b5a17cc01705f1001e00b80068677005c19d44e3802e160226dc0170ac510f600b8500886f005c27e442d802e13ba20bc01709d90f8600b84e8878f005c27140c3802e030a1cec017078d0cd600b84da8583005c21e428f802e10da118c017051d084600b842c83df005c20b410f802e043a04bc017012d06d600b83e08367005c1ce40c7802e0cd2011c0170045016624781a8803b17947d040178e0607bc129870f03de15ac00b82110e6608440f7824d09d613940668e770b1a1bd200bc21103de093400b801d018e1bdc5f581b50df2034c37b81ef03660b042d2823100b106d637b8211036a319a37cc6f703de093400b801d018e08440da8c67042207bc37c85a50e0a07c4597823117511c160da81b3196e2fc41188cda8df306d40d984dc8def07bc2b5c5ab0e690b0610882c089bb122c0f9c1f319f607c45d241f383fe07cc5b542c1836a06cc65e421183de084416085a50e690b060f782530366337c39780d30e0a2f92108c727019a0b04069855503de094c0d984dd1762084438744dd83de094c0da82310e561c3a160c1b5036632e45f9823183de093411842b585fe17720f7c4eb09ca13740da81b30582092412785870e7607bc38181c30e5e15ac2a487330dee164c1f282b518a907be39d84eb09ca0b041248587049e1374066856b0dea07bc37c46f5836a36245fd82311a0107be16081b5036636bc18e8c7718ba07bc635421197f608445f942c18e460b0418486f485830b0439e473f8476095a39ec73f06161c8a39cc55317691cde0488fbb1eb90eee318855307751cd60da81b318ba32940f98c6a8e6706d40d98d0119ba07c45d5473183de33f2397c1b50366340c66f81f117591cb6704855f1dbd1cae1088bc68e533b8c78546f98ab61be2393c1b50366045a38fc5010e3d0116368804508451c967b1886e8e3f12940878d908e3b07140dc471b890e062a1e0c0091bc5021e04383c11c05003e307800f0c291c66006800902990a9e15582a701cd1c263848ed88e2f15ec72045c987d604a2276c2dd09d910be229842e823711ec2e440cf819e046a1b0c37706c10e861be83a0884f0b8c21345f3801a17ca29bc2dd0a6d147e7f9851e85332d9c14c4713844a41ba388c4b519691c361748ee48b7b12c42f7862684c309842de46859ca21a1473b45699f9e1b442b444438612394a160c4eb09ca110a139c2c104e51c2e16e82928e13193c35086808e0f366c6cf470584221c3a380c3f31cb51bfe2568f3488df11bc26746fd8c063dfa37dc4610979048e0918c348def1bdc38b85590e1515ce1f785728def157c2ad87308de730546148269182108a61fb8228879311841e446f19f3a1b6a377c49f1dcd070e0e18fd518ca07c462b46e798ba31dc13386e68ddb036478946eb8582409a374c6590c9e40bc8168cc08dcf09a47de44c7893a11ec26346e58dca1b9c60e837f182d1b9e1b6837318311b9659a8b3306ce2cda213c13b084d1b8e241832c8daf12c481b46d588e23bd2118c2310e351b363ef83db0f9d1b060928972871f103483e838f0d7f0d845bf46b58ad2376c7e7468980260024344429584b20b6c14a46a5895e171a348c30b060e2a8411d89f28d1f03040d24689895e13bc05e81a68d0b02e4003408585f6128475c8085033517ce00d80150b0517be2f985ef06691a0622d84bc810b017c0428e328ce3193c32c8f7c8cbb108471d841c8cb7128459646538c9e19640c78da30c3515862508efc845303cc2b0421f843e08a417a4645895a16222f8c5ed02763fea042c085007e001a287c6d10a1e0f322efc6d1202d173e2f38eac8b9b019c6f1442f87ee10ba2e4c4ab07f6080a2e3c49f07d213322e1cecb08f61a922d8c12d026e0be2003c0071b25160e0038fa28373001c0dc4581800e41722b8c0071f6115b600390648ac7001c7004501800e172227ec007201513be00386d689db001c2e744e9800e1602271c0070b99030e00380c2878f001c1e344db800e17c221ec0071f1d10de0038500851f001c147442d800e375220bc0070ac5043e003810e812f001c04b43e1800e3c1a1cec007082d0cde0038e26866b001c2774023800e008a02bc37107c2015a195c3f721090c9e01e8346864b0c944c8898c864b157c2ad8a5486432c5c50b857716290a7e14f8a04832702440c9431f85e60bc4148402b8a4a00ac2a442f9800e026474442d7800e028436642a3985a2d0c0aa8c0483d3))) (q (ReplayFast.packedGroup 6 0x2c741ed8f371399219e22d9032908f211c524840314ae2aec22d84b90d42196418a89f9048e2d7a423c8471e3a2dfa423ca49108e27f4560845b097a1a84327904d10ce3d7412789d693fb211c52489fd08b612f43508659167927f64fe8b7f84922df618a8b7b862227aa4fec9fd08b62dde25e904d0d4127f642f845b097a1a843278f5d2082272a423c403162e29242018b77159a211c2d48315134a091c4fe4b7788060c541248a1696eb049c61a4b739c12271a5b8c3111079292620182551576116c25e86a10cb229225b7c31114dd0ae630982b9056e14fc3d94b2386160c145464ac3860a0c2446044b3861e29b2201c40315862c8c25980c11fea0c145424ac3964612cc5614b23964612cc5574b6d9db228e25b4cdc51b3d20ee5178ed910752d0e3ff8ed91161243e48788208abb157439b468985921c1a281c2c502d508f6344823d0a0512ce5a184b30cc2100a5b3c55f11212d962ac89ca96bf38244d04b4388062d0c5af824d167d2d861ed84c096bf1a8432c8f990d4219645a184031c1209341238890817f02ec05f802296870c245a18b2303b22afa5a3c659157e367c4d04b43849a100a5a0c5bd15712cfe7c888f6967b3e6455f4b35861623e2598c30f14dd2c8e124840295ef0f6c79b4adb88be1ca2152c2cb0549243e76c898c8807243c2018ada921f100c506840315ee243c3108fd093b7276c76c882895b73cf458044038806083c57b856f1459100e57b8adb07b6100c12789ca95d738b40cb4adb95b62c8c598889e95b72c8c56d8f3d15d62cc675080d119312cbe18a88f895d712fc3508659062a2baa592ce0911212c8e20184bf0d4219641898f3d049e0c5c704898895b72b6c1f88c98960b1d5c232889a91cb1dac23288e495b72b6c57bc25508052bce70489ca95d73e644864ae58d4219647cc896c95bb07a46074adb896e2b461fa8c988e7b21047ae899a81370cdc04d456b89461cf2144c1770ad509f6144827c8bc30bf42f0432988ae0ca24bfc30912fd170e24e85c283d3054c0f44acb860e0c144f44a4b860e292a453c3070612229a348c3050d212b0e18488e695430c1c44f4a83860e2852540c307105529f6183879694f32abc1eb8aa294d3233c532c31313f129267048a4894c30f6c55f4a57957e0f6c55747a186161e82525c30911530c2c4544a4984a6268251ac7b906121d8a519c7fb1db222b2516c55f1951100e2018f3d12e527ce1858860880727e479e8315158108c6259840313e6028404a8735046127ce259840313a61cd40d549d385fe04340cb49b98ab2275a4d9c577157d26c601e834c932b123c6ee473189623f4a224cb0514ae16f43eb416382c6112233acc550cea2dd40f88ce28ceb07ec33a463999a218e40fb8fe88c731cc466c41639d2e11120b0c16116622d0c0b18b4a8b6b13842a444398b6a10e2030c3a9074601841a6409b8046026c04641d19fda074471f44bb88be12ea2f4c0ed209d0d661c68381170109be13786390d510d3e1a783a286ab212c5638f8d0f81080e248848f0bd2080c305835506b2198a2d1c5a30df5264612c82dd1dd90a661a2851105311a761fd844500d61a724bfc30b060a23224b9c30b12c70c1c50e495f860a0c1c4f5495d8892111409c86b28d0b40bc3504447826a12cc2234591867e0e9a290cd6f0b2235ca1d8c3b106d614821d8cc8b070a2d1a04fc685013e008a045c54f01160ec249fc4d70c4e3dc431442bd84820af22f7c2dd0bdd24be7498efb1c85178617985e0857b096415e4685925e008a2cecf450742167469745458a821514063465f8d0a197a497c3371995243e2bb8afe806b04ec01a40ad8272243a04dc09b015924ae35086591e162ae2494c3d70b35243e097802290a71fa42308b22815b02b4011458384123c342c1439f8c1e18541cf802a90a3183c00781590c2920d62aa8fcc903f0c2447940c3860e030a40ac3011c9d139e71b8da084c7139c131480d897e371470447e388fe0e523e6c21b04420bd2273c4e109ce161c7d040e781ce008a3dac30b0612241a202c405069518c610284368c330c2418388a287770eec31845f38b8a18620adc15b1869030e18289ee813b3d1c17f825905ba3c1478685f309b6030c04e457d8afa39045484561872a2a9a20ac25900c903862428efc80331a346e084a1095a381c7568e5b0ac2021c20a80e1093500460088d110031101600684048f5b0ba47e247a388a20e52022c1cb1d4a01122d4c5a91f211dbe19e8f548a63128c17c83431cc91396298876e889f139422741c983923f0a3b9c5d120191dc62e885088edf37441b180671bbd1d3e21e860d0a8638a4063429581d216fc14a474987ca3cca3a3c43703491d162598231846206b23a1cb5504a61b4239ec33907ca12641e547059b1a3cec17780a1012a1cf2253c54b094e02bc07a870488d30c04775444f89620fec1188fa1035a415422784691d55100e201813f01f639a23a0c12d026e0b5a39ecfc10e6a10b40d2473b8e6a0692382c735034a06ac098870508591cd605e87348e733d4c39587358172008a399c42d1ca11cbe39584a5034a06ac09e849705ae13cc391472b817a3d32393c4c31ced1c8e0878e568e0b125c27944c3817a1c120b9ced102e50a960ea82a4882b130c2508e6b1b82381c04384148e3f) (q (ReplayFast.packedGroup 6 0xc5c3ae8ecd062a1e42016c4b50be90016016824b04a201b420180b3000a048c075c4b501fe39447f98e771f521c642b680891c21001613e80b3049601b409181b3024e1a0435086590c9e1a7c337802d04ca0944036830510861c840a78191031e187430d80eb09f2070455a82a50ab6155c12389f7000a250a0e0cf85061a27da0d9c06d049602cc13e86810d5219f4536831b05a624e2091cac3058102ce768802d84a2048c25a802d0cc2092c128806d02e62b2c557402d84a2048c125806d080606cc22d86810d3e1a8434c864f005a0cd4182883a805b12d4330862706a639dc7288ff30baa093c64f80b902421c641358da50862072c1f186030bfa02cc60783f918ba18e46568bc1005a13fc0e041b3880601b4125812304a2215452880ed1cee394460787190365048e1258403029601b40918c35024e049446042c189662332091ca89024623aa13cce510e5639dc09e82d713a61cd2125c2511fba100c036824b04f22bec78e86810d42196416c8d9f058223344438307048e2272160c06d06122aba13cc25100da09542f385b70582227418388cc84970944036824b04f2210c1848fdd0ffd0a9655a8d9f133d09e61288fdd080601b41258afb0d021a843278ed90cb20a9430e827905b2156c4c882fd110e0c244cf42d991da0c2455a427984a2100c13c42c186120c4c4fb42a594720c245a1402f8bce3e847f2852f04b200ba125c2511fba100c0368afb0d021a8432c82a505b2096412582c10ffe367c1898821048a20a2160c25905b20bdc3408eed0d41092e17b86810d423bb442b87ff04960c4c41442a5880601b41288afb0d021a8432c864f16860c4c4ed824b054a367c122890e854b0a9476c8a54854b3c5442b425180da09445804005854a175c2ec800484fb01b42018afa84a301b4128840315f609f403686810d4219641da83151b3e0c2c4cf824713ed09f6201806d04a22bec34083110d4219641608f1d080601b41288afb0d020c44350827d08920c2c53644498cb2193c1da83151b3e0c2c19a89f71b3a267a1dac30b156909f6201806d04a22bec34083110d42196413e82c19516367c18a8997048a27a213ec06d04a2100c57d86810d421964327827d062a367c8208249130109f642b85a31db2063c5818a5501d21dc2128c2c100da100c12883b5160e1a0435086590612186c18288ef0b7e2a3422482ff05ba0964782901b052609f41838583142511260368305151a0b040878448876b0c2c128c06d04a2095455b42518582094403683b484a301b4188825114723c7451742518622123453682fb04a2416449c9053132d123678e8aae85830b040368403091a1a04354867d06160c6c1698964891b0c2c58342c180da0b041daced1155d0b0616086810d42193c0368255066b2db442142c1880601b412a8ab08573013431e42a79c823f9454e8536851f0bdc76e4279896e071a102c5e71dba0b8480441e3824e049445e41c784b2179c720858b05ba16dc2bc857b0e9e122415c410f8e561cbc05c82c10e46043c17780a105ae10dc34b419f8b8a3d020b5c64d0ca20ed424640c385fa0b7412c8f0520360a4c1038fc904fa0a3c318406d8806211c03681c7018605ac0cf86810d4219647cc8af282d7100c423806d038e030c0b586810d4219641848f9911ed05ae0b580c383c63f747c280c30d021a8432c83051c1226620f1c1e30d021a8432c83091c1222220f1c3050afa18620cfc4b50cc2067a07fc301014e03fa0e3c06d0806071c129845b097a1aa433e8f9315c9071e123819f860e285a0b6c2a705ad01b60cf806d02da116c52484bc833f100c0368abb02db09542b7816d04aa3e9c22d84bd0d421964579416d880609540b5cb7f16e61a8207fce511cee1c640d9819680db03fc0cf8ed105fa211c20181c704a6078c22d84bd0d421a8c32c864b040a049c7288fa90e32091c1a98335059605b40b5806f01d201b413c831f84360c7a13cc4b51fe615c2036c2791efe01b40e143359f322532102cf9914e9078e0ec8acc838f100c123814b15762dd4102419f81fe211c201824f038e2aec0f18247033d08164f283131179067e4bd80a708b612f4351864b06020ca430b84a5033e03a453781270a05078e05383011ca2418c38c8aea838f091c55d845b097a1a8432781c714763b641868826838f28ac76c883681ff091c4b180ff108e0bf412c82f5040a071c16e85371fca0a443d981e309b5071e05382fd04b20bd41028207038e0cd416e8e8d1bda1ecc0f1852f09b63edc31540ff849e258c2018abb01fe211a30bc8d1062627ea07fc25308b612f435086590c9e096417e8a010c76276410280ff06aa156430b85bf0e1503fe12c80ff05ba0a42500cf9914020c4c46b40ff822603fc21b87351bbd276617e863b040a096410381c7038a0cd421b8fa1057a377a4b1c247108e258c2f38c711d79258e423896320823f7422d84bd0d42193c519897b06263b6441349638806258a4bdc8ad062627624b1d0411575211e201884716be2c5c22d84bd0d5219f44b1824d06360b4c4bd4b81860a210239ec64f060a1cf25b9c65916e52dfe7c88b148c6318c47464b5f8616211a59ec1bd04292926350865916bd0ed634a83b493fb04940b6497b83b225ea4ebc0691be5211e52488471582100c1278b1708b6) (ReplayFast.packedGroup 6 0x12cc0a9873b1a520bb40f98cdd037a29041858a6683e72f24761867f185636145d5815503f231341558d00836f3b0c33f8ebb1b062ea40fc8cfe822b25ac52d825304aa0934005857b134e06f44d3872d1565038e1ac878e80a300340048150801706dc028805700163944071824f047615bc4df8e7712d6045476182371dad04560b680a30f6613540e640e380a2038c7288115048e12d432487b30d2e3dfc0288057036e394415887cd0665038e0288057001604541238697036e3944071814103e607b434d8fa083e701447288057001606dc2598115048e1a5c0718141028a1cec0f28b551d0a1f341588fa11cf214d41d28ae281c7091c02b8e5106a62d543e680e30562098a0dbc05100ae002c0db824f0966054c7ee82ec836f01440db811483cb034473b41b79ca20c7473b8f7f1c220656044893c822b014402b800b0e7d015e0668e768017014481581d11efe13ec126825504a619bc7288057056607940ca82b1056612d43a18b55039a072c5e484d7001606dc17a83031cae0d8c1d28115071e14d421f89311b2a12220f2c16d0d2d07462d08e1080af01447288f7f056613ec126825504a60abc30182ed1e7a384430085e3026237442d083a900ae04541c786cf0386065648d855f12c104564da855f15b1015e4b584dd0e9e1b3c1ac8a09061a29fa028c051049e25ac02b867f0e5d015e028824f022a3b0c02b82550ade26fc1248ed70a52079c3d9820482db1c6c0b681f704022daa0b6ccfb03ea2e92051c0a302da07ec0fe8ba482db2de40ff8d24822b015c0288255049e26fc2b7824912d6240c05181cd09aa135c2c386250bce0742051ccbf19ae08045ae405780a2095412789bf0ade240c02b8ec318b1015e028824f04920954481896b063a26fc2b7861900ae028c26e81cd0396135426b800b0b0e06dc15486248147176c34986250aa21b0a02bcfe103e6122c0e681cb09b2135c005800d0b81014602884b303ca034c047873b00ae028c123856f137e065463a89bf0ade1cec0a982ed0c0e18043048f1f1c82383463884950a4615fc1308545018e1d042838071083a1e0c5d040a383ca015c020805109661cec0a980d304ae1a5c05382270146087408b8df30a52005403481e7022a1a4c151405780a212cc39d815303ca034c0478057048e15bc4df8e3d032a070c63a816d05d906564df891b12c225dc3788f9882db091c06482330472077c1568eb3092a0c0c0ca816c80af12cc0a980d304ae089c10e82230d2e070c71f869305d9014602881e504a638f412680d301ae015c2d585a50a8e14fc72086470d7e24c40f3835b12d61f5433a835b139216bc28185a680af01440f282531c7a034c7d9405183ca094c71e824d0b1e034c06b80c906f60bb472085a50b421bdc57e8df900a216bc5f58ca100ae32322d7c55f13910dee0f280d701a6094c1268e3d05c616ba1acc37b06b2092a1bdc37b070e0e245c245af8dfe16bc2d28ef90ded1bfe2d58ce503ce1bfa3eacb791a320dcc689471b9a4a2de40fc8ce683cb0794259873b0e362bf23c8cb9b19620dd45c6478fa0f62e623c1c46308ba2c7a3adc04706911d3e5d08d7903f233da28cc519111d1d064da8af50e0e2aa239dca5b059e2af239bce591b52174a0f2c1e504a63b0c39745a796ae0dcc65d41e5849a094c39b83f10b4e0364720864703c91cde12682530e6e072c33f862f80160024317473784a61cbe4818c5c8e43002c7b446f7838625aa0f2c6bf03ca1bfc36781cd0cbe13541ad41e59bf2079c0f286f70cbd16be2d786010c491c6e55e831b0cf219647cc8b188dff070c82588788d7f28241838aa88d2f252c18389248cdf032473b463b80d2062231ccf5119ea1cd202cc42d00b118c617180648c4f1b3c82f461f84be03e434b46198cfe317230bc2f90ad90b2e16581ae8bfb0f5406d45f587ca0cf41e5413b85c604ea2dbc5b71635176650c81d512d5175e23583fb0cb9175662d829d18ad16de2bb8a188b071b3c79083d08afb01fc1f280da8af70c1c1858a268adb0f341e78343075e008a2abd00d12b914de1858b1a8a5f115c0d7441585b61052223c4471ea114660de88788a0706f4529409b8e6a1cec098809a896712cc1238b08833304040cc44b389660c5450c44ff85c61d040c4413b827611dc0c444b389662af20c2c4811e7604143a08184896701b42598b1a89f3120428e44b3896608ec18488f4874f14641d344b386123a3c7cd88f4891b01dc011444984b24052081c07f090e040a21ac6b508631204174807f1b2d0fe66f68e8d153a18aa1dac07f0e350d4607b810700450cd62e290291b66187a16cc9a701222122135c55f0de23822016c5cf005901b6135825500d90b062578eca84d701b412987dd00da09ac3dc830b0dfe1f8207dc2ff072203ec152c2d7033909ae3e7806d0fba0fcc13586b704fa1dfc0c6874c84d709ac13e8a4b0f2109f618387b884d71f3c2c087850abe1cdc3a9424b9a7a35a41c18b9a8383021c3cb41b3a0da103435f40878aee1f82036c06d049e15bc04387d51da61e0a043c06d049e15bc7d38a2d0f15006675684ad1c0e12846e0801906a2396c0438434824711c4267406d8fba01b42e787b9060e0c2409183050f1d048e76683050eb500b67088f3d094200b207fc5e5003d01b63f0830b0f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x80462e8b5301a6143a227c81312ce3e343bb4143896e014c0a1830b10a5050e25b80530616113a09fc0c12006050c09f87450bc70be42ef42f385e60bc4284d0670e2908f616e825905ee395420b85092036384c11e81a48a830f743ef45038a823afc294824289f713ec3e1440b800a1b3425f86a10cb2140a1a0c3fb0946102c1d68340812f01ac04b45df8412332a2edc3fb2031136626c84d50bf114d676885348b9723fc6cf888a8b83114c3ec453f867600742bd853e8b5f2da425e45ab9e963d722bdc5450af5169e41f881d152a0b2c41c45a1862a1f822bdc33b003a15ea2c3c6bb1b3d15fe03c848c8af73cf459745618ac223e22b6c4ed100d15ae07483f088c3100c3b588090ad623942308773120115ae2d18901094615963388e1a89cf139c6cf45618aee23da2abc30915751546183833a8a8b0c4c19d4543860e233a29fc31311e514de22884b70f7a014c23285608a6b0cec18384a889db367c3f944b383b22aba254c01d06760c4c4674435862e2b02202c4b10bca1b5c3b983fb08d60fc434e84451bb2198c16a43cd800a1ef21e4c8f7067b0f7446e433b83722772165c45f03e506e6768801d0371081e2a382ac83e7367c1ee8ee283ab0d440c541b98372227a0e3ce0d038d0726185883283730c244fc41419152226200ec1411da200744ee4141803a05044fc41459d321d2a045ce51025612d47f98e7702e6382c175862909c6022c2548fee803b051425a801d1e3e0d4c0ea4145803a0c5452f40fd821e130c07e81a51fc6036a075c333005f3b0c7f6401d89660074172802e812f139473c8fa0805f12dc0178e511cee02e42168079038a04ac25a8ff3012e2d6c1a88f4f05d210d47e787ad1f7e17ac19e85cb080a0f0a017ce511cee02e421684b51fe60d440e48256803b12cc0a08ed10f720cec17e8ed11ca239dc05c84b51fe6007407581f3005e1c640dc82071f4900767688e51024208c42018145003a21145378ab9128a1184165433b9da21ee47688f3d01d607cc19d8aba873b38447bf90470a3d0cee3408b470d4107ce00284b51fe6394425b839d1fba38441f584d909aa135c2a1856506a61c6473c84ed0cde015c1e681f306761454029848916b2203c1e489468a470f74551428590962b340a78ac6803b12d400e85e5050914660c8861d011e20d2289c3dd02c9142e2298ab88a071f3c7048784871f2b1c1c78acc89f70c443d544b382820c547688ac0889f116c22987e48283050418389dc83a3152c276804703a217221a0c3430682113a245c25306070c0c0ca41d5946231ac0ea892c813711a475e881501ea124c04d43c788ca12f213cc0bd203d0506183814108060f1c25b8279086b10d402c84b51cee39447f980b902560d4401181c91c2212a472c808b1fdd0f1e20183c7091603ac002874c891709443cb43c7800a1e541e3818d04a61dfa1e3c1d90f3d05061838141082a09e425a8e771ca20d4c7f980b9085a0d4403c82e903160f8c7f6892284f310544fa4141860e050415a882a82830c1c2458141096a0f1c13c41418966174413c82dd0186050422884bd0d4213a632786590322063c04780e9052e18742aa85de8283174413c82dd0282003c1f2830b141512ce25984bd0d42193c0c781ad01de1e820d6c30b1445050627484bd0d42193c32c8191011e0af427d82bd094618742aa8f030c2e05040d644fb897a1a843278191011e196425180bd1dde15b2259c4b308b6118450f44e988a213a43cd839508b21e4a274c45108b611941ca8a0689671e64229879a891717bc4af4279860a27aa075c27901d50ffe1f28394850b1b143b9846b0d3a1acc14241c9873a0ba40e442bd827a0ffa0a2cff50e6217dc0a282bc887f216c229885880b3366478c80a1012a01621fcc639020e18e409a807903050f1e16e83c687e3174474d43c78bce0fe21c7c4a30ce10dee258846d0c8e17941e38556832b38447bf8e77032a3942158c3f10a25074e0c581d30c290ab61f88e728557128c38142a989d2187c17c42a387d64182073c07902fa039a11bce3d0b05002e52d896b046e002c12789c904c7367c0de855b1dbd09866f484d51b7908de00582551631089e09690388017002c55e421d8b8a17cc1fb84551e1d06de23e8339036e383a005c00b14b507de24082e3030d06de1d683cd0a1615aa005c00b03ee06dc05580b1043a0afc16682cf12621de47a98d95026602e405e80d1019a123c24b81890302084478183cb090e3d0a10ec1f7036e091c18d86790c9e089c18583070439089e76c885c843b3a3c3ce8f9b144d06de0fb81b7059a0b3c10e80c1206224c210ec2cf060e27c43ce8f9b0a6d06de0fb81b700160c6c33c86591e16087411384a718ee0bb40878b0e844f089c38389c8844f219482487eb004a1a4210ec307143107de0fb82471c4907de0db8309111e21e4484851908ea156c33d41b7957a06dc126857a836f25ac00581f7036e2af20fbc3eb04a6394402b8f7f03a240ac1598627038507ce1e68df106821c420dbc307049a229208acf031e3d002e4b581150016093c4e4400b822a002c0db824713aa0c2c4d341b7801615ec4ff831515a5045608a800b041e15bc4df81f3049206dc0fb89e1062a299a0fbc20f137e15bc0de8cdc836f07342c2903b036d07ce10789bf0ade) (q (ReplayFast.packedGroup 6 0x2c4a17ac16b10b108260b5802504920824564831114e10826182830b153505ae0b5801d207a08247a7885a841305ac00e81b988f221ca0b5c24903721a3c09581311e9e009406080b7041205ac59182f5060a2a4217ac8730d420c2c39e4209804e0be42be80db07aa12fc10486a10c9e0c2c1829029146d06e6124802503710bce1888a8e82d705ac7a78aba82d7009c51d80f307ee114c1798aaf134205ac76742f389721a8455789a10c9e3b3a075c2f31f3609241a98e511cee02e42168079004e0bac075896685e7394473b80b9085a01e47a78f9b04920d4c179802705d603ac4b442f38492007415ec0f304fd0a36099818900ca01e412f87388517097c39a428981e60caa142c30d107909fe229832a84df114c3944235903606f4405420996de009c522894f14ee2ab44d580f3037a0b0c137859a837321141858b8080f702941f2807b01b5053e23284590f7901f6083807d031502ee3508659062202ea081c2e90205009e7688265004e06e40a7801d0a85053e1328027062606e20a1c6a10cb2367c1878a74804f00042b48026819f1a8432c8b69164a23b2062c9b91385027616d844880eb23fc2298904809f033c5684027809e01d4013888880eb0c2402782491341013e126804f00ea009c25e86a10cb2367c47b4075849a013c25e86a10cb20c246cf8249157d013e03a8027009e027448082490616234204ec02700ea013c2298249013a1ed4469409d80020924013803512fe233a027c8f100020ba4228845308be23cc02788dc80eb09240a1800108a601d401a855680eb0c3c0a74061a0223f9201ac5ed0069013e03a85e50c8e03141f040338d1602740f54027800202dc2b482e90d1e04c433084970182009c0c5810706a2082404c808d049a09ec06b88510c1e0d8c0304027800202dc174868f004a03040a9848702ea082c5a98c91004e181402784f71949009e6078c77195a00cc0138caf0bfe329205bc68f0cc2125c06080790ac610b2027cbef045e0a2c13f86d105ea3a9c06d8bc1046a18141ae80831956197c05b8c908067303c63b8cad052e16cc02786d118d63214345803306da32420bcc1791ca109ee14686ca847b21cc1fb840e83fb052c61a400184ca14d41238000822f1d9422c875e80030d540008117000a09ec0fe8001022e09ec002823d03b20c243db423d800a07643b04117856a045a0a7c30914dd045e000827b022e053c0fec76906121f020a7c11704f6053c11e82bd06120a1456685d10d020c3c35081fd14e908f6000827b029e045c40388d7120a168c182868111fe231c14486a0829f045c13d814f047a0af6184884a847b10a418485a3158e0e3c2e8900d0d420f1c555414f800223da08bc11704f6000451a411784f6045c0a782bd0612168c11e89a513461a042e8830f0d4207f44c9423d9b3e059436e83d50cee1a0429b84bc829f000413d8117047a223444187f30d02053c18286a111162204144c5d103fb0b74274411784f6045c0fe8289057b0c24422428980020c242d18289135610144d142898b46367c36e8637031e03a41f88ab883fb0c5c08bc001022e07f420288011112367c36e88f10c6e3e3208bc00104f6045c18587fa822f000413d81170dba367c1858882822f000431b8677031e15ac08b427b84ca092429a423d9b3e059428986dd07aa19dc37d8681097a23ec40287a311c107f6000846082870c2455c41178df623c205dc7af1c121e0204cc20901760ebc04c808c82270f94707409d8a66112a044c0890ae100061328535048e099429a824d0816099429a809d0ba2044c00081e50cde384437e823504f6108c83a8e2f1be100061328535013a1744060848902260b742ed82bf04920bcc15e8289000214f40a181171bce1a3a0a1c14303fa1164287400184ca14d404e848902260b742e882f3057a0a241328535013a12242e882dd05e60af43058edb1b6e03041178bef194a327c6558c91047a2d4c28d837500010bce1328535013a12242e880c105ba176c15f824908a2182423e81fd0d1e393411e41fd83fa12f2089c2650a6a08ec08941cf9cfa1a82089c2650a6a02742e881130912073c42882bd89460ce48508499092a147a0e7c2650a6a02742e880c1022611f40e782f31d7e140c12181eb00d21a3a089c4a3057a0d0c0898425092a19820e7c09d08fa099429a8489018217442ed81cf1c9a1a3a0e7c2650a6a02742e880c10912176c23e860d09b210ec0e78297083238fc32f8142836741b40d9840d06c21022144c2890d1d176e251834302261c6480984248a1f25241858974857b030412c82bd1e1a178c011448988d6176c09f409d813a099429a824d048e102a227c0050f1a001440687d6813b02741aac265049a14d2141c3731ab108f65a98ca503f207fc6358c5d04660a0a0fec6a90cfa0c6c49a8311129d050e49b831112b1027613285350476099429a84b703fa09642f782dd1e1a027411e80c10d1e198409e848f092e0be40a185df193e10dc2fa8488813b096417f809d1caa105a0fec2650a6a12dc76881fd057e0ad40108143193e12f430484890d421aa465283e50c9e196433e8c9906360d542cb861c83fb0ad41328535048e31dc76882650a6a12dc34780210e32384c0a18c9f097a122435083e50c9e113c0fe8ca50a7a181414b41fd83fa) (ReplayFast.packedGroup 6 0x33c55c435591962a94187818514d50b36067828504ea009c704880d0dba0f5c33b8873147e2a9c03f854705621b3c8298948855701fc2a382b0850b09d40678a61101909c651d85c5128a29bc0de827084eb033c0578aae819f0c240678302820b1bd470440ad820a11b47498e570086025449780ad0d5d033e18482ab011609d4057824d019e2cfa13ac0af06a90616171818484e30b0c13840af859a26840a18f89059a022c2ee82f10a9603d407480af0152009c14283eb06f60a8c05f8a3b06c22ae42e28f0b0db219ac22181bd04e90d86829886e850b095c16681431f122ae42ee82f10a9603d405780a9017e15f41bd8aa307aa2b6c14242cd8612050c2ee82ef1f12022c01382cd10fe222c78583050dba220433b8e1f10e62232166c08b02863e242ee82f10a9603d407480af0152009c1b083eb06f60a8c05f8551059a17148298874859b36ec18382cc822b045445543618116050c7c485dd05e2152c07a80af01522a8404580bf0afa0dec1ea836111b9045630e855502290d861ab86dd0cee166c1b088fe859b0cec166886a86f7332c24680da86c7158444f4361844e21d21abc0271b3e186c2e585c511710aee25f828786261a843278286851b0f543f18522850f0cec81489fa844f14e42c34165825a187a0a1c22702ca050c53242278116233c0b2c14306120aaa0a1c24d051a2afc0a1828d044e0d820a1c28d157e0a344d08143051a0a1c1b0845102c9050e0a18357051a0aec2d78abe85770c4c4be4143851a050c55f423788a211641ff8aaa82870d841468143044f26842d48aae82870a344d0814306c20d5c1468287044e0d8c11b416587fe059211bcabb08a211641ff8aa2844f02642288237044e11641ff8317155908de15d81658a460592113c317159d050e1b0828d097a1a843278143044e26a47ae8ab4844f050c14685af03b2267a0a1c37b06c20d5c25e86a10c9e0a341438027044e26a40c8818f011e03a40a1422786f60d841ab84bd0d42193c1468287004e16bc0c8818f011e03a418782271325050e0a182278132179c1138079068608dc075437b851a0d5c1c784bd0d4219646cf837a871f0c5c56a437b862e26aa0c3c2e3026e061a1b0c28d10890d5e045828d119d0b5e1ee89ae851b0c2414642bb80fe0ce41f2900f07460d5c108428d851a0aae0458aa0851b0a34143808b0556201c15d845107fe238c22c890507f60dec59a42ab85ae0a1c14682ab06061144289836086c70fec1bd436181160ffc46e433d915e116445b428d867a0c24045828d06c222442d588ec86c3022c1b08b77110d0d86146855d06ab022c473433d86120a1c1aa808b067a201c1b188e2867b022c1b0833d05560d8e23f83fe86c31304350864f06aa022c1b1880711c6063c1b0819086c713045b4830286c303a4047847f0e910d56045835507ba23da1aac4c10d5219f41aa808b004e22e423a887a86ab144c181c08b11110a1e1438ab9050e2114013903d14750bd67678fb91e510bce013898e85bf093419d428786120a1a16bc08b05560aee47b88e70aba2222146c08b100e1ffc1468b60850f022c143808b055640f447842ab81162002154c87f116206343fb428d81161a8432c84ec850f009c4594285804e28f452182cb1315089e17182bb044e008a11fc33f084608de752804a83af3f346e941998946126c1d782aa81bf08fc06f8dd281d704241a18322811706647288e77017210b403c80eb026a1c1401384b703ae022c18141d78332394473b80b9085a01e425a8ff301d6084409582f90686012c10884e3050e0c8a0ccc285046e075c0cc80eb09020824146831513d50a9610489f4851b266c0c68a8c850b075c0758705090208245b88840846f00940eb8249152e0c2c53741d78622075c182819901d61c14430823704aa2c044e6809109ce2c7211bc30d1405075e188830504922b0209acf51017a02e4108813508da1abc0eb4209804a0b8c146419983320c5411b419981d6009c0cc820916f608de01380eb04122a5c186802701d6066450e4209894636547a9872b0266125c05c82a90c3e08dc011821100f2410a0ccc4a30cc21a3c05b80990332125c098812b085a05d417c83430b06012a0ebc3fb088d0666330868f01321254098812b055503ae0758209050a39440958e770e6a040425a8ff305ae075c0cc8307157106660758199142a0a1610480eb02e60a147a782a5142e0c1c55d42a584123944142801d02423c2c36986991f8e3e02142c23b041303ac142820905e50a1614280eb03323d3c25382a5138e007422989a104aa26ec4e583db0e510a960758f4f05be0a9418a8b1685bf0a1407582df08a6129c18a8ac11602095457b8b1c85bf03ac104819913d603ac0cc8311143906b618381ac850b0a1407542a583323d3c50b4285860e08240cc8b7b143908260cc8d950e560b8c247806505de097c15241998cc21a3c060848f092e04c409582d709e6066401141c9860e07220b5c475103103ae0b5820901d60a140b58ab904763e6c183830513d90a160b5823b003a40f4104c16b04763e6c142882a82d7082417a83551ea604cc0b582df051a114425e86a10c9e063c07480cd030105ae104816b15062ae21aecd95092e123c099872b0e720be403c86b107950d560b582f2865701e43b742f385e6))) (q (ReplayFast.packedGroup 6 0xbc55088ce805f003c02780ab048e00bc132804b0212019473b8e5100ae02e410f842c82130b8c7a9863101a2097c1ae4065801e094c123858913f2089c655404b809e003c01782650156091c0328e771ca23d3c7cd81e500ae02e405e8109009604cc243832a8267029c007824704a604cc18381999ee6286a099c30703ad0196007824700ca27d2027c04f119e003c129804f14ae091c017813300fe066473b8e511e9e02e405e8097040a04220ccc00f04a6013c1238133090e082452b8199036a12fa099c00f005e094c52b81331e9e0842113c9b3158104ce0078253090204d425b83f514ae04cc6b6404f801e091c550804f090e0824007824712bd013e0078253096e013a10fc04b157240f40534205840a08460c0872915710816243821109c60cfc2c88607064507ce81e8b0c83af12fc350864f060a40a44f641b58d42196455783151f322b520cccb6f140506062858aba82672a8c22c8aba80cb029c17182091ea604cc22884bd0d42193c0c780e9030201e41458064825f26cc4fc4109885a3dda053c00f04a6029a075c5e508ee257432340a7801e093c007812f036a029c7c58301032e375c05880e901d612cc5638a4303720422075c309025e003c0538301032e03a4123809b036a1544183800f1bae03aa097c8451502091c0074109959a042478b82c31299042609d8a9481d7228478585c504fe1b64451866b027609cc44b40df890212c41fd86d7025e04e40cc404b890204241a180eb0096075c06f821e839f114c11e41cb88060f3201fc4a30c2d006e004803e8027004c00d41c78b9e071a0c2c45106b1050e12982a281f31b34036409d9f160272059c025082902be0a980b2815b054c000408b84ca14d203ac2650a7d01ae0a98250800b054c002403f801a14c200dc01b09e500be123801c801f02b412a800f00d615bc01f8b651951003e017800f08fe00fc056828100d6009c410898d05d602bc373400f815a0954056803f005e01d404589b707ae003a045c4b700d601d41ed8ad080eb00fc056802f00d627044d683dd001f12fc35086590c3616fc24082eb001d01ae05682eb005e120412a806b007e0ffc4e5802705e601d435082d7097d01d6251808a80d700fc056802f0502208a01fc0ad007e01ac175802f00ea11fc0138249008a0c4c373833a80d702b4175802f00ea11fc01f8281004e01fc12a84f9031203e4035856f049201140a18a2d10ad050e2ad8bab1a5233740fd8313101501ae1f28339036e0e8c03582f88117193c32c86e90ca61b3c28c4075815a095403a80ad011600bc01382eb09023cf40228c9f18ba050c0c284591b72255a0c2c6e714c5050e28986e7148d022e01f808b02860c5c4ac41438a2625b2045c027005e00fc0458143090201148294143862e2932045c02f004e120402290530a26297203ac0ad005e0a044278813015a00bc140885f07ba089a01fc185015a00bc0458027007e11fc03f814305020bac0f984f918ee31740de80e904d23ef43f8403f807e02b4017808b004e0bac2408f3d193e02bc19e8c5d00ea06f422c8876807f00fc04588f68287072c71e8bc9047d00fe056802f0502022c01382eb090202bc01f807f031209240f98143039e0ccc4eb8e3e83e71fdc1ff82a8807f07cc12481430a2600fa0f9c513115d073e18a886a8287098c43e402f828600bc4e2418584aa02b20a1c143005e06140f9903d104506160178302819f03cc0e740af979219fc0c5402f815a09540568f2b005d00fe18a889a805f033c057803f030a02b401382eb1e7a09d442c802f040a0ed40748271831e195c36f8d9e805f2a644b881bd05863144841867f005d0816289831715dd033e06780af007e061405682eb1e7a09d410283b501d240f418b88410a022062102c45f207a213a057c08b015a00fc79e818504ea0814124827080eb414c438403f80ea061406780ad0116009c21f903d08a200fc0578ae90a262c82057c45915bd00fe03f82eb015e0ed40c480e9024204b408e803f031e193432786550d42068c25f80b50bf901d60c280cf011601d4142845304c621d2142c26310ed0616013808b015a061445941cf839e12f213ac13b084e17c403f86aa84e30c4418a8896840b202448088c910fa03cc28040cf819e11dc64f40cf819e18cc70440cf815a3cac06741439e5602b2067c0ad04aa02b417580cf040a09c40a18275207a12f435086591b3e0c5c59442758b5e217a138c0ad05d6022c01380af04e212f43428c7684e30c3c2d34205819e07ce056818584921512067c0ad05d6061406781438bce39041028eb5026e0bbc34d82b6819f033c05682eb0116050c13883b501d207cc13f8901062a092445041f3920e0c5412488a28287022c0a180cf815a0bac0458027116222dc45a80cf07ee0d5c1da83e5090e01fc36986d901d2062434c869508220484197834f085d0616056808b004e02bc06782710287050c0f9818484e31ff481e88de830b241415e88fe8287201c1658802819f22d445c82cb115d02be17583b5090e01fc811818901ba0542056c0ad019e2682056c0cf015e050c0c280ad1572061413a80cf004e382436c86dd0cd619dc4948aa300fe04ec1384185850a050c13a80cf0116009c166880d07ae0d5403f8547055a0ac43678361030a1a2c0e1872486c3) (q (ReplayFast.packedGroup 6 0x2112029c04b0ec60c2402940af80ea012c3ec83ff0f89014e00780b4802f01d402980af0b7a005c25a87270cc22a0a00bc05300ea04a400b881f00a602ec0574129815e16f4478830900a502be03a8053015e12d433080b1060e05aa057c053015e0c240a140bb859e1a04354867d0635014e03a80530176005e2f284b107f61b142358445075a0ebc34e80170a5a18aa05dc00f168202d2029c0750096099402984b50e4e198472880b103a2152c06e8deb1c2209840f2812880a702ec029413387ca06da05dc00f01762aea029c053001e060455d800f00961ee403a86810d421a8c32c864b0c3616fc0c788cf1b3e25341688867026603a40388f951555063e03a800f110624441688867026603a40388f9513390606007824714d1014e007804b096e014c49584bc82e712c436283410932374c07485bf1b7502be0588074801f0924007808b015e007419d8f3d14b20954189868111721a8432c8d9f049e21fa057c00f015e370c0b981811e7a216a0c0cf3d001e3b6432b86df02e6095458a8d9f1e7a093c4e34173801e02bc6e1815304aa10a4384832902e612d47ee8e111f4a153c28f84a310560c3441f4173801e1a0412a800f015e370c38481730d4219646cf81810fea206c18790411049060635086590e120954189856d20820c343fc417390620c4c403400f849e05ac0078173004e0c343ed8f570f6105ce0a1831302d7003c3cb41659b8601d20a1c00f0ec504ce22d89fc822b114411440679bc63adc03381a481f313947bf40df825a399a013c04b01be00743d38247004d037e03a804b010e037c39381330a95037e043823b01be03e415e80fd80961f6207cc0750946021c25a80390852012c1ce8fdd010f021c07c8249016903e602585a10f2d037e0258752810f012c18587e0807300e405d80df015a095404388ad06260b7a043c075010e02a401c80bb01be116c25e86a10cb203e405683eb060a0c2408a4087807202ec06f80ad010e093419d831301f9021e01c80bb01be116c25e86a10c9e03e4056807507d60c1418487f71156168c0c888b5011e021a07cc0390176037c05680f9028609545224143807202ec06f80ad062e03f612a88ac81f302b4184830b1175037e05d824d003902ee01c845b00ea0fac214804b04ca02ec07c80a904aa074425e86a10d52196433e861d0c3615542e48f0304a63c7c36782ed0296037c0f18c3704d230e207cc25500721c241328075049a094c0a18c5d046a0c1c42240bb8072116c03a84bd0d5219f407c8dc301762b0406fc2cf063502ee2148039065203e405d80751b860c5c18588ce817701d41f5804b049a02ec0d680de81f3095401c845b097a1aa433e870901f205ac42640f980721c24185884481bf01d46e183eb00962ae405dc54b015203f201cc255009600043d3804b00721ee2043ce411e3e179c38b85791e0610f474081ee8073093401c830900960c1c3ab403980ea0fac01c824d00960004245804b000201d41298087028602ec829877c8177094c043804b000201d40a183150096414c3b640b580961ee2053c04b0f2d021e0258784807301d42ee82f10a9603a40548429009609fc0438ccb034a036c7bc8039086d021e26187d880eb001402587cf00ea012c00281a280eb095402580050f720c2402580050ec601d41248075016a05cc0258005014e021a05ac0df00e9029e12a8075809600143b1804b000200143d380b500ea19842478ebd0476012c00280a701f2113c25f80bb021e0602053c24d00eb012c0028075016a100c0c781cb02ca029c0dc87ba82cb012c002818f016a059408784fa82cb059405a418f8096001453e40b58096000400280b5031e1ea40ec87a4831f012c0028199031e1eda0ccc04b000a066407c84bf0d421aa433e902f0635068e0ec87de83331d440ec8754831f07643e040b5849a012c002827d0169037e12a824f0096001406f866f03ca1f3c2b7800501f2063c2ac8d72831f15bc3c5891917b5037e124825501bd061e048886081bf012c0028087810e1e5418a87d6810f012c00280f901be1f7c043811e8303001407c8403030e001407c84030fb21f6c2298180830f1f4c002826f0fa10596025800508061f6c025800500ea059402580050f9e012c002818703021e143ec826b07ee0ee40824187809600142e041818e523cdc3c3416580960014234813381d209fc3ec40df809602d60028796814f1294728810f1cee12d47d480bd0a3e1c8c28b8e1080eb022c00e87588097003c127802f801e091c03a804b005e029c14384bd1572060481e857a80eb003c017807504a6012c05383171582037c09980b5166104ce02580a7097e12f41468237159902d625184810d42194c24a8f1e80eb012c00780750266029c02582bb005d01d603a804b001e02d4099c25314ad02d6053848700fe012c017800f097e1a7c35086550c9e19640c781910c3603a404785bf20ea108c19f8b3102ca07dc0c3812100460cdc0d180b5011901d6025802f014e003c53c84bf0d4214ec0998aaf15462ae422f8331097628ec17e807507ee0c3c0e78411052a29ba099c0a7009629e425f86a10cb2193c00784b709021ad430d818f0b7e03a42118ddb04a60fd462a826d147504261ea83950331019621c85b50ba5013e1858ae680970c24017c00f048e) (ReplayFast.packedGroup 6 0x38447d284d70a9a0d1469a80bb1a850946242806a83ab0ba40ea424b8ade07dc654402d8d4a00b20f5cfdf0c7607aa11fc249002d08f675d8f211d8619fc0b642379da2002a10ec16d0a7a3b5a109cd8f0c3906ae1998df31c7d067626a84de832f057c4c3855f1421057e2ad855913010316062855b0abe2c2a0a6c5590ab6221a050cb6711d902160de86670425001e00380850462002a034cc75169e057c6064007846e001c0cb81a4800f001c04a80a1049e370c042842d032e06ac73b848f1cd603740a68069049209542c4822903ee15bc67f821d004d065e064800785f6065c0ce848f035606a405c800702021c6211bc08505f61cac11b8197033a123c0d580b909b6002a11bc0a1012a03243a3423581da40fa0bbc0a705d903ce1dd80f281cf05dc073400180023892114c0012075087e00085b6843b00042ec406d800201b2108c00105b10826000825c840b000448541f7800226fa0f9c001206907be0008b6283c700047d741d980023a3a02dc00100b5075e000876683a300043ce41cf80022bf20e5c00114e506e60008a9e836f000447e41b580022b120d6c001164d068e00088c48333000446a419180021efa0c7c001156506160008a66830300043f641738002223a0b5c001134d0596000892482b7000448d414f800221e20a1c001129505060008848827f00044bc413d8002205a094c00112c1045e000882e822b00044ff411180021f72087c00115a504260008a2681fb00044ea40f380022b62071cc1918460dac60e40cf96a6056c64f40bb86ee2e1a05ac4a1072102c60538004815f000458c400b8002002a056c00110b9029e00080550015022e000896a80ab121402a80e10b9e127c24e84cf0116029c0f280ad149e1bac54240ad91d20c3c54340a7814e022c2428055099e038424e85cf03ca121426783ef015a02bc47988b311ba1564079821c815f0c1446140ad815a0cd464f8a5908aa291a056c30f151d029e045805501c212742e78f2f152a2c443758a5c8117121402a84cf061207944004055810e27cc185808b061212142ad8d9f0db619a402a806b11762cf443e40559b3e156c2428055060a23bc1048a8c8117121479783090116243204cca0d1d9a239a043c4850616021c18488930117082476689f4810f021c76684850549021e1238a4a80eb12141048ecd16f901ae24f871e80ab024437840538b8a0452025c0e3030a012c125837f1a81012e1c59070807f00045714039939e156c2ac89bc805f00044e4402780022a4a010c00111e900762ad8559133d005e0008a18801f000458d4005957a0006002804b0001001600b8249000a0c2c0078a3a800b001452f800f802e09340078075005e114400b801d08b6119476c80ed0c9e3ef435085bf0042128c1ff8ae107f6108420e8047027e12fc1e48317000a2b9a010c01d001e00bc81e8ed9004e04a418586570dbe005c55c8021048a0c5c2e5402788b607ca00ec00f207a01d4025802f08a2007425183ff004e0fec32986a1015e150425f40278096005c01c802708b21f9c289830b0f1209140a74027809600e43e48027062e045a01cc00520fd0076007903d01f9003e007801d002e0c2c1248844804f116c013402f805e12f4350864f1db20014043402f802e0924017800f007e014c03a84a30096001401c85650fd100e60258017000a00e425e80270fde1a843b586590612367c3e182450f1900fe007803f00a73d2c76c403f8096001406787e4805f0c2c017400f803a003a017c845003b00bc185801c805f059401f401d805e007405680b4807f00740568a3b005f00bc1268016805f00fc1858005003a01ac01f8319059e0154017810f0a96044463b402f80a600ba02ac055061600fa02ac01d007e0b3c002806b00aa2ca4058870713a101562de801c80a70c2401fc165002e093400e800500d600fc23280a900a601540998aa280ab091c00b40539682007201fc055007e014c1888317119e043c537403f803a16f400b8ac70ab6091c4d1401d802e012c01f801d0ec600843ed403f8116012c0b28027003a0c2c3ae401d862e022a00bc01704aa0014053806b007e02ec00e80991db2193c35086fb097a12fc22881091429026604c8165002f00fc00b830b13f1029e01f80a6813300fc4154017802e00fe18a803f0176007404585bd000a01ac0a982651626128c09e800f01da3ef42df80990bae3aba09ec0bb003a022c01f80050e12218201fc005011601ac6e18307007d04a60028b128177012c03a80bb02520cec3ab813d0fea3b6432786a10df612f4450845107fe2c1209ec0bb000a04a40b2814082530c5401780bb862e0c4c00b40b5800a297a04cc005162d022e02580050fc1014e0b2803f800a2b02017c00511f1005e0028a1c801f2184002c005001e00bc0004005802e001401f823b116500fe1848005001e28ea00bc005011600744598309000a003c254400580a600148248053000a1c240078f3d1575001602980050252026405d80b5002e04f401f885b00a60b3c002846b07f605ca01fc0bb025204f405a80530182001400b8681060a1a8432c861d0aaa00fc41e413d80a616f400b8858825302d400b8a80817702ec00b880081770c2405a403f9bbe09e409e81e5007d014e029802701763cf43ed40bb801e00ba05ac00f002e)))) (q (q (ReplayFast.packedGroup 6 0x27e184830710d501ae307802b0c29015638e87cc803702ec02a832d00350156005801b0176027c1298247049e00a405982e90a3a06240588f23045216246818bad1a5607d40454029848e005c1898020803700a4129824f157e00a400d8253048e01541838a2080ab047c05d802901c203cc2758de304a6091c04f801b00d62bfc08e829905d2015473b896d0ef61624198813508aa0c840af40f3848e00a412988a680d701ac079413587660cc414c8d09170607d410081fb19d635041068cc4823f047401480bb04a6091c1fc88a6823b091c12980bb0052038477980a7026a229a070c253015d00a6123802901c2026400040e18052093c0024029848e02ec04c8175013e006c079802902a2094c0708b2e822312ac07fc44509222cb2075c6631d2e0054004818903060ba408e40e1895a03fc0708da9099e047c248829d036603ac088415190d6054444e417b9b523a8a0a8c53902a103fe256801f01fe00ac76d811f036505e65808577141900a6184824f128a091c04f801b017602640798175049e14e45578247013e006c05d809901e605d4779824f157221141988559066a28ec14c802918fe19cc64041758132093c0aec8dd06122a8a079c3e901561bbc07980db0e423bfa05dc485017505461ec8559042505161f480ab0d4a036c390812a825f1674097837f06ce2e42097cb8506e634ca08fc93f068902ee24380ba8217078c08a8313033104166c48d870b2e35d205dc253048e093c05780990002001200dc4810035021e09782271405006e00d810b001612741298247049e083c07080bb07aa0fa41f78105028a021c560812f02a2047c4fb4151862e3c244664087841e006c085800b093a03840434145893a03840438abe8177006c08584cf0015006e00d80bb01ae133c0a240bb8036027c123815101760fbc0c581831c6a036c1718e5c82a3006c0a2c4310015006e0ba814502ba05441f4801a82a3094c1278175028a0034004815d013e062c0c1810505c63b040a841058132041455f4175893a05720a2c14502bb002c04f8ffe828b132c24a8421083e14447938348827f124c736412b893e171c78184971e0103de2498e6281e7127c8108e7e813f1bb406980d900fe094c04f80af01ee0f7c1cd80f3032a326207bc07f04a602bc01f809f01b2065464985390115027e00582fd019a036403f807900ee027c07b825b05d20a44386871282230d6c76d852d003d02de52e80f110c500de04c8037043e091c1248005022200bc045809b85a61c1a01bc037047e0c540074037806e163c7e840379956091c34786610882125c247858f1b6a026404b8dbd0136017475f8081007a00dc1e883f5032a18b204dc68f0cc211042c780971d7e197c36882390386050c185813e813302dc172809b013202dc05980e581ca0c2c00240e583720c1408740b78132002a04dc0990016026c7288175096a05ec0bc823b0b1e3b442408e111cb2039473b80b90e6608ec25a866f04ae41e417e81c5063e08b41e190688137026404d80b71ca204ac73b80b90afe02c40c5813185d2002a058ce7701721ccc7a78107020202c204dcf4f0132026c05bc2e50015026e2c78097013202dc058809b094e07dc2b783f5032a35ca05bc09705d206bc05b80d90316365c0c480dd020e04c475b842d0e6a0be40148ccb0c7e051205bc0990b1e025c0ae80b71cbe087c2c48d751afe0dbc6b241af8b1e0264174809707ea06540d78d6c82bb057475b8188835f025c04c858f032a0fd40d78d6f07021ad48348d3e835f025c04c858f032a0fd475f83df1aea35cc10f824703ed06561ec81ce8133121404c813500aa38ca0afcd3706ee2e2202ac4eb017203440668e4703aa015209acf51088e03442488e2a820b1c1409a86b500a902661288099019712140f284ce8133025c04c806900ea163c1138aaf07b215642cc904d0d71025e04b803e8133025c29c8075090a01ac4b7895b0aee0f6408f409780d22a8c183807480d301a471980d1024501a671980bd00be3b34257858f0132381c756824f1f4a1a94130852b03da135c3718ed11d961cdc0e68549068a01a424282eb0c2901a676881951fba025c003858f00da046438c8081000e079418e8b5500d207a419286e512aa244c40885b912a1026600380751da20b04352824f062a2c4c4308b01139a0bd452f407585823b3450a802d0d4a163c127856f1d9a057c03a806d000e38cc0d081af0c4204142c48d89064220ac04c8983024602440658be2835f00b412786a5000e3b340d78ed103ba097479e882d130a16e44ef425d906626242dc89e283bb284c79e8a0e835f3b34352802d049e057c03a806d09a6097a082c25d062200b476689eb06520a3c4ee402d858200b205dc4af0ae500b612e80bb005a04140d78ecd1eae27d20d7cecd142d00b608280bb00ea3b3472881210dc63cf43cd8a0708c6173c01689ef105a0b240d7410580ea3b341fb82630f2e115c37184af1fe63b343cb81a1140a09a404c833103ba20ac2508ef301f6260c08289dc84d30fa4353426381763b344b940bb9d9a27e203ac0bb1d9a01d450e425f9da2277212ececd142902ee05d8ecd0dc6281205dc0bb03421a9404c40bb81763b342578ecb142902ee1d983650b1e39440958e77017215fc7a780971d9a101c1988559090a) (q (ReplayFast.packedGroup 6 0xb1c0ac81c2819f238c7cc88da818f1dd401f4065807e0954132847105c217b4309860f0a0a3b0403240c182c6184a05dc7c5017308dc2428f1305d602e430786150b5a056205cc003017602e411b82e51e260bac75285050a9214a406c833312a502ee12482eb046e12143098f1301b2000c0c481d312a607b40e140b99e5e08da044c09715e1001e05d8dc3017602e401f8255077e3c4c3e58007003212845968088817302e401f40bb809e2a8a05ccef30b1e15bc65485590ab626b2044c2491e3a162414f814b117e30ca027c04f011200fc2e789e6811302e40d0808881732374766803e816f03a434684fc8163115c07781691f1902ae09382c90a5d020e058808318320e2c60d4083870a0dfc611407b8232052c702808300f5024e3328c008107020c04981570b61024e04980e28133125c26540938126307c1b38c1a81270dc404940838106311c61e836b1885024e1be8c1681172cb4725408986122372031c211031d00b617f8253046203947288e770052384438c8fa9011100a672880631ced007e03b80e68037006c014801f005a2e3a043c349068e14442e1408381760df41b88c3a80f7052c27e88bf17f901ce52e887b037a224202ac0550ab6156448a405595fe157c48e404d82b604f40c68128807b297407680b6806f041429085930b2a3612012c025022a0c54087402586160c1c084400f8b1e003c012802f8006095a012c0170ab608ec01780371b3e0d7c38386db01d20afc18581f30cd2085401281bb04ce06040c280ef052e17440d64037841e00dc056402f841e00dc007802f028100de2c7823b01820694330824b092e00dc253854b056a02a4089807b1c5900be2ad820f001e03040c68d9f0726063c36e808f0c6e00bc0da8f8d032215f404c402f8476163c0998036802f000c017400f801e00f4013400f801e0c3400b400f84760c44007403d847e0c547ee800e806307043ef402d80520dc45cf40298036007c1c3836f1721007e1c583890505006e3c88cb1071a0ddc6a9400384a6091c001801b04523f4200dc01b0006002c1238e77017202f402a808b1cee02f4728805703563db421581c2803700a4001c0030aea006c708801b0006094c123824f010e0c1c185802d1451006e12382530006006c1278a4b010d006e00185751c0d000e067803d04a6091c00183d5003600c40268ca31c72056400f404d84a6091c6d4804d1949016e6d4804d8dc63a8a018c3650062320c0bd8c7e80630d941bf8367006236a40268ea31699013615086c7191500c66518b5107a6323a00dc0cf0006006c655837d0062254c1ea837d0062013412382531b521a9c3568ad70aa60edc1118b4f03fe3162026c24704a636a401e80d301561a9c56b403187aa38e200dc00307aa00f46418e39007a091c1278031009a2d1400d8941060e2482026c24704a636a41ea80d31cc202ac6308ad71d163d9c02d8c7880630e2c1b88b450d8e31e2001c0cf095a00f412982470006320c63d8da901b20fbc14e8b4518fe006c4a9838d0cbe31f47258433098a3d6c277401b83fe08040fc8c5318da047c6304003807a03cc00d8e39048e094c6d480031d46324a001c003070a0dac5a486c7190d000e12382531b52083c0268bb9026a00c463180ab09ea1a0c34386430c82024c001808317ce03345a481f900e502ae1d986ad0775013610780d3044603245a48c5517ce07fc15c401b81e60fa41f780cf03ca091c1298da91cb2036414e801b1de602ac06b80d1009a031c12780e0823f086c11086931df103861f7815c818f0e141d883811c9614b45a581db0a9e031a026c29d169a2eec5f4804d07060ec40708c9a809b0a745a6804d041e2b5c1de8ca1044a3dd42ea81c30c79038672586b30416119c22680e081e7033c2568253192e036406b80d107d20fbc5a88bbf17da03cc1c28ca30056188a079c04d041e2b5c1de8ca7044a316c31e81f103fe31a47b28ca2819f091c1298fd0807b033c01e84ce80931244264403d890611ec067804901a600f409583468093033c024824708f605141a38e9f0c5d033e06783ef07d2376c06c80ab1de6006c123847b068a0d1c14c8dfd09aa00246fd80f2819f036405580cf07d20fbc6ed80d701b201240558ef30036047c37083470692127428884cb1d8212540a584210cba178417e870a823f011c0d8814702c20abc76083451bfa3ce2024c049018703447194049818612bc26386a5009202ac7798247041e133c71c815508e218241a28347072e0a641e084f109aa00246fd81c302a1030e35284af0156131c08f80c3017238ca08fc9b1069a0d14023848302c1030e25784c7009202ac7798247041e13c426a85070a22047c395858d1eae030c6e88dfb008e00f45aa815183d2300c6098b3b184206fc612411f895e02ac00d811f008e00f40b081a908e21c6208fc4af098e1a9471c8346809312bc111821b044214540248e8509a238ac0aa80db017202f42b840ab803601b41f4849f0156047c09f83ca823f006c0a8811e82ab03341cc81a682a31a94036411f803601b4123811f07d202ac09784ce826b090473080da825f11ec2418e1d0c5e0d2a08fc01b00da0fa424f80ab0ace39ba08ec12f0b3a0e841fe40f38232070c56e40e1985e055460540bb988e31141b38c3e81632ccc59b837d1671) (ReplayFast.packedGroup 6 0x441df8ee90246000c2b780db004a1734789806d08f6005c02980271da202f403840278ade0204021402595fe11ec0d08721068e0eea008c011004a01a400b825500020924001802701b20fa42b7814d006219142c4805b1b52173c7689025039a1374436403180d200d2013c01100d2000400b82550492000c267813f004e034c00c856f029a010c00086e3004e133c23d824900d204fc0698019064e3c4c036800304aa15bc6e08123006e162475685cf1da200c2013c001099e11ec09f812300d21b8c12a82490006009c2b78021014a0062013c001027e048c00880690dc6005c12a82490006009c73a814d0086014c72580368087016c01ace070ac2329a013c069004e010c3174027899e11ec3718347069609a42c28026802301a400086e304aa0924001801107d209a42e38123099e04fc2c4847b0032034c0528021132a0d2c013c507006d00860ce8f6f1dfe008200cc49f07d219b41e7850d025d004600c8317002100660008e070492173c25690251da23b5400c8f3d1d5a009403486e304aa000c02d8da9039a0d1401380d91e26133c03680318c0601ea013c56f004e00b60e18054804f137449d401184aa000c2b780010dc6092406280110b12009c6b880d71b822f844e681871601009e0418b008023005c01280010dc609240018a97002227344b7828f05c203b452f823d037a335a012c30d002d00861ad8052802f000412a82490006008400b84ab1e7a196c09185c701ae15bc0cb8df51b1205e44c18f6b17c5005e1248a1700021b8c12a82490006009478982eb090a03641f48ec9073e062c2df8016804b09243cb80010dc609240718ed1004a248c00080270492000c50a89dd08f606f40228cd4804f09240018982804b092419489dc8043000412a824900060efc49389871dd2048c789847b144a1e7c51080211da22972010c1bd05a203c42e28277033d005e0748a0d1306064c41540119da2000c12a80110aee272c4b680010492016c7618a5d037a0efc7038ee91e26182401882d119810046000824900b6381c12a8b1d00d20c4c1b1400f88f6120c77f400b8da239d4115866c800b01fc037816e8003002c002800f05b602740108011080e000c000824d006a02bc0fb8089009a01f436d80ed0c6a167c04181ce80030184002800b001e02cc000400f80220184010800300da009405781f70112003c36d86dd0cd218dc7c680010016001416e801704b202b417f8e55004d009612680610632001400581c70049009e20b9006800b00840058003046e0014013818f02d606642af8e09001e1b6c0578669042e018c02c802c804f009c057824d03b1009e00781e2800b08dc1848004804300840578255000a002c0088021015e09541268027060e059408a81d105a6026c15a811681373eac7c64027804202bc12a824d0016009c08a800101660762030c02101e602ba013c00b004202bc12a824d061a04240134021804208bc007800b03de0c3418982a703450086030800f00410186184823f00090046005800300223cf403082f705ce0954057809b0ba211ac07c82590bda142416a40f9847e0c34013406180223cf403080650049018679e8061040a043a030c31706160662008c23701f202bc007800b000600442b481028023004407c80af001e0412008c0f9015e003c005800300c2092415380110137003c0db83170359004617b825905ba17442b48771052600440dd85e71dc203f418b817280c3002c07c80af001e000c017809b03320c5c030810e813702bc07f85690612053c0b9809b03ad03e60058255049a03e4084c2a7004903e612682550216076412a814303960c4408781e501f1041610481fc820706d407fc309036d03e679e824d00ae40ac7bf835301f2006c02986030e8503ce12a800481ab05fc09880d9099d02662498098812b02fc292401f82fa12840cd82ef0d7a05fc06a80950092007a003c383000d03b629c800681cf0e1400340e58702001a071c45d000d03861bc8006819f0ddc00340c786ea001a05dc373000d02e61b68006816f0da400340a3871a001a050c38b000d016e2d2805a80d301a4007407580ea003a04bc5070eb502260fb861c80ff118c003407d800601fc005810300fa151c1558207049a37e43a1804c80fb002c0818003090e01fc2b781f7009a01f4051816d1d3a0e9a03ec0030016040c02681f70ade01fc5d58d2903f63374001848700fa14f2040c14d0141017602e8e33029100560c5816100d9003600680150101012e02583ab000d020e1ec800680e3046401e800701060f14372406f80e2001a00dc3a90036001a032cecd001e09340574053874a0474003404f8366001a01fc331000f013c5518ed1148e02ec01f80071db2213a01fc03f00a602e400380651da222bc16080b70232303a029c03f00a60196187831700dd014e01f80650172001c427808900da1f243af849f095e0b0426580530f8d022601f806504aa194434a80c70582022404b819f15d9031e12a86570dbe238c0638ae7062a367c44d82451109031e01f86510d2a0194470819f1daa237a037ca7b0b9e2b9a032c06514f600fc2558255000e213c13286570dbe1944335864b017211c4063806d01da0b1411a85e9037616fc18780cf00be38cc1608b2d024204641018167180a0a6c0378ffd01fe))) (q (ReplayFast.packedGroup 6 0x173c0a5800f024a000c2b78011003a30c2008c309001f004c006880100120c2c001800d002a003c0408009000e005c52e890d09a6004200bc007001a000c00b887f11260ca4008c01111e1005e003800d0002005c47883290d1222ec2e788aa802f003400888f8801f003c00040158026003400580030002005446b88830ff6156c25082b501f602d408686c90ade035c0698e5b11b20c4418a88bd11320b740ef821d10dd00560098015002e096400c800d10010066003800d0006000415a8e71016a0bfc364808111e203a404780d701a6115c1fb861d0db21b6c34a8669082610442df832f052606ec02082190096221c241803e802f003400380150002005c25086c901ae396c4bf40178852054c0a587f90592049c61c401585ba0054003800d0006000400b84a11dfa25fa00bc80710461a243fc401585ba003400086031d5a25fa009c007001a004c0048019002e03bc4788011002a0b744bf40178036003400180168037001c1698933063500660038003001a000423d848311e203bc014801790f609c44344015800e003400180e901de23c42e88fb48027003400988f1000e115c00680031f1a195c36f828914ba367c43f4013802200340058b35119d004676a8000800f0004003848500220c24009400f87d2152c054800e802700343b1401180161ee2003c0011e4e001a004c00d0016233a003c00b000201b400380170022004c00c803307de03641f980d1005e04ec0538009003a006c35580148037013c3708030802b3b6c7258eb71b6100260048de3009e011c171801480330004267800100160fbc06c83f301a200ac01785cf05c63afc6e6824303c21524282806a8027000400584a100323ae435e802105de040479782e3005e100405f80230132004a00cc4ff0002033406980d900f201dc75c802101ee008c178808c802f001c000806d002e121403b80d901a603340008003009203dc00c857f06a2037a00cc2db04b2023429282f1007605c4800401780da001c16d80110312005409b812d020e0d44019800b0002035c1f9802f01320252008c02700d9001e000806d090a0044000806d000e00cc1f780d707e6034400086bd1d720bc4001856f1e7637fc00f84a1001600bc00c84730a4e005c00d83050039006600084a1009e1aac0458242800f00040128019004a0044000806d1e5e03547608007005603ac088400780023b047978f3d01aa000c2b7800d005a001c4bf801c805b0354001856f0da237fc1a383450306002426a8df71bc200b4018c0350062031c0708ba080632e4c0518d5a804b00440368031000200cc01286f900060fcc2b780d9001a002c1748177003a00dc0218017083600f2021c18300a2021a01eced50c16170c26c875a806f181c04b85c31bf90096001800100660fcc2b7800b01b20ba40bb801d000e149c0124035974a35e40678d5e8067133c0004031865a0002013c485000100965a98c8501723242003c00717422e1c0728ba4800f001c6a180a31a8d001e07380071af1005e6ff801680372a542ac8a84802f005c5c98ba1016e2e1a00bc0171a86033c69a4017800e02e46ad4011800201b4008801700330fbc237401780023c4c000800b1e5e00bc24280d90312005409c801703d61a2c00c823309c2135408d85290c2209ec2e940178002121406c8f2f165a01ac00d85fb01b2000c0008f2f0ade12147f68055169e32840518c9c802301b4000801101ae3c4a008c06d002e0042010c0f50d79005e376800080230004036800d090a0624028800b1e5e00bc00a80dd017e036c1f78001090a0054797806b08360092006c011001a0004257800b0006009c1f98f2f07da131c0368017004200c404889a08063000401383ed00223cbc03684af0016000c00683f3098e005c557802180420b4c00289c501222be2010c95b0122245c01f8020802f000401383f30daa0fb47198067019a032400b402985a6001200bcbb7177202ec59540118d4a0002006c017001a004442f400d8002003435b401780020fcc35b801700ca002c0e48844804f019401340178002079471c80170196000200bc00100ca079402b8e51002e00043878e5100ae079401483e70e0240ac24e85bb208a014a00bc70f1c223cf42e784cf07c6005a013c00b005d005e6d48719002d00460088074803b002c001801d1352156c2af8afe804b321464f800716a500866428c991bfa0c9c65280a116a5006e24784910181003e24f84cd027e133c781866d008e003a00cc2b30065005e00d805308f60d2a008c58f001608bc017400d81860002005c2550002092400186e300220efc7748123027e11ec00686a50016006406980a5004239d41a584d50a0e005c1708ec4802f079c0e1896c801b000c008825500020efc4e58f1300da003417d8eb90d1a3c7454a808f01d2005c52e82c5010a25b200bc2e71e3500360008011077e3c4c036825515fe000c09189cb1dd211ec371801701a60334006805d064e38cc8028ed10cfe297401e8c5d012601cc0de86c0802f000400883bf1e2601b4774847b02461b8c12a8003002e3a7c83b8ed100e1005e0008011077e3c4c0368255000615bc774847b02461b8c12480db002e1b441a283471bfa0e5c26a851100121c846fd805f1da21c6452e803d05c21bcc5aa8054802f000412482550dc6) (q (ReplayFast.packedGroup 3 0x2c55d80018012000477a8009000212ac0078e7f0002133c001856f000e00041f78c9f00fe00e4654400f9d820002004c471000100160048309000a00344008009001a0004007824d0b02292a002c015000e00240098309001e0934006801111e2115c055800505120c1c52588970b16225200ac009001e0934006809e802700240038001001a0b4c164830910da173c185887c8013003c0008ef5002600440038009024a003c126800b00020054189882713f6247c058848300dd0056007800b000216045604013862e0022008c0011e22003e00783090022003c00584348023000425685c70852003400381530002) (ReplayFast.packedGroup 0 0x1800d000a000440f4003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22269 : (runProg 6 (evenMask 217) (s22269,get4 s22269 0) p22269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h31 h39 h46 h47 h62 h64 h72 h80 h84 h88 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u31 (R u29 Z1468 29) 31)
  have u25 := (R u31 (R u29 Z1473 29) 31)
  have u21 := (R u31 (R u29 Z1474 29) 31)
  have u13 := (R u31 (R u29 Z1475 29) 31)
  have u61 := (R u31 (R u29 Z1476 29) 31)
  have u95 := (R u31 Z1553 31)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u125 := (R (R (R (R Z6348 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s22269 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5065 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,Z5538,Z1009,Z1009⟩,⟨(R u109 Z2121 109),Z7180,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z191 u84 84),Z5210,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1343,Z5668,Z1343,Z1343⟩,⟨(R u124 Z2284 124),(R (R Z7448 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3632⟩,⟨⟨Z496,Z5297,Z496,Z496⟩,⟨(R u93 Z1534 93),(R (R Z5795 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4280 u84 84)⟩,⟨⟨(R Z612 u80 80),Z5422,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1832,Z6840,Z1832,Z1832⟩,⟨Z2831,(R (R Z7831 u64 64) u128 128),Z2831,Z2831⟩,Z4954⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5093,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1132 88),Z5568,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2185,(R (R Z7264 u64 64) u128 128),Z2185,Z2185⟩,Z3211⟩,⟨⟨(R u72 Z284 72),Z5228,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1369,Z5704,Z1369,Z1369⟩,⟨(R u109 Z2359 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3759⟩,⟨⟨Z512,(R Z5330 u84 84),Z512,Z512⟩,⟨Z1659,Z5839,Z1659,Z1659⟩,⟨(R u49 Z2591 49),Z7715,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4517⟩,⟨⟨Z724,(R (R Z5456 u39 39) u103 103),Z724,Z724⟩,⟨Z1865,Z6864,Z1865,Z1865⟩,(R u88 Z2870 88),Z4978⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5137,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z5603,Z1193,Z1193⟩,⟨Z2233,(R (R Z7361 u64 64) u128 128),Z2233,Z2233⟩,Z3359⟩,⟨⟨(R u72 Z334 72),Z5249,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1414,(R (R Z5731 u39 39) u103 103),Z1414,Z1414⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7521 u64 64) u128 128),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3845⟩,⟨⟨Z555,(R Z5363 u84 84),Z555,Z555⟩,⟨Z1755,(R (R Z6780 u16 16) u80 80),Z1755,Z1755⟩,⟨(R u124 Z2662 124),Z7748,(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R (R Z4648 u39 39) u103 103)⟩,⟨⟨Z907,Z5477,Z907,Z907⟩,⟨Z1954,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),Z1954,Z1954⟩,(R u62 Z2952 62),Z5008⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5171 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5634,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2255,(R (R Z7413 u16 16) u80 80),Z2255,Z2255⟩,Z3495⟩,⟨⟨(R u65 Z441 65),Z5271,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1446 124),(R (R Z5762 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2512 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3881⟩,⟨⟨Z580,(R Z5385 u84 84),Z580,Z580⟩,⟨Z1815,(R (R Z6805 u64 64) u128 128),Z1815,Z1815⟩,⟨Z2757,(R (R Z7786 u64 64) u128 128),Z2757,Z2757⟩,Z4928⟩,⟨⟨Z980,Z5516,Z980,Z980⟩,⟨(R (R Z2055 u8 8) u39 39),Z7027,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R u124 Z3029 124),(R (R Z5035 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5072,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z5546,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2150,(R (R Z7195 u16 16) u80 80),Z2150,Z2150⟩,(R u124 Z3098 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5214 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,Z5674,Z1350,Z1350⟩,⟨Z2290,(R (R Z7454 u16 16) u80 80),Z2290,Z2290⟩,Z3642⟩,⟨⟨Z500,Z5303,Z500,Z500⟩,⟨(R u31 (R u29 Z1556 29) 31),Z5807,(R u31 (R u29 Z1556 29) 31),(R u31 (R u29 Z1556 29) 31)⟩,⟨(R u113 Z2552 113),Z7690,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4312 u84 84)⟩,⟨⟨(R Z616 u80 80),Z5430,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1836,Z6844,Z1836,Z1836⟩,⟨(R Z2837 u103 103),(R (R Z7845 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4960⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5106,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,Z5583,Z1139,Z1139⟩,⟨Z2189,Z7284,Z2189,Z2189⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R u72 Z288 72),Z5234,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1390,Z5712,Z1390,Z1390⟩,⟨(R Z2381 u126 126),(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3764⟩,⟨⟨Z536,(R Z5342 u84 84),Z536,Z536⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5849,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z5460,(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨Z1869,Z6874,Z1869,Z1869⟩,Z2878,Z4987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5143,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5610,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2238,(R (R Z7376 u64 64) u128 128),Z2238,Z2238⟩,Z3433⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5257,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1419,Z5737,Z1419,Z1419⟩,⟨(R Z2483 u80 80),(R (R Z7530 u64 64) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3854⟩,⟨⟨Z560,(R Z5367 u84 84),Z560,Z560⟩,⟨Z1761,(R (R Z6785 u16 16) u80 80),Z1761,Z1761⟩,⟨(R Z2677 u84 84),(R (R Z7758 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z4694⟩,⟨⟨Z929,(R (R Z5483 u39 39) u103 103),Z929,Z929⟩,⟨Z1971,Z6987,Z1971,Z1971⟩,(R u124 Z2975 124),Z5015⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5193 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,Z5649,Z1322,Z1322⟩,⟨Z2270,(R (R Z7419 u16 16) u80 80),Z2270,Z2270⟩,Z3531⟩,⟨⟨Z459,Z5278,Z459,Z459⟩,⟨(R u124 Z1455 124),Z5768,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2516 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4108⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5391 u39 39) u84 84) u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1820,Z6812,Z1820,Z1820⟩,⟨(R Z2781 u126 126),Z7797,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4933⟩,⟨⟨(R Z985 u84 84),Z5523,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u72 Z2071 72),(R (R Z7076 u16 16) u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u124 Z3033 124),Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5078 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,Z5555,Z1114,Z1114⟩,⟨(R Z2158 u46 46),Z7210,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 Z3102 124)⟩,⟨⟨Z267,Z5218,Z267,Z267⟩,⟨Z1354,(R (R Z5681 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3691⟩,⟨⟨Z504,(R Z5316 u84 84),Z504,Z504⟩,⟨(R u31 (R u29 Z1566 29) 31),(R (R Z5819 u39 39) u103 103),(R u31 (R u29 Z1566 29) 31),(R u31 (R u29 Z1566 29) 31)⟩,⟨(R u113 Z2556 113),Z7699,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),Z5439,(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46)⟩,⟨Z1849,Z6850,Z1849,Z1849⟩,Z2841,Z4968⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5111,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,(R (R Z5590 u39 39) u103 103),Z1167,Z1167⟩,⟨(R Z2212 u47 47),(R (R Z7302 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3328⟩,⟨⟨Z293,Z5238,Z293,Z293⟩,⟨Z1402,Z5719,Z1402,Z1402⟩,⟨(R u109 Z2420 109),Z7490,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3799⟩,⟨⟨Z543,(R Z5347 u84 84),Z543,Z543⟩,⟨Z1723,(R (R Z6749 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u113 Z2615 113),Z7734,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4606⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5466,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1920 u103 103),(R (R Z6900 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2893,(R (R Z4994 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5150,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1242 88),Z5619,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2242,(R (R Z7400 u16 16) u80 80),Z2242,Z2242⟩,Z3454⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5261,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1427,Z5743,Z1427,Z1427⟩,⟨(R (R Z2487 u80 80) u128 128),Z7546,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3868⟩,⟨⟨Z564,(R Z5373 u84 84),Z564,Z564⟩,⟨(R Z1788 u39 39),(R (R Z6789 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2720 113),Z7769,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4912⟩,⟨⟨(R Z933 u84 84),Z5493,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1975,Z6996,Z1975,Z1975⟩,(R u124 Z2988 124),Z5022⟩⟩,⟨⟨⟨Z161,(R Z5198 u84 84),Z161,Z161⟩,⟨(R (R Z1329 u25 25) u30 30),Z5656,(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,⟨(R u124 Z2274 124),(R (R Z7437 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3581⟩,⟨⟨Z475,(R (R Z5285 u39 39) u103 103),Z475,Z475⟩,⟨(R u93 Z1486 93),Z5775,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2522,(R (R Z7604 u64 64) u128 128),Z2522,Z2522⟩,(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z593,(R Z5399 u84 84),Z593,Z593⟩,⟨Z1824,Z6829,Z1824,Z1824⟩,⟨(R Z2785 u126 126),Z7808,(R Z2785 u126 126),(R Z2785 u126 126)⟩,(R Z4940 u84 84)⟩,⟨⟨Z992,Z5527,Z992,Z992⟩,⟨(R u72 Z2075 72),Z7090,(R u72 Z2075 72),(R u72 Z2075 72)⟩,Z3038,(R Z5057 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5087 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z5561 u39 39) u103 103),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2177,Z7249,Z2177,Z2177⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u72 Z277 72),Z5224,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1358,Z5689,Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3716⟩,⟨⟨Z508,(R Z5321 u84 84),Z508,Z508⟩,⟨Z1606,(R (R Z5828 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2586 49),Z7707,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4356⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5446 u39 39) u103 103),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨Z1859,Z6856,Z1859,Z1859⟩,(R Z2861 u64 64),Z4972⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5128,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1181 88),Z5599,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2220,(R (R Z7352 u64 64) u128 128),Z2220,Z2220⟩,Z3339⟩,⟨⟨(R u72 Z328 72),Z5243,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1409 u95 95),(R (R Z5725 u39 39) u103 103),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R Z7500 u64 64) u128 128),(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3827⟩,⟨⟨Z547,(R Z5354 u84 84),Z547,Z547⟩,⟨Z1749,Z6758,Z1749,Z1749⟩,⟨Z2647,(R (R Z7740 u64 64) u128 128),Z2647,Z2647⟩,(R (R Z4632 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5472,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1937,(R (R Z6938 u16 16) u80 80),Z1937,Z1937⟩,(R u113 Z2933 113),(R (R Z5004 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5165 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2247,(R (R Z7406 u16 16) u80 80),Z2247,Z2247⟩,Z3460⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z5267,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1440,Z5756,Z1440,Z1440⟩,⟨(R u113 Z2508 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3876⟩,⟨⟨Z573,(R Z5381 u84 84),Z573,Z573⟩,⟨Z1811,Z6799,Z1811,Z1811⟩,⟨(R u62 Z2748 62),Z7776,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4924⟩,⟨⟨Z959,Z5510,Z959,Z959⟩,⟨Z2042,Z7009,Z2042,Z2042⟩,Z3019,(R (R Z5029 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5203 u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1335,Z5663,Z1335,Z1335⟩,⟨Z2279,(R (R Z7444 u16 16) u80 80),Z2279,Z2279⟩,Z3615⟩,⟨⟨Z489,(R (R Z5291 u39 39) u103 103),Z489,Z489⟩,⟨(R u93 Z1528 93),(R (R Z5789 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2527 49),(R (R Z7617 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z4254 u84 84)⟩,⟨⟨Z600,(R Z5411 u84 84),Z600,Z600⟩,⟨Z1828,Z6834,Z1828,Z1828⟩,⟨Z2815,Z7818,Z2815,Z2815⟩,(R Z4947 u84 84)⟩,⟨⟨Z999,(R (R Z5534 u39 39) u103 103),Z999,Z999⟩,⟨(R u45 Z2095 45),Z7153,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3051,Z5061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5066,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),Z5541,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2122 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u1 Z195 1),Z5211,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z5671,Z1344,Z1344⟩,⟨(R u124 Z2285 124),(R (R Z7449 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3635⟩,⟨⟨Z497,Z5298,Z497,Z497⟩,⟨(R Z1552 u126 126),Z5798,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2549 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R (R (R Z4282 u39 39) u84 84) u103 103)⟩,⟨⟨(R Z613 u80 80),(R (R Z5423 u39 39) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1833,Z6841,Z1833,Z1833⟩,⟨(R Z2834 u103 103),Z7833,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4957⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5094 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1133 88),Z5571,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2186,Z7266,Z2186,Z2186⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u72 Z285 72),Z5229,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1370,(R (R Z5709 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2360 109),(R (R Z7475 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3760⟩,⟨⟨Z518,(R (R (R Z5332 u39 39) u84 84) u103 103),Z518,Z518⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5457,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1866,(R (R Z6868 u64 64) u128 128),Z1866,Z1866⟩,Z2872,Z4981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5139,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1200 u95 95),Z5604,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2235,Z7362,Z2235,Z2235⟩,Z3375⟩,⟨⟨Z340,Z5251,Z340,Z340⟩,⟨Z1415,Z5732,Z1415,Z1415⟩,⟨Z2466,Z7522,Z2466,Z2466⟩,Z3847⟩,⟨⟨Z556,(R Z5364 u84 84),Z556,Z556⟩,⟨Z1756,(R (R Z6782 u16 16) u80 80),Z1756,Z1756⟩,⟨(R u124 Z2665 124),Z7749,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z4656⟩,⟨⟨Z908,Z5480,Z908,Z908⟩,⟨Z1956,Z6954,Z1956,Z1956⟩,(R u62 Z2953 62),Z5011⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5174,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5639,Z1304,Z1304⟩,⟨Z2257,(R (R Z7415 u16 16) u80 80),Z2257,Z2257⟩,Z3496⟩,⟨⟨(R u65 Z446 65),Z5273,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1449 124),(R (R Z5763 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2513 113),Z7580,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4088⟩,⟨⟨Z581,(R Z5386 u84 84),Z581,Z581⟩,⟨(R Z1817 u103 103),Z6807,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2763,(R (R Z7790 u64 64) u128 128),Z2763,Z2763⟩,(R (R Z4929 u39 39) u103 103)⟩,⟨⟨Z982,Z5520,Z982,Z982⟩,⟨(R Z2056 u8 8),(R (R Z7030 u64 64) u128 128),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u124 Z3030 124),Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5074 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z5550,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2151,(R (R Z7196 u16 16) u80 80),Z2151,Z2151⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u65 Z233 65),Z5215,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,Z5676,Z1351,Z1351⟩,⟨(R u45 Z2306 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3645⟩,⟨⟨Z501,Z5306,Z501,Z501⟩,⟨(R u31 (R u29 Z1557 29) 31),Z5813,(R u31 (R u29 Z1557 29) 31),(R u31 (R u29 Z1557 29) 31)⟩,⟨(R u113 Z2553 113),Z7691,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4334⟩,⟨⟨(R Z617 u80 80),Z5432,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1837,(R (R Z6847 u64 64) u128 128),Z1837,Z1837⟩,⟨(R Z2838 u103 103),(R (R Z7847 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4962⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5107 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,Z5587,Z1140,Z1140⟩,⟨Z2198,(R (R Z7286 u64 64) u128 128),Z2198,Z2198⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u72 Z289 72),Z5235,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1394,Z5713,Z1394,Z1394⟩,⟨(R u109 Z2409 109),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3765⟩,⟨⟨Z539,(R Z5343 u84 84),Z539,Z539⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4596⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z5463,(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1870,(R (R Z6877 u64 64) u128 128),Z1870,Z1870⟩,(R u88 Z2879 88),Z4991⟩⟩,⟨⟨⟨Z87,Z5144,Z87,Z87⟩,⟨(R u88 Z1236 88),Z5613,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2239,(R (R Z7382 u64 64) u128 128),Z2239,Z2239⟩,Z3434⟩,⟨⟨(R u72 Z383 72),Z5258,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1421,Z5738,Z1421,Z1421⟩,⟨(R (R Z2484 u80 80) u128 128),Z7532,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3857⟩,⟨⟨Z561,(R Z5368 u84 84),Z561,Z561⟩,⟨Z1762,(R (R Z6786 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u49 Z2682 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4696⟩,⟨⟨(R Z930 u84 84),(R (R Z5484 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1972,Z6989,Z1972,Z1972⟩,(R u124 Z2976 124),Z5017⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5194 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1323,Z5653,Z1323,Z1323⟩,⟨(R u124 Z2271 124),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3566⟩,⟨⟨Z470,Z5279,Z470,Z470⟩,⟨(R u124 Z1458 124),Z5769,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2517 113),Z7590,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z4128 u84 84)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5392 u39 39) u84 84) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1821,Z6813,Z1821,Z1821⟩,⟨(R Z2782 u126 126),Z7798,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4936⟩,⟨⟨(R Z986 u84 84),(R (R Z5524 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u72 Z2072 72),(R (R Z7077 u16 16) u80 80),(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u124 Z3034 124),Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1116 u21 21) u24 24) u30 30),Z5558,(R (R (R Z1116 u21 21) u24 24) u30 30),(R (R (R Z1116 u21 21) u24 24) u30 30)⟩,⟨(R Z2159 u46 46),(R (R Z7226 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R u124 Z3103 124) u128 128)⟩,⟨⟨(R Z270 u8 8),Z5221,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,(R (R Z5682 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u109 Z2315 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3708⟩,⟨⟨Z505,(R Z5317 u84 84),Z505,Z505⟩,⟨(R u31 (R u29 Z1567 29) 31),(R (R Z5822 u39 39) u103 103),(R u31 (R u29 Z1567 29) 31),(R u31 (R u29 Z1567 29) 31)⟩,⟨(R u113 Z2557 113),Z7700,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4350⟩,⟨⟨(R (R (R Z696 u13 13) u30 30) u46 46),Z5443,(R (R (R Z696 u13 13) u30 30) u46 46),(R (R (R Z696 u13 13) u30 30) u46 46)⟩,⟨Z1850,Z6851,Z1850,Z1850⟩,Z2843,Z4969⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5114,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1175 88),Z5593,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2217,(R (R Z7303 u16 16) u80 80),Z2217,Z2217⟩,Z3331⟩,⟨⟨Z298,(R (R Z5239 u39 39) u103 103),Z298,Z298⟩,⟨Z1406,Z5720,Z1406,Z1406⟩,⟨(R u109 Z2421 109),Z7494,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3800⟩,⟨⟨Z544,(R Z5348 u84 84),Z544,Z544⟩,⟨Z1735,Z6754,Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z7735,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4608⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5467,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1924,Z6901,Z1924,Z1924⟩,(R u49 Z2895 49),Z4997⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5153,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5620,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2243,(R (R Z7401 u16 16) u80 80),Z2243,Z2243⟩,Z3455⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5262,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1430,Z5746,Z1430,Z1430⟩,⟨(R u49 Z2505 49),Z7547,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3873⟩,⟨⟨Z565,(R (R (R Z5374 u39 39) u84 84) u103 103),Z565,Z565⟩,⟨(R Z1791 u39 39),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2731 u125 125),Z7770,(R Z2731 u125 125),(R Z2731 u125 125)⟩,(R (R Z4913 u39 39) u103 103)⟩,⟨⟨Z934,Z5499,Z934,Z934⟩,⟨Z1976,(R (R Z7000 u64 64) u128 128),Z1976,Z1976⟩,(R Z2997 u126 126),Z5023⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5199 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1330 u25 25) u30 30),Z5658,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨Z2275,(R (R Z7438 u16 16) u80 80),Z2275,Z2275⟩,Z3582⟩,⟨⟨Z478,(R (R Z5286 u39 39) u103 103),Z478,Z478⟩,⟨(R u93 Z1493 93),Z5778,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4176⟩,⟨⟨Z594,(R Z5404 u84 84),Z594,Z594⟩,⟨Z1825,Z6830,Z1825,Z1825⟩,⟨(R Z2786 u126 126),(R (R Z7811 u64 64) u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(R Z4942 u84 84)⟩,⟨⟨Z993,Z5528,Z993,Z993⟩,⟨(R u72 Z2076 72),(R (R Z7094 u64 64) u128 128),(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z3042,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5088,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1122 88),(R (R Z5562 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2182,Z7251,Z2182,Z2182⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z281,Z5225,Z281,Z281⟩,⟨Z1359,Z5692,Z1359,Z1359⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7468 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3733⟩,⟨⟨Z509,(R Z5322 u84 84),Z509,Z509⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z5831 u39 39) u103 103),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2587 49),Z7709,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5453,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1860,Z6857,Z1860,Z1860⟩,(R (R Z2864 u24 24) u64 64),Z4973⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5129,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1184 88),(R (R Z5600 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2223,Z7353,Z2223,Z2223⟩,Z3351⟩,⟨⟨(R u72 Z329 72),Z5246,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1411 u95 95),(R (R Z5726 u39 39) u103 103),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z7513,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3829⟩,⟨⟨Z548,(R (R (R Z5355 u39 39) u84 84) u103 103),Z548,Z548⟩,⟨Z1750,(R (R Z6763 u64 64) u128 128),Z1750,Z1750⟩,⟨Z2651,Z7741,Z2651,Z2651⟩,(R (R Z4634 u39 39) u103 103)⟩,⟨⟨Z883,(R (R Z5473 u39 39) u103 103),Z883,Z883⟩,⟨Z1940,(R (R Z6940 u16 16) u80 80),Z1940,Z1940⟩,(R u113 Z2934 113),Z5005⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5166 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2249,(R (R Z7407 u16 16) u80 80),Z2249,Z2249⟩,Z3488⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5268,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1442,Z5757,Z1442,Z1442⟩,⟨(R u113 Z2509 113),Z7557,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3877⟩,⟨⟨Z574,(R (R (R Z5382 u39 39) u84 84) u103 103),Z574,Z574⟩,⟨(R Z1812 u103 103),Z6800,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u62 Z2749 62),Z7777,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4925⟩,⟨⟨Z960,Z5512,Z960,Z960⟩,⟨Z2044,Z7011,Z2044,Z2044⟩,(R Z3023 u60 60),(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5204 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1336,(R (R Z5664 u39 39) u103 103),Z1336,Z1336⟩,⟨(R u124 Z2280 124),(R (R Z7445 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3617⟩,⟨⟨Z491,Z5292,Z491,Z491⟩,⟨(R u93 Z1529 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),Z7618,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4256 u84 84)⟩,⟨⟨Z601,(R Z5414 u84 84),Z601,Z601⟩,⟨Z1829,Z6836,Z1829,Z1829⟩,⟨Z2818,Z7823,Z2818,Z2818⟩,(R Z4948 u84 84)⟩,⟨⟨Z1003,Z5535,Z1003,Z1003⟩,⟨(R u109 Z2110 109),(R (R Z7166 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3080 124),Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5067,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1076 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2133,(R (R Z7191 u16 16) u80 80),Z2133,Z2133⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z221 65),Z5212,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,(R (R Z5672 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u124 Z2287 124),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3639⟩,⟨⟨Z498,Z5299,Z498,Z498⟩,⟨(R u31 (R u29 Z1554 29) 31),Z5801,(R u31 (R u29 Z1554 29) 31),(R u31 (R u29 Z1554 29) 31)⟩,⟨(R u113 Z2550 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R (R (R Z4284 u39 39) u84 84) u103 103)⟩,⟨⟨(R Z614 u80 80),Z5425,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,⟨Z2835,(R (R Z7836 u64 64) u128 128),Z2835,Z2835⟩,(R (R Z4958 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5103,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1134 88),Z5573,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2187,(R (R Z7271 u64 64) u128 128),Z2187,Z2187⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R u72 Z286 72),Z5230,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1384 u25 25),Z5710,(R Z1384 u25 25),(R Z1384 u25 25)⟩,⟨(R u109 Z2362 109),(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3762⟩,⟨⟨Z519,(R Z5335 u84 84),Z519,Z519⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z7718,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z5458,(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨Z1867,Z6869,Z1867,Z1867⟩,(R u88 Z2873 88),Z4982⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5140 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1229 88),Z5607,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2236,Z7364,Z2236,Z2236⟩,Z3385⟩,⟨⟨Z343,Z5253,Z343,Z343⟩,⟨Z1416,Z5733,Z1416,Z1416⟩,⟨Z2472,Z7524,Z2472,Z2472⟩,Z3848⟩,⟨⟨Z557,(R (R (R Z5365 u39 39) u84 84) u103 103),Z557,Z557⟩,⟨Z1759,(R (R Z6783 u16 16) u80 80),Z1759,Z1759⟩,⟨(R u124 Z2668 124),(R (R Z7753 u64 64) u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4660⟩,⟨⟨Z926,(R (R Z5481 u39 39) u103 103),Z926,Z926⟩,⟨Z1963,(R (R Z6958 u64 64) u128 128),Z1963,Z1963⟩,(R u62 Z2965 62),(R (R Z5013 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5183,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5643,Z1307,Z1307⟩,⟨Z2260,(R (R Z7417 u16 16) u80 80),Z2260,Z2260⟩,Z3498⟩,⟨⟨(R u65 Z447 65),Z5276,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,(R (R Z5764 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u113 Z2514 113),Z7582,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z585,(R Z5389 u84 84),Z585,Z585⟩,⟨Z1818,Z6810,Z1818,Z1818⟩,⟨Z2772,(R (R Z7793 u64 64) u128 128),Z2772,Z2772⟩,Z4931⟩,⟨⟨(R Z983 u84 84),Z5521,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u72 Z2069 72),(R (R Z7033 u64 64) u128 128),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 Z3031 124),Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5075 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R (R Z5551 u39 39) u103 103),Z1091,Z1091⟩,⟨Z2156,(R (R Z7197 u16 16) u80 80),Z2156,Z2156⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R Z244 u77 77),Z5216,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1352,Z5679,Z1352,Z1352⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R Z7456 u16 16) u80 80),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,Z3675⟩,⟨⟨Z502,Z5309,Z502,Z502⟩,⟨(R u31 (R u29 Z1564 29) 31),(R (R Z5817 u39 39) u103 103),(R u31 (R u29 Z1564 29) 31),(R u31 (R u29 Z1564 29) 31)⟩,⟨(R u113 Z2554 113),Z7694,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4336⟩,⟨⟨Z671,Z5434,Z671,Z671⟩,⟨Z1838,Z6848,Z1838,Z1838⟩,(R Z2839 u103 103),Z4965⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5109,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,Z5588,Z1146,Z1146⟩,⟨Z2209,(R (R Z7296 u16 16) u80 80),Z2209,Z2209⟩,Z3318⟩,⟨⟨Z290,Z5236,Z290,Z290⟩,⟨Z1395,Z5716,Z1395,Z1395⟩,⟨(R u109 Z2411 109),(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3767⟩,⟨⟨Z541,(R (R (R Z5344 u39 39) u84 84) u103 103),Z541,Z541⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6726,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4602⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5464,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u109 Z1905 109),(R (R Z6880 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u88 Z2885 88),Z4992⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5147,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5616,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2240,(R (R Z7391 u64 64) u128 128),Z2240,Z2240⟩,Z3451⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5259,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1424,Z5739,Z1424,Z1424⟩,⟨(R (R Z2485 u80 80) u128 128),Z7536,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3861⟩,⟨⟨Z562,(R Z5369 u84 84),Z562,Z562⟩,⟨Z1763,(R (R Z6787 u16 16) u80 80),Z1763,Z1763⟩,⟨(R u113 Z2708 113),(R (R Z7765 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4907⟩,⟨⟨(R Z931 u84 84),(R (R Z5487 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1973,(R (R Z6991 u64 64) u128 128),Z1973,Z1973⟩,(R u124 Z2986 124),Z5020⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5196 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z5654,Z1327,Z1327⟩,⟨Z2272,(R (R Z7434 u16 16) u80 80),Z2272,Z2272⟩,Z3570⟩,⟨⟨Z471,Z5281,Z471,Z471⟩,⟨(R Z1460 u84 84),Z5770,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2518 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4132⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5393 u39 39) u84 84) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1822,Z6815,Z1822,Z1822⟩,⟨Z2783,(R (R Z7802 u64 64) u128 128),Z2783,Z2783⟩,(R Z4938 u84 84)⟩,⟨⟨Z988,Z5525,Z988,Z988⟩,⟨Z2073,(R (R Z7078 u16 16) u80 80),Z2073,Z2073⟩,(R u124 Z3035 124),Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5081 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1117 u21 21) u24 24) u30 30),(R (R Z5559 u39 39) u103 103),(R (R (R Z1117 u21 21) u24 24) u30 30),(R (R (R Z1117 u21 21) u24 24) u30 30)⟩,⟨Z2166,Z7243,Z2166,Z2166⟩,(R (R u124 Z3104 124) u128 128)⟩,⟨⟨(R u72 Z275 72),Z5222,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1356,(R (R Z5683 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u109 Z2318 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3710⟩,⟨⟨Z506,(R Z5318 u84 84),Z506,Z506⟩,⟨(R u31 (R u29 Z1568 29) 31),(R (R Z5824 u39 39) u103 103),(R u31 (R u29 Z1568 29) 31),(R u31 (R u29 Z1568 29) 31)⟩,⟨(R u113 Z2558 113),Z7702,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z4352⟩,⟨⟨Z714,Z5444,Z714,Z714⟩,⟨Z1854,Z6853,Z1854,Z1854⟩,Z2846,Z4970⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5117,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1178 88),Z5594,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2218,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z2218,Z2218⟩,Z3335⟩,⟨⟨Z300,Z5240,Z300,Z300⟩,⟨(R Z1407 u95 95),Z5721,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u109 Z2424 109),Z7495,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3817⟩,⟨⟨Z545,(R Z5352 u84 84),Z545,Z545⟩,⟨Z1736,Z6755,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z7736,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4624 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5468,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1925,(R (R Z6936 u16 16) u80 80),Z1925,Z1925⟩,(R u113 Z2921 113),Z4998⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5159,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5621,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2244,(R (R Z7403 u16 16) u80 80),Z2244,Z2244⟩,Z3456⟩,⟨⟨(R u72 Z392 72),Z5263,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1437 u60 60),Z5749,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2506 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3874⟩,⟨⟨Z567,(R Z5375 u84 84),Z567,Z567⟩,⟨Z1799,Z6793,Z1799,Z1799⟩,⟨Z2734,Z7773,Z2734,Z2734⟩,Z4917⟩,⟨⟨Z941,Z5502,Z941,Z941⟩,⟨Z2030,Z7004,Z2030,Z2030⟩,Z2999,Z5025⟩⟩,⟨⟨⟨Z165,(R Z5201 u84 84),Z165,Z165⟩,⟨(R (R Z1332 u25 25) u30 30),Z5659,(R (R Z1332 u25 25) u30 30),(R (R Z1332 u25 25) u30 30)⟩,⟨(R u124 Z2276 124),(R (R Z7439 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3585⟩,⟨⟨Z486,(R (R Z5287 u39 39) u103 103),Z486,Z486⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5779,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u49 Z2525 49),Z7612,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨Z595,(R Z5407 u84 84),Z595,Z595⟩,⟨Z1826,Z6831,Z1826,Z1826⟩,⟨Z2787,(R (R Z7814 u64 64) u128 128),Z2787,Z2787⟩,(R Z4943 u84 84)⟩,⟨⟨Z997,Z5531,Z997,Z997⟩,⟨(R Z2077 u103 103),(R (R Z7127 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z3043,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5090,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1124 88),(R (R Z5565 u39 39) u103 103),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2183,Z7257,Z2183,Z2183⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z282,Z5226,Z282,Z282⟩,⟨Z1360,Z5693,Z1360,Z1360⟩,⟨(R u109 Z2356 109),(R (R Z7469 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3756⟩,⟨⟨Z510,(R Z5323 u84 84),Z510,Z510⟩,⟨(R u88 Z1643 88),(R (R Z5834 u39 39) u103 103),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2588 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5454,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1861,(R (R Z6862 u64 64) u128 128),Z1861,Z1861⟩,(R (R Z2865 u24 24) u64 64),Z4974⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5130 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z5601,Z1186,Z1186⟩,⟨Z2224,Z7354,Z2224,Z2224⟩,Z3352⟩,⟨⟨(R u72 Z331 72),Z5247,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1412 u95 95),(R (R Z5727 u39 39) u103 103),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z7516,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3830⟩,⟨⟨Z550,(R Z5358 u84 84),Z550,Z550⟩,⟨Z1751,(R (R Z6778 u64 64) u128 128),Z1751,Z1751⟩,⟨(R Z2652 u60 60),Z7742,(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R (R Z4636 u39 39) u103 103)⟩,⟨⟨Z894,Z5474,Z894,Z894⟩,⟨Z1943,(R (R Z6941 u16 16) u80 80),Z1943,Z1943⟩,(R Z2942 u125 125),Z5006⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5167 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2251,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),Z2251,Z2251⟩,Z3489⟩,⟨⟨(R u65 Z434 65),(R (R Z5269 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1443 124),Z5760,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2510 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3878⟩,⟨⟨Z575,(R Z5383 u84 84),Z575,Z575⟩,⟨(R Z1813 u103 103),Z6801,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2750,(R (R Z7781 u64 64) u128 128),Z2750,Z2750⟩,Z4926⟩,⟨⟨Z962,(R (R Z5513 u39 39) u103 103),Z962,Z962⟩,⟨Z2047,(R (R Z7021 u64 64) u128 128),Z2047,Z2047⟩,(R u124 Z3026 124),(R (R Z5031 u39 39) u103 103)⟩⟩,⟨⟨⟨Z182,(R Z5207 u84 84),Z182,Z182⟩,⟨Z1341,Z5666,Z1341,Z1341⟩,⟨(R u124 Z2282 124),(R (R Z7446 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3619⟩,⟨⟨Z492,Z5293,Z492,Z492⟩,⟨(R u93 Z1531 93),(R (R Z5791 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z4260 u84 84)⟩,⟨⟨Z605,Z5420,Z605,Z605⟩,⟨Z1830,(R (R Z6838 u64 64) u128 128),Z1830,Z1830⟩,⟨Z2822,(R (R Z7826 u64 64) u128 128),Z2822,Z2822⟩,(R Z4951 u84 84)⟩,⟨⟨Z1004,Z5536,Z1004,Z1004⟩,⟨(R u109 Z2115 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3081 124),Z5063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5069,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1077 93),Z5545,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2136,(R (R Z7192 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z227 65),Z5213,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z5673,Z1348,Z1348⟩,⟨(R u124 Z2288 124),(R (R Z7453 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3641⟩,⟨⟨Z499,Z5302,Z499,Z499⟩,⟨(R u31 (R u29 Z1555 29) 31),Z5806,(R u31 (R u29 Z1555 29) 31),(R u31 (R u29 Z1555 29) 31)⟩,⟨(R u113 Z2551 113),Z7688,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z4288 u84 84)⟩,⟨⟨Z615,Z5427,Z615,Z615⟩,⟨Z1835,Z6843,Z1835,Z1835⟩,⟨(R Z2836 u103 103),(R (R Z7839 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4959⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5104,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1135 88),Z5580,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2188,(R (R Z7277 u64 64) u128 128),Z2188,Z2188⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R u72 Z287 72),Z5231,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1388,Z5711,Z1388,Z1388⟩,⟨(R u109 Z2364 109),(R (R Z7479 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3763⟩,⟨⟨Z522,(R Z5336 u84 84),Z522,Z522⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5846,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z7724,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5459,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1868,(R (R Z6873 u64 64) u128 128),Z1868,Z1868⟩,(R u88 Z2876 88),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5142,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5609 u39 39) u103 103),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2237,Z7371,Z2237,Z2237⟩,Z3430⟩,⟨⟨(R Z352 u103 103),Z5254,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1418,Z5734,Z1418,Z1418⟩,⟨(R Z2482 u128 128),Z7526,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3852⟩,⟨⟨Z559,(R Z5366 u84 84),Z559,Z559⟩,⟨Z1760,(R (R Z6784 u16 16) u80 80),Z1760,Z1760⟩,⟨(R u124 Z2671 124),Z7754,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z4676⟩,⟨⟨Z927,(R (R Z5482 u39 39) u103 103),Z927,Z927⟩,⟨Z1967,(R (R Z6970 u64 64) u128 128),Z1967,Z1967⟩,(R Z2970 u60 60),Z5014⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5189,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,Z5646,Z1321,Z1321⟩,⟨Z2269,(R (R Z7418 u16 16) u80 80),Z2269,Z2269⟩,Z3530⟩,⟨⟨(R Z455 u77 77),(R (R Z5277 u39 39) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u124 Z1452 124),(R (R Z5767 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2515 113),Z7583,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4104⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5390 u39 39) u84 84) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1819,Z6811,Z1819,Z1819⟩,⟨Z2779,(R (R Z7795 u64 64) u128 128),Z2779,Z2779⟩,Z4932⟩,⟨⟨(R Z984 u84 84),Z5522,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2070,(R (R Z7074 u16 16) u80 80),Z2070,Z2070⟩,(R u124 Z3032 124),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5077 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5553,Z1095,Z1095⟩,⟨(R Z2157 u46 46),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z247,Z5217,Z247,Z247⟩,⟨Z1353,(R (R Z5680 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R (R Z7457 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3689⟩,⟨⟨Z503,(R Z5314 u84 84),Z503,Z503⟩,⟨(R u31 (R u29 Z1565 29) 31),(R (R Z5818 u39 39) u103 103),(R u31 (R u29 Z1565 29) 31),(R u31 (R u29 Z1565 29) 31)⟩,⟨(R u113 Z2555 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),(R (R Z5435 u39 39) u103 103),(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46)⟩,⟨Z1847,Z6849,Z1847,Z1847⟩,Z2840,Z4967⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5110,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,Z5589,Z1148,Z1148⟩,⟨(R Z2211 u47 47),(R (R Z7301 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3326⟩,⟨⟨Z291,Z5237,Z291,Z291⟩,⟨Z1396,(R (R Z5717 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2412 109),(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3794⟩,⟨⟨Z542,(R Z5345 u84 84),Z542,Z542⟩,⟨Z1712,Z6743,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z7733,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4604⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1906 109),(R (R Z6882 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2887 u128 128),Z4993⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5149 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5617 u39 39) u103 103),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2241,(R (R Z7398 u16 16) u80 80),Z2241,Z2241⟩,Z3452⟩,⟨⟨(R u72 Z386 72),(R (R Z5260 u39 39) u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1425,Z5742,Z1425,Z1425⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z7538 u64 64) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3866⟩,⟨⟨Z563,(R Z5372 u84 84),Z563,Z563⟩,⟨Z1765,(R (R Z6788 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2719 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4911⟩,⟨⟨(R Z932 u84 84),Z5490,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1974,Z6994,Z1974,Z1974⟩,(R u124 Z2987 124),(R (R Z5021 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R Z5197 u84 84),Z141,Z141⟩,⟨(R (R Z1328 u25 25) u30 30),(R (R Z5655 u39 39) u103 103),(R (R Z1328 u25 25) u30 30),(R (R Z1328 u25 25) u30 30)⟩,⟨Z2273,(R (R Z7435 u16 16) u80 80),Z2273,Z2273⟩,Z3572⟩,⟨⟨Z472,Z5284,Z472,Z472⟩,⟨(R u93 Z1485 93),Z5773,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2521 113),Z7602,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4152⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5396 u39 39) u84 84) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1823,(R (R Z6817 u64 64) u128 128),Z1823,Z1823⟩,⟨(R Z2784 u126 126),(R (R Z7807 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(R Z4939 u84 84)⟩,⟨⟨Z991,Z5526,Z991,Z991⟩,⟨(R u72 Z2074 72),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3037,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5083 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R Z5560 u39 39) u103 103),(R (R (R Z1119 u21 21) u24 24) u30 30),(R (R (R Z1119 u21 21) u24 24) u30 30)⟩,⟨Z2175,Z7248,Z2175,Z2175⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u72 Z276 72),Z5223,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1357,(R (R Z5686 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u109 Z2319 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3715⟩,⟨⟨Z507,(R Z5320 u84 84),Z507,Z507⟩,⟨(R u31 (R u29 Z1569 29) 31),(R (R Z5827 u39 39) u103 103),(R u31 (R u29 Z1569 29) 31),(R u31 (R u29 Z1569 29) 31)⟩,⟨(R u49 Z2578 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4354⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5445,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1856,(R (R Z6855 u64 64) u128 128),Z1856,Z1856⟩,Z2852,(R (R Z4971 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5127,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1180 88),Z5597,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2219,(R (R Z7319 u64 64) u128 128),Z2219,Z2219⟩,Z3337⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5241,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1408 u95 95),Z5724,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2435,Z7496,Z2435,Z2435⟩,Z3823⟩,⟨⟨Z546,(R Z5353 u84 84),Z546,Z546⟩,⟨Z1737,Z6756,Z1737,Z1737⟩,⟨Z2628,Z7737,Z2628,Z2628⟩,(R (R Z4628 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5469,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1936,(R (R Z6937 u16 16) u80 80),Z1936,Z1936⟩,(R u113 Z2928 113),Z5003⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5161,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5624,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z2246,(R (R Z7405 u16 16) u80 80),Z2246,Z2246⟩,Z3458⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5264,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R Z1439 u60 60),(R (R Z5753 u39 39) u103 103),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2507 113),Z7552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3875⟩,⟨⟨Z568,(R Z5378 u84 84),Z568,Z568⟩,⟨Z1800,Z6795,Z1800,Z1800⟩,⟨(R u62 Z2736 62),(R (R Z7775 u64 64) u128 128),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z4923⟩,⟨⟨Z945,Z5505,Z945,Z945⟩,⟨Z2041,(R (R Z7008 u64 64) u128 128),Z2041,Z2041⟩,Z3015,Z5028⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5202 u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1333 u30 30),Z5662,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u124 Z2278 124),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3613⟩,⟨⟨Z488,(R (R Z5288 u39 39) u103 103),Z488,Z488⟩,⟨(R u93 Z1527 93),Z5785,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),Z7613,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z599,(R Z5408 u84 84),Z599,Z599⟩,⟨Z1827,Z6833,Z1827,Z1827⟩,⟨Z2796,(R (R Z7816 u64 64) u128 128),Z2796,Z2796⟩,(R (R (R Z4944 u39 39) u84 84) u103 103)⟩,⟨⟨Z998,Z5533,Z998,Z998⟩,⟨(R u45 Z2084 45),(R (R Z7136 u64 64) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3044,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5566,Z1128,Z1128⟩,⟨Z2184,Z7259,Z2184,Z2184⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨Z283,(R (R Z5227 u39 39) u103 103),Z283,Z283⟩,⟨Z1368,Z5701,Z1368,Z1368⟩,⟨(R u109 Z2357 109),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3758⟩,⟨⟨Z511,(R Z5329 u84 84),Z511,Z511⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z5838,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R u49 Z2590 49),Z7713,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4484 u39 39) u103 103)⟩,⟨⟨(R Z722 u77 77),Z5455,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1863,Z6863,Z1863,Z1863⟩,(R (R Z2866 u24 24) u64 64),Z4975⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5131,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z5602,Z1190,Z1190⟩,⟨Z2225,Z7356,Z2225,Z2225⟩,Z3357⟩,⟨⟨(R u72 Z332 72),Z5248,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1413,(R (R Z5728 u39 39) u103 103),Z1413,Z1413⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z7517,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3842⟩,⟨⟨Z551,(R Z5359 u84 84),Z551,Z551⟩,⟨Z1753,(R (R Z6779 u16 16) u80 80),Z1753,Z1753⟩,⟨(R u124 Z2659 124),(R (R Z7747 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨Z906,Z5476,Z906,Z906⟩,⟨(R Z1950 u46 46),(R (R Z6942 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2946,Z5007⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5168 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,(R (R Z7412 u16 16) u80 80),Z2253,Z2253⟩,Z3493⟩,⟨⟨(R u65 Z440 65),Z5270,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,(R (R Z5761 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u113 Z2511 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3879⟩,⟨⟨Z579,(R Z5384 u84 84),Z579,Z579⟩,⟨(R Z1814 u103 103),Z6803,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2754 62),Z7782,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4927⟩,⟨⟨Z979,Z5515,Z979,Z979⟩,⟨(R (R Z2052 u8 8) u39 39),Z7022,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u124 Z3028 124),(R (R Z5032 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5209,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1342,Z5667,Z1342,Z1342⟩,⟨Z2283,(R (R Z7447 u16 16) u80 80),Z2283,Z2283⟩,Z3620⟩,⟨⟨Z495,Z5294,Z495,Z495⟩,⟨(R u93 Z1532 93),(R (R Z5792 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),Z7623,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4262 u84 84)⟩,⟨⟨Z611,Z5421,Z611,Z611⟩,⟨Z1831,Z6839,Z1831,Z1831⟩,⟨Z2828,(R (R Z7829 u64 64) u128 128),Z2828,Z2828⟩,Z4952⟩,⟨⟨Z1005,Z5537,Z1005,Z1005⟩,⟨(R u109 Z2116 109),Z7178,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3086 124),Z5064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22269 ok22269)
